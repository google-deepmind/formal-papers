module

public import PaperLib.NumberTheory.ModularForms.LatticeJacobiTheta
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Quadratic Form Half-Gram Representations and Müller's Multiplicative Factor

This module develops reusable arithmetic infrastructure under standard Lean axioms for half-Gram
representation numbers of even positive-definite symmetric integer matrices, their bridge to
`TauCeti.BinaryQuadraticForm`, and W. Müller's multiplicative binary mean-square factor and
constant:

* `ModularForm.intGramQuad`, `ModularForm.IsPrimitiveEvenPosDefGram`,
  `ModularForm.gramReprCount`: half-Gram integer quadratic form `q_Q(x) = (xᵀ Q x) / 2`, primitive
  even positive-definite Gram matrices, prime-divisibility characterization, and finite norm-shell
  representation counts `r_Q(n)`.
* `TauCeti.BinaryQuadraticForm.evenGram`: associated `2 × 2` even Gram matrix
  `![![2a, b], ![b, 2c]]` of a binary quadratic form over any commutative ring `R`, with determinant
  `-f.discrim`, quadratic-form evaluation, `SL(2, R)` congruence, reflection, and base-change
  identities, plus integer specializations (`intGramQuad_evenGram`, `isEvenPosDefGram_evenGram`,
  `isPrimitiveEvenPosDefGram_evenGram`, `gramReprCount_evenGram`).
* `ModularForm.mullerFactor`, `ModularForm.mullerBinaryConst`: W. Müller's multiplicative factor
  `A(q)` and binary mean-square constant `A_q = 12 (A(q) / q) ∏_{p ∣ q} (1 + 1 / p)⁻¹`, with
  multiplicativity, prime-power formulas, positivity, and evaluations `A_3 = 6`, `A_4 = 4`, and
  `A_{16} = 3 / 2`.

## Main declarations

* `ModularForm.intGramQuad`, `ModularForm.two_mul_intGramQuad`,
  `ModularForm.intGramQuad_nonneg`, `ModularForm.intGramQuad_eq_zero_iff`,
  `ModularForm.intGramQuad_pos_of_ne_zero`.
* `ModularForm.IsPrimitiveEvenPosDefGram`, `ModularForm.isPrimitiveEvenPosDefGram_iff`,
  `ModularForm.isPrimitiveEvenPosDefGram_iff_not_exists_prime_dvd`,
  `ModularForm.isPrimitiveEvenPosDefGram_two_smul_one`,
  `ModularForm.isEvenPosDefGram_four_smul_one_fin_two`,
  `ModularForm.not_isPrimitiveEvenPosDefGram_four_smul_one_fin_two`.
* `ModularForm.gramReprCount`, `ModularForm.IsEvenPosDefGram.finite_intGramQuad_eq`,
  `ModularForm.gramReprCount_zero`, `ModularForm.gramReprCount_two_smul_mul_two`,
  `ModularForm.gramReprCount_two_smul_mul_two_add_one`.
* `TauCeti.BinaryQuadraticForm.evenGram`, `TauCeti.BinaryQuadraticForm.det_evenGram`,
  `TauCeti.BinaryQuadraticForm.dotProduct_evenGram_mulVec`,
  `TauCeti.BinaryQuadraticForm.vec_dotProduct_evenGram_mulVec`,
  `TauCeti.BinaryQuadraticForm.evenGram_smul`, `TauCeti.BinaryQuadraticForm.evenGram_reflected`,
  `TauCeti.BinaryQuadraticForm.evenGram_map`, `TauCeti.BinaryQuadraticForm.intGramQuad_evenGram`,
  `TauCeti.BinaryQuadraticForm.isEvenPosDefGram_evenGram`,
  `TauCeti.BinaryQuadraticForm.isPrimitiveEvenPosDefGram_evenGram`,
  `TauCeti.BinaryQuadraticForm.gramReprCount_evenGram`.
* `ModularForm.mullerFactor`, `ModularForm.isMultiplicative_mullerFactor`,
  `ModularForm.mullerFactor_two_pow`, `ModularForm.mullerFactor_prime_pow_of_odd`,
  `ModularForm.mullerFactor_pos`, `ModularForm.mullerBinaryConst`,
  `ModularForm.mullerBinaryConst_pos`, `ModularForm.mullerBinaryConst_three`,
  `ModularForm.mullerBinaryConst_four`, `ModularForm.mullerBinaryConst_sixteen`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset Matrix
open scoped MatrixGroups

namespace ModularForm

/-! ### 1. Half-Gram Quadratic Forms, Primitivity, and Representation Counts -/

/-- The half-Gram integer quadratic form `q_Q(x) = (∑ i, ∑ j, x i * Q i j * x j) / 2` associated to
an `m × m` integer matrix `Q`. When `Q` is symmetric with even diagonal entries, the double sum is
even, so integer division by `2` is exact. -/
@[expose]
def intGramQuad {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) : ℤ :=
  (∑ i, ∑ j, x i * Q i j * x j) / 2

/-- Defining formula for `ModularForm.intGramQuad`. -/
theorem intGramQuad_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) :
    intGramQuad Q x = (∑ i, ∑ j, x i * Q i j * x j) / 2 := rfl

@[simp]
theorem intGramQuad_zero {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) : intGramQuad Q 0 = 0 := by
  simp [intGramQuad]

@[simp]
theorem intGramQuad_neg {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) :
    intGramQuad Q (-x) = intGramQuad Q x := by
  simp [intGramQuad]

private theorem even_sum_mul_gram_mul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hsym : Q.IsSymm)
    (heven : ∀ i, Even (Q i i)) (x : Fin m → ℤ) :
    Even (∑ i, ∑ j, x i * Q i j * x j) := by
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, x i * Q i j * x j) =
      (∑ i : Fin m, x i * Q i i * x i) +
        ((∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), x i * Q i j * x j) +
          ∑ i : Fin m, ∑ j ∈ univ.filter (· < i), x i * Q i j * x j) := by
    have hrow (i : Fin m) : (∑ j : Fin m, x i * Q i j * x j) =
        x i * Q i i * x i +
          ((∑ j ∈ univ.filter (i < ·), x i * Q i j * x j) +
            ∑ j ∈ univ.filter (· < i), x i * Q i j * x j) := by
      have hdisj1 : Disjoint ({i} : Finset (Fin m))
          (univ.filter (i < ·) ∪ univ.filter (· < i)) := by
        simp
      have hdisj2 : Disjoint (univ.filter (i < ·)) (univ.filter (· < i)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have huniv : (univ : Finset (Fin m)) =
          {i} ∪ (univ.filter (i < ·) ∪ univ.filter (· < i)) := by
        ext j
        simp only [mem_univ, mem_union, mem_singleton, mem_filter, true_and, true_iff]
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact Or.inr (Or.inl hij)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hji)
      conv_lhs => rw [huniv]
      rw [sum_union hdisj1, sum_singleton, sum_union hdisj2]
    simp_rw [hrow, sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j ∈ univ.filter (· < i), x i * Q i j * x j) =
      ∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), x i * Q i j * x j := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    split_ifs with hji
    · rw [hsym.apply i j]; ring
    · rfl
  rw [hsplit, hswap, ← two_mul]
  refine Even.add (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ ↦ ?_)) ⟨_, two_mul _⟩
  obtain ⟨k, hk⟩ := heven i
  exact ⟨x i * k * x i, by rw [hk]; ring⟩

/-- For an even positive-definite Gram matrix `Q`, `2 * intGramQuad Q x = xᵀ Q x`. -/
theorem two_mul_intGramQuad {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsEvenPosDefGram Q)
    (x : Fin m → ℤ) :
    2 * intGramQuad Q x = ∑ i, ∑ j, x i * Q i j * x j :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_sum_mul_gram_mul hQ.isSymm hQ.even_diag x))

private theorem cast_real_sum_gram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) :
    ((∑ i, ∑ j, x i * Q i j * x j : ℤ) : ℝ) =
      star (fun i ↦ (x i : ℝ)) ⬝ᵥ ((Q.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (x i : ℝ))) := by
  simp only [Matrix.dot_mulVec_eq_sum_sum, star_trivial, Matrix.map_apply, Int.cast_sum,
    Int.cast_mul]
  rw [Finset.sum_comm]

/-- For an even positive-definite Gram matrix `Q`, `intGramQuad Q x` is nonnegative. -/
theorem intGramQuad_nonneg {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsEvenPosDefGram Q)
    (x : Fin m → ℤ) : 0 ≤ intGramQuad Q x := by
  have hreal : (0 : ℝ) ≤ ((2 * intGramQuad Q x : ℤ) : ℝ) := by
    rw [two_mul_intGramQuad hQ, cast_real_sum_gram]
    exact hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _
  have hint : (0 : ℤ) ≤ 2 * intGramQuad Q x := by exact_mod_cast hreal
  omega

/-- For an even positive-definite Gram matrix `Q`, `intGramQuad Q x > 0` whenever `x ≠ 0`. -/
theorem intGramQuad_pos_of_ne_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) {x : Fin m → ℤ} (hx : x ≠ 0) : 0 < intGramQuad Q x := by
  have hxR : (fun i ↦ (x i : ℝ)) ≠ 0 := by
    intro h0
    refine hx (funext fun i ↦ ?_)
    have hi : (x i : ℝ) = 0 := congrFun h0 i
    exact Int.cast_eq_zero.mp hi
  have hreal : (0 : ℝ) < ((2 * intGramQuad Q x : ℤ) : ℝ) := by
    rw [two_mul_intGramQuad hQ, cast_real_sum_gram]
    exact hQ.posDef.dotProduct_mulVec_pos hxR
  have hint : (0 : ℤ) < 2 * intGramQuad Q x := by exact_mod_cast hreal
  omega

/-- For an even positive-definite Gram matrix `Q`, `intGramQuad Q x = 0 ↔ x = 0`. -/
theorem intGramQuad_eq_zero_iff {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsEvenPosDefGram Q)
    {x : Fin m → ℤ} : intGramQuad Q x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx
  exact (intGramQuad_pos_of_ne_zero hQ hx).ne' h0

/-- At a standard basis vector `Pi.single i 1`, `intGramQuad Q` evaluates to `Q i i / 2`. -/
theorem intGramQuad_single_one {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    intGramQuad Q (Pi.single i 1) = Q i i / 2 := by
  rw [intGramQuad_def, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hki]
  · simp

/-- Polarization of `intGramQuad Q` on `Pi.single i 1 + Pi.single j 1` under
`IsEvenPosDefGram Q`. -/
theorem intGramQuad_single_add_single {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (i j : Fin m) :
    intGramQuad Q (Pi.single i 1 + Pi.single j 1) - intGramQuad Q (Pi.single i 1) -
        intGramQuad Q (Pi.single j 1) = Q i j := by
  let vi : Fin m → ℤ := Pi.single i 1
  let vj : Fin m → ℤ := Pi.single j 1
  have h2i := two_mul_intGramQuad hQ vi
  have h2j := two_mul_intGramQuad hQ vj
  have h2ij := two_mul_intGramQuad hQ (vi + vj)
  have heval_single (a : Fin m) :
      (∑ r : Fin m, ∑ s : Fin m, (Pi.single a (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single a (1 : ℤ) : Fin m → ℤ) s) = Q a a := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro s _ hsa; simp [Pi.single_eq_of_ne hsa]
      · simp
    · intro r _ hra; exact Finset.sum_eq_zero fun s _ ↦ by simp [Pi.single_eq_of_ne hra]
    · simp
  have heval_pair (a b : Fin m) :
      (∑ r : Fin m, ∑ s : Fin m, (Pi.single a (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single b (1 : ℤ) : Fin m → ℤ) s) = Q a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro s _ hsb; simp [Pi.single_eq_of_ne hsb]
      · simp
    · intro r _ hra; exact Finset.sum_eq_zero fun s _ ↦ by simp [Pi.single_eq_of_ne hra]
    · simp
  have hexpand : (∑ r : Fin m, ∑ s : Fin m, (vi + vj) r * Q r s * (vi + vj) s) =
      Q i i + Q j j + 2 * Q i j := by
    have hterm (r s : Fin m) :
        (vi + vj) r * Q r s * (vi + vj) s =
          vi r * Q r s * vi s + vj r * Q r s * vj s +
            vi r * Q r s * vj s + vj r * Q r s * vi s := by
      simp only [Pi.add_apply]; ring
    simp_rw [hterm, sum_add_distrib]
    change (∑ r : Fin m, ∑ s : Fin m, (Pi.single i (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single i (1 : ℤ) : Fin m → ℤ) s) +
      (∑ r : Fin m, ∑ s : Fin m, (Pi.single j (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single j (1 : ℤ) : Fin m → ℤ) s) +
      (∑ r : Fin m, ∑ s : Fin m, (Pi.single i (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single j (1 : ℤ) : Fin m → ℤ) s) +
      (∑ r : Fin m, ∑ s : Fin m, (Pi.single j (1 : ℤ) : Fin m → ℤ) r * Q r s *
        (Pi.single i (1 : ℤ) : Fin m → ℤ) s) = Q i i + Q j j + 2 * Q i j
    rw [heval_single i, heval_single j, heval_pair i j, heval_pair j i, hQ.isSymm.apply j i]
    ring
  change 2 * intGramQuad Q vi = _ at h2i
  change 2 * intGramQuad Q vj = _ at h2j
  change 2 * intGramQuad Q (vi + vj) = _ at h2ij
  rw [show (∑ r : Fin m, ∑ s : Fin m, vi r * Q r s * vi s) = Q i i from heval_single i] at h2i
  rw [show (∑ r : Fin m, ∑ s : Fin m, vj r * Q r s * vj s) = Q j j from heval_single j] at h2j
  rw [hexpand] at h2ij
  change intGramQuad Q (vi + vj) - intGramQuad Q vi - intGramQuad Q vj = Q i j
  omega

/-- An integer matrix `Q` is a primitive even positive-definite Gram matrix if it is an even
positive-definite Gram matrix and no natural number `d ≠ 1` divides all values `intGramQuad Q x`.
In particular, this forces `m ≥ 1` since on `Fin 0` every `d` divides `0`. -/
@[expose]
def IsPrimitiveEvenPosDefGram {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsEvenPosDefGram Q ∧ ∀ d : ℕ, (∀ x : Fin m → ℤ, (d : ℤ) ∣ intGramQuad Q x) → d = 1

/-- Defining formula for `ModularForm.IsPrimitiveEvenPosDefGram`. -/
theorem isPrimitiveEvenPosDefGram_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) :
    IsPrimitiveEvenPosDefGram Q =
      (IsEvenPosDefGram Q ∧ ∀ d : ℕ, (∀ x : Fin m → ℤ, (d : ℤ) ∣ intGramQuad Q x) → d = 1) :=
  rfl

@[simp, grind =]
theorem isPrimitiveEvenPosDefGram_iff {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} :
    IsPrimitiveEvenPosDefGram Q ↔
      IsEvenPosDefGram Q ∧ ∀ d : ℕ, (∀ x : Fin m → ℤ, (d : ℤ) ∣ intGramQuad Q x) → d = 1 :=
  Iff.rfl

theorem IsPrimitiveEvenPosDefGram.isEvenPosDefGram {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) : IsEvenPosDefGram Q := hQ.1

theorem IsPrimitiveEvenPosDefGram.pos_dim {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsPrimitiveEvenPosDefGram Q) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have h2 : (2 : ℕ) = 1 := hQ.2 2 fun x ↦ by
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, intGramQuad_zero]
    exact dvd_zero 2
  omega

/-- Under `IsEvenPosDefGram Q`, a natural number `d` divides `intGramQuad Q x` for all `x` if and
only if `(d : ℤ)` divides `Q i i / 2` for all `i` and `Q i j` for all `i < j`. -/
theorem forall_dvd_intGramQuad_iff {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (d : ℕ) :
    (∀ x : Fin m → ℤ, (d : ℤ) ∣ intGramQuad Q x) ↔
      (∀ i : Fin m, (d : ℤ) ∣ Q i i / 2) ∧ ∀ i j : Fin m, i < j → (d : ℤ) ∣ Q i j := by
  constructor
  · intro hd
    refine ⟨fun i ↦ intGramQuad_single_one Q i ▸ hd (Pi.single i 1), fun i j _ ↦ ?_⟩
    rw [← intGramQuad_single_add_single hQ i j]
    exact dvd_sub (dvd_sub (hd _) (hd _)) (hd _)
  · rintro ⟨hdiag, hoff⟩ x
    have hsplit : intGramQuad Q x =
        (∑ i : Fin m, (Q i i / 2) * x i ^ 2) +
          ∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), Q i j * x i * x j := by
      have h2 := two_mul_intGramQuad hQ x
      have hrow (i : Fin m) : (∑ j : Fin m, x i * Q i j * x j) =
          x i * Q i i * x i +
            ((∑ j ∈ univ.filter (i < ·), x i * Q i j * x j) +
              ∑ j ∈ univ.filter (· < i), x i * Q i j * x j) := by
        have hdisj1 : Disjoint ({i} : Finset (Fin m))
            (univ.filter (i < ·) ∪ univ.filter (· < i)) := by simp
        have hdisj2 : Disjoint (univ.filter (i < ·)) (univ.filter (· < i)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact lt_asymm (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
        have huniv : (univ : Finset (Fin m)) =
            {i} ∪ (univ.filter (i < ·) ∪ univ.filter (· < i)) := by
          ext j
          simp only [mem_univ, mem_union, mem_singleton, mem_filter, true_and, true_iff]
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact Or.inr (Or.inl hij)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hji)
        conv_lhs => rw [huniv]
        rw [sum_union hdisj1, sum_singleton, sum_union hdisj2]
      have hswap : (∑ i : Fin m, ∑ j ∈ univ.filter (· < i), x i * Q i j * x j) =
          ∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), x i * Q i j * x j := by
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
        split_ifs with hji
        · rw [hQ.isSymm.apply i j]; ring
        · rfl
      have hdiag2 (i : Fin m) : 2 * (Q i i / 2) = Q i i :=
        Int.mul_ediv_cancel' (even_iff_two_dvd.mp (hQ.even_diag i))
      have hrhs2 : 2 * ((∑ i : Fin m, (Q i i / 2) * x i ^ 2) +
            ∑ i : Fin m, ∑ j ∈ univ.filter (i < ·), Q i j * x i * x j) =
          ∑ i, ∑ j, x i * Q i j * x j := by
        simp_rw [hrow, sum_add_distrib, hswap]
        rw [mul_add, mul_sum]
        congr 1
        · refine sum_congr rfl fun i _ ↦ ?_
          calc 2 * (Q i i / 2 * x i ^ 2) = (2 * (Q i i / 2)) * x i ^ 2 := by ring
            _ = Q i i * x i ^ 2 := by rw [hdiag2]
            _ = x i * Q i i * x i := by ring
        · rw [two_mul]
          congr 1 <;> refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      omega
    rw [hsplit]
    refine dvd_add (Finset.dvd_sum fun i _ ↦ (hdiag i).mul_right _)
      (Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j hj ↦ ?_)
    exact ((hoff i j (Finset.mem_filter.mp hj).2).mul_right _).mul_right _

/-- Prime-divisibility criterion for `IsPrimitiveEvenPosDefGram`: `Q` is primitive even
positive-definite if and only if `Q` is even positive-definite, `0 < m`, and no prime `p` divides
all `Q i i / 2` and all `Q i j` (`i < j`). -/
theorem isPrimitiveEvenPosDefGram_iff_not_exists_prime_dvd {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℤ} :
    IsPrimitiveEvenPosDefGram Q ↔
      IsEvenPosDefGram Q ∧ 0 < m ∧
        ¬ ∃ p : ℕ, p.Prime ∧ (∀ i : Fin m, (p : ℤ) ∣ Q i i / 2) ∧
          ∀ i j : Fin m, i < j → (p : ℤ) ∣ Q i j := by
  refine ⟨fun hQ ↦ ⟨hQ.1, hQ.pos_dim, ?_⟩, fun ⟨hQ, hm, hnp⟩ ↦ ⟨hQ, fun d hd ↦ ?_⟩⟩
  · rintro ⟨p, hp, hdiag, hoff⟩
    have hp1 := hQ.2 p ((forall_dvd_intGramQuad_iff hQ.1 p).mpr ⟨hdiag, hoff⟩)
    exact hp.ne_one hp1
  · by_contra hd1
    rcases eq_or_ne d 0 with rfl | hd0
    · let i0 : Fin m := ⟨0, hm⟩
      have h0 : intGramQuad Q (Pi.single i0 1) = 0 := by
        simpa using hd (Pi.single i0 1)
      have hpos : 0 < intGramQuad Q (Pi.single i0 1) :=
        intGramQuad_pos_of_ne_zero hQ (Function.ne_iff.mpr ⟨i0, by simp⟩)
      omega
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hp_all : ∀ x : Fin m → ℤ, (p : ℤ) ∣ intGramQuad Q x := fun x ↦
        (Int.natCast_dvd_natCast.mpr hpd).trans (hd x)
      exact hnp ⟨p, hp, (forall_dvd_intGramQuad_iff hQ p).mp hp_all⟩

/-- Twice the `m × m` identity matrix is an even positive-definite Gram matrix for every `m`. -/
theorem isEvenPosDefGram_two_smul_one (m : ℕ) :
    IsEvenPosDefGram ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) := by
  rw [isEvenPosDefGram_iff]
  refine ⟨isSymm_one.smul 2, ?_, fun i ↦ by simp⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, (isSymm_one.smul 2).apply]
    simp
  · have hexp : star v ⬝ᵥ (((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)).map
        (Int.cast : ℤ → ℝ)) *ᵥ v = 2 * ∑ i : Fin m, v i ^ 2 := by
      simp only [Matrix.dot_mulVec_eq_sum_sum, star_trivial, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji
        change v j * (2 * ((1 : Matrix (Fin m) (Fin m) ℤ) j i : ℝ)) * v i = 0
        rw [Matrix.one_apply_ne hji, Int.cast_zero, mul_zero, mul_zero, zero_mul]
      · simp
    rw [hexp]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hsq_pos : 0 < ∑ j : Fin m, v j ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))
    positivity

/-- Twice the `m × m` identity matrix (`q(x) = ∑ x_i^2`) is a primitive even positive-definite
Gram matrix for every `m ≥ 1`. -/
theorem isPrimitiveEvenPosDefGram_two_smul_one {m : ℕ} [NeZero m] :
    IsPrimitiveEvenPosDefGram ((2 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) := by
  refine ⟨isEvenPosDefGram_two_smul_one m, fun d hd ↦ ?_⟩
  let i0 : Fin m := ⟨0, NeZero.pos m⟩
  have h1 : (d : ℤ) ∣ 1 := by
    have h := hd (Pi.single i0 1)
    rw [intGramQuad_single_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h
    exact h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1)

/-- Four times the `2 × 2` identity matrix (`q(x, y) = 2 x^2 + 2 y^2`) is an even positive-definite
Gram matrix. -/
theorem isEvenPosDefGram_four_smul_one_fin_two :
    IsEvenPosDefGram ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [isEvenPosDefGram_iff]
  refine ⟨isSymm_one.smul 4, ?_, fun i ↦ by fin_cases i <;> decide⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, (isSymm_one.smul 4).apply]
    simp
  · have hexp : star v ⬝ᵥ (((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map
        (Int.cast : ℤ → ℝ)) *ᵥ v = 4 * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [Matrix.dot_mulVec_eq_sum_sum, Fin.sum_univ_two, star_trivial, Matrix.map_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      norm_num
      ring
    rw [hexp]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]

/-- Four times the `2 × 2` identity matrix (`q(x, y) = 2 x^2 + 2 y^2`) is *not* primitive. -/
theorem not_isPrimitiveEvenPosDefGram_four_smul_one_fin_two :
    ¬ IsPrimitiveEvenPosDefGram ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro hprim
  have h2 : (2 : ℕ) = 1 := hprim.2 2 ((forall_dvd_intGramQuad_iff hprim.1 2).mpr ⟨fun i ↦ by
    fin_cases i <;> decide, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩)
  omega

/-- For any positive-definite even Gram matrix `Q`, `0 < Q.det`. -/
theorem IsEvenPosDefGram.det_pos {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) : 0 < Q.det := by
  have hdetR : (0 : ℝ) < (Q.map (Int.cast : ℤ → ℝ)).det := hQ.posDef.det_pos
  have hmap : (Q.map (Int.cast : ℤ → ℝ)).det = ((Q.det : ℤ) : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) Q).symm
  rw [hmap] at hdetR
  exact_mod_cast hdetR

/-- Half-Gram representation count `r_Q(n) = #{x ∈ ℤ^m | intGramQuad Q x = n}`. -/
@[expose]
noncomputable def gramReprCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (n : ℕ) : ℕ :=
  {x : Fin m → ℤ | intGramQuad Q x = (n : ℤ)}.ncard

/-- Defining formula for `ModularForm.gramReprCount`. -/
theorem gramReprCount_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (n : ℕ) :
    gramReprCount Q n = {x : Fin m → ℤ | intGramQuad Q x = (n : ℤ)}.ncard := rfl

/-- For an even positive-definite Gram matrix `Q`, every representation shell
`{x : Fin m → ℤ | intGramQuad Q x = n}` is finite. -/
theorem IsEvenPosDefGram.finite_intGramQuad_eq {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (n : ℕ) :
    {x : Fin m → ℤ | intGramQuad Q x = (n : ℤ)}.Finite := by
  let S : Matrix (Fin m) (Fin m) ℝ := Q.map (Int.cast : ℤ → ℝ)
  have hS : S.PosDef := hQ.posDef
  have hinv : S⁻¹.PosDef := hS.inv
  set B : ℕ := ⌈Real.sqrt ((2 * (n : ℝ)) * ∑ i : Fin m, S⁻¹ i i)⌉₊
  let box : Set (Fin m → ℤ) := Set.pi Set.univ fun _ ↦ Set.Icc (-(B : ℤ)) (B : ℤ)
  have hbox_fin : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine hbox_fin.subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx
  intro k _
  have hquad : (fun i ↦ (x i : ℝ)) ⬝ᵥ S *ᵥ (fun i ↦ (x i : ℝ)) = 2 * (n : ℝ) := by
    have h2 := congrArg (Int.cast : ℤ → ℝ) (two_mul_intGramQuad hQ x)
    rw [hx, cast_real_sum_gram] at h2
    simpa [S] using h2.symm
  let F : LinearMap.BilinForm ℝ (Fin m → ℝ) := Matrix.toBilin' S
  have hF (u v : Fin m → ℝ) : F u v = u ⬝ᵥ S *ᵥ v := Matrix.toBilin'_apply' S u v
  have hnonneg (u : Fin m → ℝ) : 0 ≤ F u u := by
    simpa [hF] using hS.posSemidef.dotProduct_mulVec_nonneg u
  let uk : Fin m → ℝ := S⁻¹ *ᵥ Pi.single k 1
  have hSu : S *ᵥ uk = Pi.single k 1 := by
    rw [show uk = S⁻¹ *ᵥ Pi.single k 1 from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hFu : F uk uk = S⁻¹ k k := by
    rw [hF, hSu, dotProduct_single_one]
    simp [uk]
  have hFxu : F (fun i ↦ (x i : ℝ)) uk = (x k : ℝ) := by
    rw [hF, hSu, dotProduct_single_one]
  have hFux : F uk (fun i ↦ (x i : ℝ)) = (x k : ℝ) := by
    have hswap : F uk (fun i ↦ (x i : ℝ)) = F (fun i ↦ (x i : ℝ)) uk := by
      simp only [hF, Matrix.dot_mulVec_eq_sum_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS.isHermitian.isSymm.apply j i]
      ring
    rw [hswap, hFxu]
  have hcs : (x k : ℝ) ^ 2 ≤ (2 * (n : ℝ)) * S⁻¹ k k := by
    have hdiff : ∀ t : ℝ, 0 ≤ F ((fun i ↦ (x i : ℝ)) + t • uk) ((fun i ↦ (x i : ℝ)) + t • uk) :=
      fun t ↦ hnonneg _
    by_cases huk0 : S⁻¹ k k ≤ 0
    · have h0 : F uk uk = 0 := le_antisymm (hFu ▸ huk0) (hnonneg uk)
      have hlin : ∀ t : ℝ, 0 ≤ 2 * (n : ℝ) + 2 * t * (x k : ℝ) := fun t ↦ by
        have ht := hdiff t
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hFxu, hFux, h0, mul_zero, add_zero] at ht
        rw [hF, hquad] at ht
        linarith
      have hxk0 : (x k : ℝ) = 0 := by
        by_contra hne
        have ht := hlin (-(2 * (n : ℝ) + 1) / (2 * (x k : ℝ)))
        have hsimpl : 2 * (-(2 * (n : ℝ) + 1) / (2 * (x k : ℝ))) * (x k : ℝ) = -(2 * (n : ℝ) + 1) :=
          by field_simp
        linarith
      rw [hxk0]
      have hnn := hnonneg uk
      rw [hFu] at hnn
      have hkk0 : S⁻¹ k k = 0 := le_antisymm huk0 hnn
      simp [hkk0]
    · push Not at huk0
      have ht := hdiff (-(x k : ℝ) / S⁻¹ k k)
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hFxu, hFux, hFu] at ht
      rw [hF, hquad] at ht
      have hmul := mul_le_mul_of_nonneg_right ht huk0.le
      have hsimpl : ((2 * (n : ℝ) + -(x k : ℝ) / S⁻¹ k k * (x k : ℝ)) +
          -(x k : ℝ) / S⁻¹ k k * ((x k : ℝ) + -(x k : ℝ) / S⁻¹ k k * S⁻¹ k k)) * S⁻¹ k k =
          (2 * (n : ℝ)) * S⁻¹ k k - (x k : ℝ) ^ 2 := by
        field_simp
        ring
      linarith
  have hsum_ge : S⁻¹ k k ≤ ∑ i : Fin m, S⁻¹ i i :=
    Finset.single_le_sum (fun i _ ↦ by
      have hi := hinv.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
      simpa [Matrix.mulVec_single_one] using hi) (Finset.mem_univ k)
  have hsq_le : (x k : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
    have h1 : (x k : ℝ) ^ 2 ≤ (2 * (n : ℝ)) * ∑ i : Fin m, S⁻¹ i i :=
      hcs.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
    have hnn : 0 ≤ (2 * (n : ℝ)) * ∑ i : Fin m, S⁻¹ i i :=
      (sq_nonneg (x k : ℝ)).trans h1
    calc (x k : ℝ) ^ 2
        ≤ (Real.sqrt ((2 * (n : ℝ)) * ∑ i : Fin m, S⁻¹ i i)) ^ 2 := by
            rwa [Real.sq_sqrt hnn]
      _ ≤ (B : ℝ) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ))]
            exact Nat.le_ceil _)
  have habs : |(x k : ℝ)| ≤ (B : ℝ) := by
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ))] using sq_le_sq.mp hsq_le
  have habsZ : |x k| ≤ (B : ℤ) := by exact_mod_cast habs
  exact Set.mem_Icc.mpr (abs_le.mp habsZ)

/-- For an even positive-definite Gram matrix `Q`, `gramReprCount Q 0 = 1`. -/
theorem gramReprCount_zero {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsEvenPosDefGram Q) :
    gramReprCount Q 0 = 1 := by
  have hset : {x : Fin m → ℤ | intGramQuad Q x = ((0 : ℕ) : ℤ)} = {0} := by
    ext x; simp [intGramQuad_eq_zero_iff hQ]
  rw [gramReprCount_def, hset, Set.ncard_singleton]

/-- Scaling an even positive-definite Gram matrix `Q` by `2` doubles `intGramQuad`. -/
theorem intGramQuad_two_smul {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ} (hQ : IsEvenPosDefGram Q)
    (x : Fin m → ℤ) :
    intGramQuad ((2 : ℤ) • Q) x = 2 * intGramQuad Q x := by
  rw [intGramQuad_def]
  have hsum : (∑ i : Fin m, ∑ j : Fin m, x i * ((2 : ℤ) • Q) i j * x j) =
      2 * (∑ i : Fin m, ∑ j : Fin m, x i * Q i j * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsum, Int.mul_ediv_cancel_left _ (by decide), ← two_mul_intGramQuad hQ]

/-- For an even positive-definite Gram matrix `Q`, `gramReprCount ((2 : ℤ) • Q) (2 * n) =
gramReprCount Q n`. -/
theorem gramReprCount_two_smul_mul_two {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (n : ℕ) :
    gramReprCount ((2 : ℤ) • Q) (2 * n) = gramReprCount Q n := by
  rw [gramReprCount_def, gramReprCount_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, intGramQuad_two_smul hQ, Nat.cast_mul, Nat.cast_ofNat]
  omega

/-- For an even positive-definite Gram matrix `Q`, `gramReprCount ((2 : ℤ) • Q) (2 * n + 1) = 0`.
-/
theorem gramReprCount_two_smul_mul_two_add_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
    (hQ : IsEvenPosDefGram Q) (n : ℕ) :
    gramReprCount ((2 : ℤ) • Q) (2 * n + 1) = 0 := by
  have hempty :
      {x : Fin m → ℤ | intGramQuad ((2 : ℤ) • Q) x = ((2 * n + 1 : ℕ) : ℤ)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, intGramQuad_two_smul hQ, iff_false]
    push_cast
    omega
  rw [gramReprCount_def, hempty, Set.ncard_empty]

end ModularForm

/-! ### 2. Bridge to `TauCeti.BinaryQuadraticForm` -/

namespace TauCeti.BinaryQuadraticForm

section CommRing

variable {R : Type*} [CommRing R]

/-- The `2 × 2` symmetric even-diagonal Gram matrix `![![2 * f.a, f.b], ![f.b, 2 * f.c]]`
associated to a binary quadratic form `f` over any commutative ring `R`, avoiding division by
`2`. -/
@[expose]
def evenGram (f : BinaryQuadraticForm R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2 * f.a, f.b], ![f.b, 2 * f.c]]

/-- Defining formula for `TauCeti.BinaryQuadraticForm.evenGram`. -/
theorem evenGram_def (f : BinaryQuadraticForm R) :
    f.evenGram = Matrix.of ![![2 * f.a, f.b], ![f.b, 2 * f.c]] := rfl

@[simp, grind =] theorem evenGram_zero_zero (f : BinaryQuadraticForm R) :
    f.evenGram 0 0 = 2 * f.a := rfl

@[simp, grind =] theorem evenGram_zero_one (f : BinaryQuadraticForm R) :
    f.evenGram 0 1 = f.b := rfl

@[simp, grind =] theorem evenGram_one_zero (f : BinaryQuadraticForm R) :
    f.evenGram 1 0 = f.b := rfl

@[simp, grind =] theorem evenGram_one_one (f : BinaryQuadraticForm R) :
    f.evenGram 1 1 = 2 * f.c := rfl

/-- `f.evenGram` is symmetric over any commutative ring `R`. -/
theorem isSymm_evenGram (f : BinaryQuadraticForm R) : f.evenGram.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `f.evenGram` equals `-f.discrim = 4 * f.a * f.c - f.b ^ 2`. -/
@[simp]
theorem det_evenGram (f : BinaryQuadraticForm R) : f.evenGram.det = -f.discrim := by
  rw [evenGram_def, Matrix.det_fin_two_of, discrim_def, _root_.discrim]
  ring

/-- Quadratic evaluation of `f.evenGram` at `![x, y]` equals `2 * f.eval x y`. -/
theorem dotProduct_evenGram_mulVec (f : BinaryQuadraticForm R) (x y : R) :
    ![x, y] ⬝ᵥ f.evenGram *ᵥ ![x, y] = 2 * f.eval x y := by
  simp only [evenGram_def, eval_def, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- Quadratic evaluation of `f.evenGram` at any `v : Fin 2 → R` equals `2 * f.eval (v 0) (v 1)`.
-/
theorem vec_dotProduct_evenGram_mulVec (f : BinaryQuadraticForm R) (v : Fin 2 → R) :
    v ⬝ᵥ f.evenGram *ᵥ v = 2 * f.eval (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact dotProduct_evenGram_mulVec f (v 0) (v 1)

/-- Compatibility of `evenGram` with the left action of `SL(2, R)` via congruence by `γ⁻¹`. -/
theorem evenGram_smul (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    (γ • f).evenGram =
      ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)ᵀ * f.evenGram *
        ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  simp only [evenGram_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_a, smul_b, smul_c] <;>
    ring

/-- Reflection of `f` acts on `evenGram` by congruence with `diag(1, -1)`. -/
theorem evenGram_reflected (f : BinaryQuadraticForm R) :
    f.reflected.evenGram =
      (Matrix.diagonal ![(1 : R), -1])ᵀ * f.evenGram * Matrix.diagonal ![(1 : R), -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenGram_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Base change along a ring homomorphism `φ : R →+* S` commutes with `evenGram`. -/
theorem evenGram_map {S : Type*} [CommRing S] (φ : R →+* S) (f : BinaryQuadraticForm R) :
    (f.map φ).evenGram = f.evenGram.map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenGram_def, map_a, map_b, map_c, map_ofNat]

end CommRing

/-- `evenGram ⟨1, 0, 1⟩` equals `2 • 1`. -/
theorem evenGram_mk_one_zero_one :
    (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).evenGram = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Evaluating `ModularForm.intGramQuad f.evenGram` on `![x, y]` recovers `f.eval x y`. -/
@[simp]
theorem intGramQuad_evenGram (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    ModularForm.intGramQuad f.evenGram ![x, y] = f.eval x y := by
  rw [ModularForm.intGramQuad_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, eval_def]
  simp only [evenGram_zero_zero, evenGram_zero_one, evenGram_one_zero, evenGram_one_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : x * (2 * f.a) * x + x * f.b * y + (y * f.b * x + y * (2 * f.c) * y) =
      2 * (f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2) := by ring
  rw [h2, Int.mul_ediv_cancel_left _ (by decide)]

/-- `f.evenGram` is an even positive-definite Gram matrix if and only if `0 < f.a` and
`f.discrim < 0`. -/
theorem isEvenPosDefGram_evenGram {f : BinaryQuadraticForm ℤ} :
    ModularForm.IsEvenPosDefGram f.evenGram ↔ 0 < f.a ∧ f.discrim < 0 := by
  constructor
  · intro hG
    have he0 : 0 < ModularForm.intGramQuad f.evenGram ![1, 0] :=
      ModularForm.intGramQuad_pos_of_ne_zero hG fun h ↦ by
        have h0 := congrFun h 0; simp at h0
    rw [intGramQuad_evenGram, eval_one_zero] at he0
    have hdet := hG.det_pos
    rw [det_evenGram] at hdet
    exact ⟨he0, by omega⟩
  · rintro ⟨ha, hD⟩
    rw [ModularForm.isEvenPosDefGram_iff]
    refine ⟨f.isSymm_evenGram, ?_, fun i ↦ by fin_cases i <;> simp⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [evenGram]
    · have haR : (0 : ℝ) < f.a := by exact_mod_cast ha
      have hDR : (0 : ℝ) < -f.discrim := by exact_mod_cast neg_pos.mpr hD
      have hexp : star v ⬝ᵥ ((f.evenGram.map (Int.cast : ℤ → ℝ)) *ᵥ v) =
          ((2 * f.a * v 0 + f.b * v 1) ^ 2 + (-f.discrim : ℝ) * v 1 ^ 2) / (2 * f.a) := by
        simp only [Matrix.dot_mulVec_eq_sum_sum, Fin.sum_univ_two, star_trivial, Matrix.map_apply,
          evenGram_zero_zero, evenGram_zero_one, evenGram_one_zero, evenGram_one_one,
          discrim_def, _root_.discrim]
        push_cast
        field_simp
        ring
      rw [hexp]
      refine div_pos ?_ (by positivity)
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hv1]
        have hsq : 0 < (2 * (f.a : ℝ) * v 0 + (f.b : ℝ) * 0) ^ 2 :=
          sq_pos_of_ne_zero (by simp [haR.ne', hv0])
        linarith
      · have hsq : 0 < (-f.discrim : ℝ) * v 1 ^ 2 := mul_pos hDR (sq_pos_of_ne_zero hv1)
        nlinarith [sq_nonneg (2 * (f.a : ℝ) * v 0 + (f.b : ℝ) * v 1)]

/-- `f.evenGram` is a primitive even positive-definite Gram matrix if and only if `0 < f.a`,
`f.discrim < 0`, and `f.IsPrimitive`. -/
theorem isPrimitiveEvenPosDefGram_evenGram {f : BinaryQuadraticForm ℤ} :
    ModularForm.IsPrimitiveEvenPosDefGram f.evenGram ↔ 0 < f.a ∧ f.discrim < 0 ∧ f.IsPrimitive := by
  rw [ModularForm.isPrimitiveEvenPosDefGram_iff, isEvenPosDefGram_evenGram]
  refine ⟨fun ⟨⟨ha, hD⟩, hprim⟩ ↦ ⟨ha, hD, ?_⟩, fun ⟨ha, hD, hprim⟩ ↦ ⟨⟨ha, hD⟩, fun d hd ↦ ?_⟩⟩
  · rw [isPrimitive_iff]
    refine hprim f.content fun v ↦ ?_
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, intGramQuad_evenGram]
    exact (f.dvd_content_iff_forall_eval f.content).mp dvd_rfl (v 0) (v 1)
  · have hdvd_all : ∀ x y : ℤ, (d : ℤ) ∣ f.eval x y := fun x y ↦ by
      simpa [intGramQuad_evenGram] using hd ![x, y]
    have hdc : d ∣ f.content := (f.dvd_content_iff_forall_eval d).mpr hdvd_all
    rw [(isPrimitive_iff f).mp hprim] at hdc
    exact Nat.dvd_one.mp hdc

/-- For a positive-definite binary quadratic form `f`, `ModularForm.gramReprCount f.evenGram n =
f.reprCount n`. -/
@[simp]
theorem gramReprCount_evenGram {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    (n : ℕ) :
    ModularForm.gramReprCount f.evenGram n = f.reprCount n := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have himg : e '' {v : Fin 2 → ℤ | ModularForm.intGramQuad f.evenGram v = (n : ℤ)} =
      (f.reprShell n : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_reprShell_iff_of_posDef ha hD]
    constructor
    · rintro ⟨v, hv, he⟩
      have hv_eq : v = ![x, y] := by
        have h0 := congrArg Prod.fst he
        have h1 := congrArg Prod.snd he
        dsimp [e] at h0 h1
        ext i; fin_cases i <;> simp [h0, h1]
      rwa [hv_eq, intGramQuad_evenGram] at hv
    · intro hxy
      exact ⟨![x, y], by rwa [intGramQuad_evenGram], rfl⟩
  rw [ModularForm.gramReprCount_def, reprCount_def, ← Set.ncard_coe_finset, ← himg,
    Set.ncard_image_of_injective _ e.injective]

end TauCeti.BinaryQuadraticForm

/-! ### 3. Müller's Multiplicative Factor and Binary Mean-Square Constant -/

namespace ModularForm

/-- Local prime-power value of W. Müller's binary mean-square factor at prime `p` and exponent
`e ≥ 1`. -/
@[expose]
noncomputable def mullerLocalFactor (p e : ℕ) : ℝ :=
  if e = 0 then 1
  else if p = 2 then
    if e = 1 then 1 else if e = 2 then 2 else (e : ℝ) - 1
  else 2 + (1 - 1 / (p : ℝ)) * ((e : ℝ) - 1)

/-- Defining formula for `ModularForm.mullerLocalFactor`. -/
theorem mullerLocalFactor_def (p e : ℕ) :
    mullerLocalFactor p e =
      if e = 0 then 1
      else if p = 2 then
        if e = 1 then 1 else if e = 2 then 2 else (e : ℝ) - 1
      else 2 + (1 - 1 / (p : ℝ)) * ((e : ℝ) - 1) := rfl

/-- W. Müller's multiplicative arithmetic function `A(q)` (`Monatsh. Math.` 113 (1992), 121–159,
Theorem 6.1): `A(0) = 0`, `A(1) = 1`, `A(p^e) = 2 + (1 - 1 / p)(e - 1)` for odd primes `p` and
`e ≥ 1`, and `A(2^1) = 1`, `A(2^2) = 2`, `A(2^e) = e - 1` for `e ≥ 3`. -/
@[expose]
noncomputable def mullerFactor : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, mullerLocalFactor p (n.factorization p)
  map_zero' := rfl

/-- Pointwise defining formula for `ModularForm.mullerFactor`. -/
theorem mullerFactor_def (n : ℕ) :
    mullerFactor n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, mullerLocalFactor p (n.factorization p) :=
  rfl

@[simp]
theorem mullerFactor_one : mullerFactor 1 = 1 := by
  simp [mullerFactor_def]

/-- `ModularForm.mullerFactor` is a multiplicative arithmetic function. -/
theorem isMultiplicative_mullerFactor : mullerFactor.IsMultiplicative := by
  refine ⟨mullerFactor_one, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  rw [mullerFactor_def, mullerFactor_def, mullerFactor_def, ite_eq_right hmn0, ite_eq_right hm0,
    ite_eq_right hn0, hcop.primeFactors_mul,
    Finset.prod_union hcop.disjoint_primeFactors]
  have hfac_m (p : ℕ) (hp : p ∈ m.primeFactors) : (m * n).factorization p = m.factorization p := by
    have hp_not_n : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hp_not_n (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩),
      add_zero]
  have hfac_n (p : ℕ) (hp : p ∈ n.primeFactors) : (m * n).factorization p = n.factorization p := by
    have hp_not_m : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hp_not_m (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩),
      zero_add]
  congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac_m p hp]
  · exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac_n p hp]

private theorem mullerFactor_prime_pow_aux {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) :
    mullerFactor (p ^ e) = mullerLocalFactor p e := by
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  rw [mullerFactor_def, ite_eq_right hpe0, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Evaluation of `ModularForm.mullerFactor` on powers of `2`. -/
@[simp]
theorem mullerFactor_two_pow (e : ℕ) :
    mullerFactor (2 ^ e) = if e ≤ 1 then 1 else if e = 2 then 2 else (e : ℝ) - 1 := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    rw [mullerFactor_prime_pow_aux Nat.prime_two he1]
    simp only [mullerLocalFactor, he0, ↓reduceIte]
    rcases eq_or_lt_of_le he1 with rfl | he2
    · simp
    · have hne1 : ¬ (e ≤ 1) := by omega
      have hne1' : e ≠ 1 := by omega
      simp [hne1, hne1']

/-- Evaluation of `ModularForm.mullerFactor` on odd prime powers `p ^ e` (`e ≥ 1`). -/
@[simp]
theorem mullerFactor_prime_pow_of_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    mullerFactor (p ^ e) = 2 + (1 - 1 / (p : ℝ)) * ((e : ℝ) - 1) := by
  rw [mullerFactor_prime_pow_aux hp he]
  have he0 : e ≠ 0 := by omega
  simp [mullerLocalFactor, he0, hp2]

/-- `ModularForm.mullerFactor q` is strictly positive for all `q ≥ 1`. -/
theorem mullerFactor_pos {q : ℕ} (hq : 1 ≤ q) : 0 < mullerFactor q := by
  have hq0 : q ≠ 0 := by omega
  rw [mullerFactor_def, ite_eq_right hq0]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ q.factorization p :=
    hpr.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)
  have he0 : q.factorization p ≠ 0 := by omega
  rw [mullerLocalFactor, ite_eq_right he0]
  split_ifs with hp2 h1 h2
  · norm_num
  · norm_num
  · have he3 : 3 ≤ q.factorization p := by omega
    have he3R : (3 : ℝ) ≤ (q.factorization p : ℝ) := by exact_mod_cast he3
    linarith
  · have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have h1p : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hpr.one_le) hppos.le
    have heR : (1 : ℝ) ≤ (q.factorization p : ℝ) := by exact_mod_cast he1
    have hmul : 0 ≤ (1 - 1 / (p : ℝ)) * ((q.factorization p : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- W. Müller's binary mean-square leading constant
`A_q = 12 * (mullerFactor q / q) * ∏ p ∈ q.primeFactors, (1 + 1 / p)⁻¹`. -/
@[expose]
noncomputable def mullerBinaryConst (q : ℕ) : ℝ :=
  12 * (mullerFactor q / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹

/-- Defining formula for `ModularForm.mullerBinaryConst`. -/
theorem mullerBinaryConst_def (q : ℕ) :
    mullerBinaryConst q =
      12 * (mullerFactor q / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹ := rfl

/-- `ModularForm.mullerBinaryConst q` is strictly positive for all `q ≥ 1`. -/
theorem mullerBinaryConst_pos {q : ℕ} (hq : 1 ≤ q) : 0 < mullerBinaryConst q := by
  rw [mullerBinaryConst_def]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine mul_pos (mul_pos (by norm_num) (div_pos (mullerFactor_pos hq) hqR)) ?_
  refine Finset.prod_pos fun p hp ↦ inv_pos.mpr ?_
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  positivity

/-- At `q = 3` (Eisenstein hexagonal form `x^2 + x y + y^2`), `mullerBinaryConst 3 = 6`. -/
@[simp]
theorem mullerBinaryConst_three : mullerBinaryConst 3 = 6 := by
  have hm3 : mullerFactor 3 = 2 := by
    simpa using mullerFactor_prime_pow_of_odd Nat.prime_three (by decide) (e := 1) le_rfl
  rw [mullerBinaryConst_def, hm3, Nat.prime_three.primeFactors, Finset.prod_singleton]
  norm_num

/-- At `q = 4` (Gaussian form `x^2 + y^2`), `mullerBinaryConst 4 = 4`. -/
@[simp]
theorem mullerBinaryConst_four : mullerBinaryConst 4 = 4 := by
  have hm4 : mullerFactor 4 = 2 := by
    simpa using mullerFactor_two_pow 2
  have hpf : (4 : ℕ).primeFactors = {2} := by
    simpa [Nat.prime_two.primeFactors] using Nat.primeFactors_pow 2 (by decide : 2 ≠ 0)
  rw [mullerBinaryConst_def, hm4, hpf, Finset.prod_singleton]
  norm_num

/-- At `q = 16` (scaled Gaussian matrix `4 I_2`, `2 x^2 + 2 y^2`), `mullerBinaryConst 16 = 3 / 2`.
-/
@[simp]
theorem mullerBinaryConst_sixteen : mullerBinaryConst 16 = 3 / 2 := by
  have hm16 : mullerFactor 16 = 3 := by
    have h := mullerFactor_two_pow 4
    norm_num at h
    exact h
  have hpf : (16 : ℕ).primeFactors = {2} := by
    simpa [Nat.prime_two.primeFactors] using Nat.primeFactors_pow 2 (by decide : 4 ≠ 0)
  rw [mullerBinaryConst_def, hm16, hpf, Finset.prod_singleton]
  norm_num

end ModularForm
