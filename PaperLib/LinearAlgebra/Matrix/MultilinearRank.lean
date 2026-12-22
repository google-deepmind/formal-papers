/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Algebra.MvPolynomial.BooleanInterpolation

import Mathlib.Algebra.Field.ZMod
import PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multilinear Matrix Polynomials and Hadamard Rank Bounds

This module develops entrywise evaluation of multivariate polynomials at families of matrices and
proves the exponential multilinear matrix rank bound via iterated Hadamard products, together with
the rank lower bound for off-diagonal all-ones (`J - I`) matrices and concrete witnesses over
`ℚ` and characteristic-`2` fields (all proved unconditionally using only standard Lean axioms):

1. **Entrywise matrix polynomial evaluation and iterated Hadamard products**: for
   `B : Fin d → Matrix M N R` and `T : Finset (Fin d)`, `(hadamardProd B T) i j` equals
   `∏ h ∈ T, B h i j`, equals the all-ones rank-one matrix `Matrix.vecMulVec 1 1` when `T = ∅`,
   and satisfies `(hadamardProd B T).rank ≤ n ^ T.card` over any field `F` whenever
   `(B h).rank ≤ n` for all `h ∈ T`.
2. **Multilinear Hadamard expansion and rank bound**: when
   `f ∈ MvPolynomial.restrictDegree (Fin d) F 1`, `evalMatrix f B` expands as a linear combination
   of `hadamardProd B T` over `T : Finset (Fin d)`, yielding `(evalMatrix f B).rank ≤ (n + 1) ^ d`.
3. **Rank lower bound for `J - I`**: any square matrix `P : Matrix H H F` with `0` on the diagonal
   and `1` off the diagonal satisfies `Fintype.card H - 1 ≤ P.rank`, proved via
   `Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) + (-P) = 1`.
4. **Concrete witnesses**: `J - I` on `Fin 3` has rank `3` over `ℚ` and rank `2 = 3 - 1` in
   characteristic `2` (tightness), binary Boolean OR on two rank-`1` matrices achieves rank
   `3 ≤ (1 + 1)^2`, and the non-multilinear polynomial `1 + X 0 + X 0 ^ 2` violates the
   `(1 + 1)^1 = 2` bound on a rank-`1` matrix.

## Main definitions

* `Matrix.evalMatrix`: entrywise evaluation of `f : MvPolynomial (Fin d) R` at
  `B : Fin d → Matrix M N R` (with `Matrix.evalMatrix_def`, `Matrix.evalMatrix_apply`).
* `Matrix.hadamardProd`: iterated Hadamard product over `T : Finset (Fin d)` (with
  `Matrix.hadamardProd_def`, `Matrix.hadamardProd_apply`).

## Main results

* `Matrix.hadamardProd_empty`, `Matrix.hadamardProd_insert`: base and step identities for
  iterated Hadamard products.
* `Matrix.rank_hadamardProd_le`: Hadamard-product rank bound
  `(hadamardProd B T).rank ≤ n ^ T.card`.
* `Matrix.evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree`: multilinear decomposition into
  iterated Hadamard products.
* `Matrix.rank_evalMatrix_multilinear_le`: multilinear matrix rank bound
  `(evalMatrix f B).rank ≤ (n + 1) ^ d`.
* `Matrix.card_sub_one_le_rank_vecMulVec_sub_one`: lower bound `Fintype.card H - 1 ≤ P.rank`
  for `J - I`.
* `Matrix.rank_vecMulVec_sub_one_fin_three_rat`,
  `Matrix.exists_field_rank_vecMulVec_sub_one_fin_three_eq_two`,
  `Matrix.evalMatrix_boolOr_fin_three_rat_witness`,
  `Matrix.not_rank_evalMatrix_le_of_non_multilinear_witness`: concrete sharpness, positive, and
  non-multilinear counterexample witnesses.

## References

* Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991, ISBN 978-0-521-30587-7, doi:10.1017/cbo9780511840371.
* Noga Alon, "Perturbed Identity Matrices Have High Rank: Proof and Applications",
  *Combinatorics, Probability and Computing* **18** (2008), no. 1–2, 3–15,
  doi:10.1017/s0963548307008917.
* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  ISBN 978-0-521-56069-6, doi:10.1017/cbo9780511609589.
* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Entrywise matrix evaluation and iterated Hadamard products -/

section EntrywiseAndHadamard

/-- Entrywise evaluation matrix `(evalMatrix f B) i j = MvPolynomial.eval (fun h ↦ B h i j) f`
of a multivariate polynomial `f : MvPolynomial (Fin d) R` at a family of matrices
`B : Fin d → Matrix M N R`. -/
noncomputable def evalMatrix {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) : Matrix M N R :=
  Matrix.of fun i j ↦ MvPolynomial.eval (fun h ↦ B h i j) f

/-- Unapplied definitional formula for `Matrix.evalMatrix`. -/
theorem evalMatrix_def {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) :
    evalMatrix f B = Matrix.of fun i j ↦ MvPolynomial.eval (fun h ↦ B h i j) f := by
  rfl

/-- Pointwise entry formula for `Matrix.evalMatrix`. -/
@[simp]
theorem evalMatrix_apply {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) (i : M) (j : N) :
    evalMatrix f B i j = MvPolynomial.eval (fun h ↦ B h i j) f := by
  rfl

/-- Iterated Hadamard product of a family of matrices `B : Fin d → Matrix M N R` indexed by a
finite subset `T : Finset (Fin d)`, defined entrywise by `∏ h ∈ T, B h i j`. -/
def hadamardProd {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) : Matrix M N R :=
  Matrix.of fun i j ↦ ∏ h ∈ T, B h i j

/-- Unapplied definitional formula for `Matrix.hadamardProd`. -/
theorem hadamardProd_def {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) :
    hadamardProd B T = Matrix.of fun i j ↦ ∏ h ∈ T, B h i j := by
  rfl

/-- Pointwise entry formula for `Matrix.hadamardProd`. -/
@[simp]
theorem hadamardProd_apply {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) (i : M) (j : N) :
    hadamardProd B T i j = ∏ h ∈ T, B h i j := by
  rfl

/-- The empty iterated Hadamard product equals the all-ones outer product
`Matrix.vecMulVec 1 1`. -/
theorem hadamardProd_empty {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) :
    hadamardProd B ∅ = Matrix.vecMulVec (fun _ : M ↦ (1 : R)) (fun _ : N ↦ (1 : R)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Inserting an element `h ∉ T` multiplies the iterated Hadamard product on the left by `B h`. -/
theorem hadamardProd_insert {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) {h : Fin d} {T : Finset (Fin d)} (hh : h ∉ T) :
    hadamardProd B (insert h T) = B h ⊙ hadamardProd B T := by
  ext i j
  simp [Finset.prod_insert hh]

/-- **Hadamard-product rank inequality**: if `(B h).rank ≤ n` for every `h ∈ T`, then
`(hadamardProd B T).rank ≤ n ^ T.card`. -/
theorem rank_hadamardProd_le {M N F : Type*} [Field F] [Finite N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (T : Finset (Fin d)) (hB : ∀ h ∈ T, (B h).rank ≤ n) :
    (hadamardProd B T).rank ≤ n ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [hadamardProd_empty, Finset.card_empty, pow_zero]
    exact Matrix.rank_vecMulVec_le _ _
  | @insert h T hh ih =>
    rw [hadamardProd_insert B hh, Finset.card_insert_of_notMem hh, pow_succ']
    have hBh : (B h).rank ≤ n := hB h (Finset.mem_insert_self h T)
    have hBT : (hadamardProd B T).rank ≤ n ^ T.card :=
      ih (fun k hk ↦ hB k (Finset.mem_insert_of_mem hk))
    calc
      (B h ⊙ hadamardProd B T).rank
          ≤ (B h).rank * (hadamardProd B T).rank :=
            Matrix.rank_hadamard_le (B h) (hadamardProd B T)
      _ ≤ n * n ^ T.card := Nat.mul_le_mul hBh hBT

end EntrywiseAndHadamard

/-! ### 2. Multilinear Hadamard expansion and rank bound -/

section MultilinearRankBound

/-- Expansion of `evalMatrix f B` as a linear combination of iterated Hadamard products
`hadamardProd B T` whenever `f ∈ MvPolynomial.restrictDegree (Fin d) R 1`. -/
theorem evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree {M N R : Type*} [CommSemiring R]
    {d : ℕ} {f : MvPolynomial (Fin d) R}
    (hf : f ∈ MvPolynomial.restrictDegree (Fin d) R 1) (B : Fin d → Matrix M N R) :
    evalMatrix f B =
      ∑ T : Finset (Fin d), f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T := by
  ext i j
  rw [evalMatrix_apply,
    MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one hf (fun h ↦ B h i j)]
  simp [Matrix.sum_apply]

private theorem rank_smul_le {M N F : Type*} [Field F] [Finite N]
    (c : F) (A : Matrix M N F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

private theorem rank_sum_le {ι M N F : Type*} [Field F] [Finite N]
    (s : Finset ι) (A : ι → Matrix M N F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.rank_add_le (A i) (∑ j ∈ s, A j)).trans (Nat.add_le_add_left ih _)

private theorem sum_pow_card_subsets (d n : ℕ) :
    (∑ T : Finset (Fin d), n ^ T.card) = (n + 1) ^ d := by
  have hprod := Finset.prod_one_add (Finset.univ : Finset (Fin d)) (f := fun _ ↦ n)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.powerset_univ] at hprod
  simpa [add_comm] using hprod.symm

/-- **Multilinear matrix polynomial rank bound**: if `B : Fin d → Matrix M N F` satisfies
`(B h).rank ≤ n` for all `h : Fin d` and `f ∈ MvPolynomial.restrictDegree (Fin d) F 1`, then
`(evalMatrix f B).rank ≤ (n + 1) ^ d`. -/
theorem rank_evalMatrix_multilinear_le {M N F : Type*} [Field F] [Finite N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (hB : ∀ h : Fin d, (B h).rank ≤ n)
    {f : MvPolynomial (Fin d) F} (hf : f ∈ MvPolynomial.restrictDegree (Fin d) F 1) :
    (evalMatrix f B).rank ≤ (n + 1) ^ d := by
  rw [evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree hf B]
  calc
    (∑ T : Finset (Fin d), f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T).rank
        ≤ ∑ T : Finset (Fin d),
            (f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T).rank :=
          rank_sum_le Finset.univ _
    _ ≤ ∑ T : Finset (Fin d), (hadamardProd B T).rank :=
          Finset.sum_le_sum fun _ _ ↦ rank_smul_le _ _
    _ ≤ ∑ T : Finset (Fin d), n ^ T.card :=
          Finset.sum_le_sum fun T _ ↦ rank_hadamardProd_le B T (fun h _ ↦ hB h)
    _ = (n + 1) ^ d := sum_pow_card_subsets d n

end MultilinearRankBound

/-! ### 3. Rank lower bound for `J - I` and concrete witnesses -/

section LowerBoundAndWitnesses

/-- **Rank lower bound for `J - I`**: over any field `F`, any matrix `P : Matrix H H F` with
diagonal entries `0` and off-diagonal entries `1` satisfies `Fintype.card H - 1 ≤ P.rank`. -/
theorem card_sub_one_le_rank_vecMulVec_sub_one {H F : Type*} [Field F] [Fintype H] [DecidableEq H]
    {P : Matrix H H F} (hP : ∀ h t : H, P h t = if h = t then 0 else 1) :
    Fintype.card H - 1 ≤ P.rank := by
  let J : Matrix H H F := Matrix.vecMulVec (fun _ : H ↦ (1 : F)) (fun _ : H ↦ (1 : F))
  have hId : (1 : Matrix H H F) = J + (-P) := by
    ext h t
    simp only [J, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, mul_one,
      hP h t, Matrix.one_apply]
    by_cases hht : h = t <;> simp [hht]
  have h1 : Fintype.card H ≤ J.rank + P.rank := by
    calc
      Fintype.card H
          = (1 : Matrix H H F).rank := Matrix.rank_one.symm
      _ = (J + (-P)).rank := by rw [hId]
      _ ≤ J.rank + (-P).rank := Matrix.rank_add_le J (-P)
      _ = J.rank + P.rank := by rw [Matrix.rank_neg]
  have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  omega

/-- Concrete `Fin 3` witness over `ℚ` for `J - I`: for `P i j = if i = j then 0 else 1`, the
general bound gives `Fintype.card (Fin 3) - 1 ≤ P.rank` (`2 ≤ P.rank`), while `P.det = 2 ≠ 0`
gives `P.rank = 3`. -/
theorem rank_vecMulVec_sub_one_fin_three_rat :
    let P : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun h t ↦ if h = t then 0 else 1
    Fintype.card (Fin 3) - 1 ≤ P.rank ∧ P.rank = 3 := by
  intro P
  refine ⟨card_sub_one_le_rank_vecMulVec_sub_one (fun _ _ ↦ rfl), ?_⟩
  have hdet : P.det = 2 := by
    rw [Matrix.det_fin_three]
    norm_num [P]
  have hne : P.det ≠ 0 := by rw [hdet]; norm_num
  simpa using Matrix.rank_of_det_ne_zero hne

/-- Sharpness witness for `card_sub_one_le_rank_vecMulVec_sub_one`: over `ZMod 2`, the `3 × 3`
matrix `J - I` attains equality `P.rank = Fintype.card (Fin 3) - 1 = 2`. -/
theorem exists_field_rank_vecMulVec_sub_one_fin_three_eq_two :
    ∃ (F : Type) (_ : Field F),
      let P : Matrix (Fin 3) (Fin 3) F := Matrix.of fun h t ↦ if h = t then 0 else 1
      P.rank = Fintype.card (Fin 3) - 1 := by
  refine ⟨ZMod 2, inferInstance, ?_⟩
  intro P
  have hlow : Fintype.card (Fin 3) - 1 ≤ P.rank :=
    card_sub_one_le_rank_vecMulVec_sub_one (fun _ _ ↦ rfl)
  let L : Matrix (Fin 3) (Fin 2) (ZMod 2) := ![![1, 0], ![0, 1], ![1, 1]]
  let R : Matrix (Fin 2) (Fin 3) (ZMod 2) := ![![0, 1, 1], ![1, 0, 1]]
  have hLR : P = L * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hup : P.rank ≤ 2 := by
    rw [hLR]
    exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width
  simp only [Fintype.card_fin] at hlow ⊢
  omega

/-- Positive witness for `rank_evalMatrix_multilinear_le`: evaluating the multilinear binary OR
polynomial `X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℚ` on two explicit rank-`1` matrices
over `ℚ` yields a `3 × 3` matrix of rank `3 ≤ (1 + 1)^2`. -/
theorem evalMatrix_boolOr_fin_three_rat_witness :
    let f : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1
    let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
      ![Matrix.vecMulVec ![1, 0, 1] ![1, 1, 0],
        Matrix.vecMulVec ![0, 1, 1] ![0, 1, 1]]
    f ∈ MvPolynomial.restrictDegree (Fin 2) ℚ 1 ∧
      (∀ h : Fin 2, (B h).rank ≤ 1) ∧
      (evalMatrix f B).rank = 3 ∧
      (evalMatrix f B).rank ≤ (1 + 1) ^ 2 := by
  intro f B
  have hf_mem : f ∈ MvPolynomial.restrictDegree (Fin 2) ℚ 1 := by
    refine (MvPolynomial.restrictDegree (Fin 2) ℚ 1).sub_mem
      ((MvPolynomial.restrictDegree (Fin 2) ℚ 1).add_mem
        (MvPolynomial.X_mem_restrictDegree_one 0)
        (MvPolynomial.X_mem_restrictDegree_one 1)) ?_
    have hexp : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
        MvPolynomial.indicatorMonomial ({0, 1} : Finset (Fin 2)) := by
      ext i
      fin_cases i <;> simp
    have hmul : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (MvPolynomial.indicatorMonomial ({0, 1} : Finset (Fin 2))) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hexp]
    rw [hmul]
    exact MvPolynomial.monomial_indicatorMonomial_mem_restrictDegree_one {0, 1} 1
  have hB_rank : ∀ h : Fin 2, (B h).rank ≤ 1 := by
    intro h
    fin_cases h
    · exact Matrix.rank_vecMulVec_le _ _
    · exact Matrix.rank_vecMulVec_le _ _
  have hdet : (evalMatrix f B).det = 1 := by
    have heval : ∀ i j : Fin 3,
        evalMatrix f B i j =
          B 0 i j + B 1 i j - B 0 i j * B 1 i j := by
      intro i j
      simp [f, evalMatrix_apply]
    rw [Matrix.det_fin_three]
    simp only [heval]
    norm_num [B, Matrix.vecMulVec_apply]
  have hrank : (evalMatrix f B).rank = 3 := by
    have hne : (evalMatrix f B).det ≠ 0 := by rw [hdet]; norm_num
    simpa using Matrix.rank_of_det_ne_zero hne
  refine ⟨hf_mem, hB_rank, hrank, ?_⟩
  omega

/-- Negative sharpness witness showing that the multilinearity hypothesis
`f ∈ MvPolynomial.restrictDegree (Fin d) F 1` cannot be omitted from
`rank_evalMatrix_multilinear_le`: the quadratic polynomial `1 + X 0 + X 0 ^ 2` evaluated on a
rank-`1` matrix `B 0 : Matrix (Fin 3) (Fin 3) ℚ` yields rank `3 > (1 + 1)^1`. -/
theorem not_rank_evalMatrix_le_of_non_multilinear_witness :
    let f : MvPolynomial (Fin 1) ℚ := 1 + MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2
    let B : Fin 1 → Matrix (Fin 3) (Fin 3) ℚ :=
      fun _ ↦ Matrix.vecMulVec ![0, 1, 2] ![0, 1, 2]
    f ∉ MvPolynomial.restrictDegree (Fin 1) ℚ 1 ∧
      (∀ h : Fin 1, (B h).rank ≤ 1) ∧
      (evalMatrix f B).rank = 3 ∧
      ¬ (evalMatrix f B).rank ≤ (1 + 1) ^ 1 := by
  intro f B
  have hf_not : f ∉ MvPolynomial.restrictDegree (Fin 1) ℚ 1 := by
    intro hmem
    let m : Fin 1 →₀ ℕ := Finsupp.single 0 2
    have hsq : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) =
        MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hcoeff : f.coeff m = 1 := by
      have hm0 : m ≠ 0 := by
        intro h
        have h0 := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp [m] at h0
      have hm1 : m ≠ Finsupp.single (0 : Fin 1) 1 := by
        intro h
        have h0 := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h
        simp [m] at h0
      simp [f, hsq, MvPolynomial.coeff_one, MvPolynomial.coeff_X,
        MvPolynomial.coeff_monomial, hm0, hm1]
    have hsupp : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      norm_num
    have hle := (MvPolynomial.mem_restrictDegree_one_iff f).mp hmem m hsupp 0
    simp [m] at hle
  have hB_rank : ∀ h : Fin 1, (B h).rank ≤ 1 := fun _ ↦ Matrix.rank_vecMulVec_le _ _
  have hdet : (evalMatrix f B).det = 4 := by
    have heval : ∀ i j : Fin 3,
        evalMatrix f B i j = 1 + B 0 i j + (B 0 i j) ^ 2 := by
      intro i j
      simp [f, evalMatrix_apply]
    rw [Matrix.det_fin_three]
    simp only [heval]
    norm_num [B, Matrix.vecMulVec_apply]
  have hrank : (evalMatrix f B).rank = 3 := by
    have hne : (evalMatrix f B).det ≠ 0 := by rw [hdet]; norm_num
    simpa using Matrix.rank_of_det_ne_zero hne
  refine ⟨hf_not, hB_rank, hrank, ?_⟩
  omega

end LowerBoundAndWitnesses

end Matrix
