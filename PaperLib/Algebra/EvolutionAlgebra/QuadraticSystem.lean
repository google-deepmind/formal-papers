module

public import PaperLib.Algebra.EvolutionAlgebra.Idempotent
public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic Idempotent Systems and the Solvability Conjecture

This module analyzes the quadratic matrix equation $x_i^2 = \sum_{j=1}^n A_{ij} x_j$ over
algebraically closed fields and applies it to idempotents and solvability in finite-dimensional
evolution algebras:

1. **Quadratic matrix equations over algebraically closed fields**:
   - `EvolutionAlgebra.exists_ne_zero_sq_eq_mulVec`: for every invertible $n \times n$ matrix $A$
     ($n \ge 1$) over an algebraically closed field $K$, the system $x_i^2 = \sum_j A_{ij} x_j$
     admits a nonzero solution $x \in K^n$.
   - `EvolutionAlgebra.exists_card_support_ge_two_sq_eq_mulVec`: when $n \ge 2$ and $\det A \neq 0$,
     there exists a solution $x \in K^n$ with at least two nonzero coordinates (proved in
     arbitrary characteristic via the $2^n$-dimensional coordinate ring `idempotentQuot A`,
     Jacobian non-singularity at solutions of support size at most $1$, and Nakayama's lemma).
   - `EvolutionAlgebra.exists_isNonzeroIdempotent_card_support_ge_two_ofMatrix` and
     `EvolutionAlgebra.exists_isNonzeroIdempotent_card_support_ge_two`: every finite-dimensional
     perfect evolution algebra of dimension $n \ge 2$ over an algebraically closed field admits a
     nonzero idempotent whose support relative to a natural basis has cardinality at least $2$.
2. **Sharpness counterexamples**:
   - `EvolutionAlgebra.not_exists_card_support_ge_two_fin1_complex`: over $\mathbb{C}$ in dimension
     $1$, the identity matrix has nonzero determinant while every vector has support size at most
     $1$.
   - `EvolutionAlgebra.realCounterexampleMatrix`, `EvolutionAlgebra.det_realCounterexampleMatrix`,
     and `EvolutionAlgebra.realCounterexampleMatrix_solutions`: over $\mathbb{R}$ in dimension $3$,
     an invertible matrix whose only real solutions are $(0, 0, 0)$ and $(1, 0, 0)$.
3. **Canonical open-conjecture predicate (`EvolutionAlgebra.SolvabilityConjecture`)**:
   - Formulates the García-Martínez--Pérez-Rodríguez solvability conjecture for finite-dimensional
     complex evolution algebras (`solvabilityConjecture_def`, `solvabilityConjecture_iff`), proves
     the unconditional implications (`not_isSolvable_of_exists_isNonzeroIdempotent` and
     `nonzeroIdempotents_eq_empty_iff_eq_zero_of_mulVec_sq`), establishes the conjecture
     unconditionally in dimensions $1$ and $2$ (`solvabilityConjecture_of_finrank_eq_one`,
     `solvabilityConjecture_of_finrank_eq_two`), and records the two non-solvable $2$-dimensional
     complex test matrices `solvableTestMatrix₁` and `solvableTestMatrix₂`.

## Main declarations

- **Quadratic systems over algebraically closed fields**: `exists_ne_zero_sq_eq_mulVec`,
  `exists_card_support_ge_two_sq_eq_mulVec`,
  `exists_isNonzeroIdempotent_card_support_ge_two_ofMatrix`,
  `exists_isNonzeroIdempotent_card_support_ge_two`
- **Sharpness counterexamples**: `not_exists_card_support_ge_two_fin1_complex`,
  `realCounterexampleMatrix`, `realCounterexampleMatrix_def`, `realCounterexampleMatrix_apply`,
  `det_realCounterexampleMatrix`, `realCounterexampleMatrix_solutions`,
  `forall_card_support_le_one_realCounterexampleMatrix`
- **Solvability conjecture and low-dimensional verification**: `SolvabilityConjecture`,
  `solvabilityConjecture_def`, `solvabilityConjecture_iff`,
  `not_isSolvable_of_exists_isNonzeroIdempotent`,
  `nonzeroIdempotents_eq_empty_iff_eq_zero_of_mulVec_sq`,
  `solvabilityConjecture_of_finrank_eq_one`, `solvabilityConjecture_of_finrank_eq_two`,
  `solvableTestMatrix₁`, `solvableTestMatrix₁_def`, `solvableTestMatrix₁_apply`,
  `stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₁`,
  `not_isSolvable_ofMatrix_solvableTestMatrix₁`,
  `solvableTestMatrix₂`, `solvableTestMatrix₂_def`, `solvableTestMatrix₂_apply`,
  `stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₂`,
  `not_isSolvable_ofMatrix_solvableTestMatrix₂`

## Source correspondence

- Coordinate ring `idempotentQuot`, dimension `2 ^ n`, and character bijection follow
  `PaperLib.Algebra.EvolutionAlgebra.Idempotent` and
  `PaperLib.Algebra.EvolutionAlgebra.Support`.
- Existence of solutions with at least two nonzero coordinates over algebraically closed fields,
  real sharpness counterexamples, and the solvability conjecture for complex evolution algebras
  follow Xabier García-Martínez and Andrés Pérez-Rodríguez, *A note on complete evolution
  algebras* (2025).

## References

* Xabier García-Martínez, Andrés Pérez-Rodríguez, *A note on complete evolution algebras*,
  arXiv:2512.12418 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EvolutionAlgebra

/-! ### 1. Quadratic Matrix Equations over Algebraically Closed Fields -/

section QuadraticMatrixSystem

private lemma nat_add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
    omega

private lemma finrank_eq_one_of_isAlgClosed {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Module.Finite K L] : Module.finrank K L = 1 := by
  by_contra hne1
  have hnotbij : ¬ Function.Bijective (algebraMap K L) :=
    mt (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := K) (E := L)).mpr hne1
  have hnotsurj : ¬ Function.Surjective (algebraMap K L) :=
    fun hsurj ↦ hnotbij ⟨(algebraMap K L).injective, hsurj⟩
  rw [Function.Surjective] at hnotsurj
  push Not at hnotsurj
  obtain ⟨α, hα⟩ := hnotsurj
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible hint
  obtain ⟨r, hr⟩ :=
    IsAlgClosed.exists_root (minpoly K α) (Polynomial.degree_pos_of_irreducible hirr).ne'
  have hdeg1 : (minpoly K α).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (Polynomial.degree_eq_one_of_irreducible_of_root hirr hr)
  let F : IntermediateField K L := IntermediateField.adjoin K {α}
  have hbot : F = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp (by rw [IntermediateField.adjoin.finrank hint, hdeg1])
  have hmem : α ∈ (⊥ : IntermediateField K L) := by
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self K α
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  exact hα c hc

private noncomputable def evalPoint {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hx : ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) :
    idempotentQuot A →ₐ[K] K :=
  Ideal.Quotient.liftₐ (idempotentIdeal A) (MvPolynomial.aeval x) fun p hp ↦ by
    rw [idempotentIdeal_def] at hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rintro _ ⟨i, rfl⟩
    simp [map_sub, map_pow, map_sum, map_mul, hx i]

private lemma evalPoint_mk_X {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) (hx : ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) (i : Fin n) :
    evalPoint A x hx (Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i)) = x i := by
  change MvPolynomial.aeval x (MvPolynomial.X i) = x i
  simp

private lemma sub_algebraMap_evalPoint_mem_span {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hx : ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) (q : idempotentQuot A) :
    q - algebraMap K (idempotentQuot A) (evalPoint A x hx q) ∈
      Ideal.span (Set.range fun i : Fin n ↦
        Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i) -
          algebraMap K (idempotentQuot A) (x i)) := by
  let Q := idempotentQuot A
  let Xbar : Fin n → Q := fun i ↦ Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i)
  let I_x : Ideal Q := Ideal.span (Set.range fun i : Fin n ↦ Xbar i - algebraMap K Q (x i))
  have hq : q ∈ Submodule.span K (Set.range fun U : Finset (Fin n) ↦ ∏ i ∈ U, Xbar i) := by
    rw [span_squarefree_eq_top A]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by
      rw [map_add, map_add, show (a + b) - (algebraMap K Q (evalPoint A x hx a) +
        algebraMap K Q (evalPoint A x hx b)) =
        (a - algebraMap K Q (evalPoint A x hx a)) +
        (b - algebraMap K Q (evalPoint A x hx b)) by abel]
      exact I_x.add_mem ha hb)
    (fun c a _ ha ↦ by
      have hca : c • a = algebraMap K Q c * a := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [map_smul, smul_eq_mul, map_mul, hca, ← mul_sub]
      exact I_x.mul_mem_left _ ha) hq
  rintro _ ⟨U, rfl⟩
  dsimp only
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U haU ih =>
    rw [Finset.prod_insert haU, map_mul, evalPoint_mk_X, map_mul]
    set P : Q := ∏ i ∈ U, Xbar i
    have hid : Xbar a * P - algebraMap K Q (x a) * algebraMap K Q (evalPoint A x hx P) =
        (Xbar a - algebraMap K Q (x a)) * P +
          algebraMap K Q (x a) * (P - algebraMap K Q (evalPoint A x hx P)) := by
      ring
    rw [hid]
    exact I_x.add_mem (I_x.mul_mem_right P (Ideal.subset_span ⟨a, rfl⟩))
      (I_x.mul_mem_left _ ih)

private noncomputable def jacobianAt {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (if i = j then 2 * x i else 0) - A i j

private lemma jacobianAt_det_ne_zero {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) (x : Fin n → K)
    (hx : ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j)
    (hsupp : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ 1) :
    (jacobianAt A x).det ≠ 0 := by
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  by_cases hx0 : x = 0
  · have hJ : jacobianAt A x = -A := by
      ext i j
      simp [jacobianAt, hx0]
    rw [hJ, Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n hneg1) hdet
  · obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx0
    have hxi_zero : ∀ i : Fin n, i ≠ k → x i = 0 := by
      intro i hik
      by_contra hxi
      have hsub : ({i, k} : Finset (Fin n)) ⊆ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> assumption
      have hcard : 2 ≤ (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card :=
        (Finset.card_pair hik) ▸ Finset.card_le_card hsub
      omega
    have hsum : ∀ i : Fin n, ∑ j : Fin n, A i j * x j = A i k * x k := fun i ↦
      Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hxi_zero j hjk, mul_zero])
        (fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim)
    have hxk_eq : x k = A k k := by
      have hkk := hx k
      rw [hsum k, sq] at hkk
      exact mul_right_cancel₀ hxk hkk
    have hAkk_ne : A k k ≠ 0 := hxk_eq ▸ hxk
    have hAik_zero : ∀ i : Fin n, i ≠ k → A i k = 0 := by
      intro i hik
      have hi : (0 : K) = A i k * A k k := by
        simpa [hxi_zero i hik, hsum i, hxk_eq] using hx i
      exact (mul_eq_zero.mp hi.symm).resolve_right hAkk_ne
    have hJ : jacobianAt A x = (-A).updateCol k ((-1 : K) • fun i ↦ (-A) i k) := by
      ext i j
      by_cases hjk : j = k
      · rcases hjk with rfl
        simp only [jacobianAt, Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply,
          smul_eq_mul, Matrix.neg_apply, neg_mul, one_mul, neg_neg]
        by_cases hij : i = j
        · rcases hij with rfl
          rw [ite_eq_left rfl, hxk_eq]
          ring
        · rw [ite_eq_right hij, zero_sub, hAik_zero i hij, neg_zero]
      · simp only [jacobianAt, Matrix.of_apply, Matrix.updateCol_ne hjk, Matrix.neg_apply]
        by_cases hij : i = j
        · rcases hij with rfl
          rw [ite_eq_left rfl, hxi_zero i hjk, mul_zero, zero_sub]
        · rw [ite_eq_right hij, zero_sub]
    have hself : (-A).updateCol k (fun i ↦ (-A) i k) = -A := by
      ext i j
      by_cases hjk : j = k
      · rcases hjk with rfl
        simp
      · simp [Matrix.updateCol_ne hjk]
    rw [hJ, Matrix.det_updateCol_smul, hself, Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero hneg1 (mul_ne_zero (pow_ne_zero n hneg1) hdet)

private lemma exists_nakayama_idempotent_at {n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) (x : Fin n → K)
    (hx : ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j)
    (hsupp : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ 1) :
    ∃ e : idempotentQuot A,
      evalPoint A x hx e = 1 ∧ ∀ q : idempotentQuot A, q * e = evalPoint A x hx q • e := by
  classical
  let Q := idempotentQuot A
  let ev := evalPoint A x hx
  let Xbar : Fin n → Q := fun i ↦ Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i)
  let y : Fin n → Q := fun i ↦ Xbar i - algebraMap K Q (x i)
  let 𝔪 : Ideal Q := RingHom.ker ev.toRingHom
  have hy_mem : ∀ i : Fin n, y i ∈ 𝔪 := fun i ↦ by
    change ev (Xbar i - algebraMap K Q (x i)) = 0
    rw [map_sub, evalPoint_mk_X, AlgHom.commutes]
    simp
  have h𝔪_eq : 𝔪 = Ideal.span (Set.range y) := by
    refine le_antisymm (fun q hq ↦ ?_) (Ideal.span_le.mpr ?_)
    · have hq0 : ev q = 0 := hq
      have hsub := sub_algebraMap_evalPoint_mem_span A x hx q
      rwa [hq0, map_zero, sub_zero] at hsub
    · rintro _ ⟨i, rfl⟩
      exact hy_mem i
  let J := jacobianAt A x
  have hJdet : J.det ≠ 0 := jacobianAt_det_ne_zero A hdet x hx hsupp
  have hjac_row : ∀ i : Fin n, ∑ j : Fin n, J i j • y j = - (y i * y i) := by
    intro i
    have hsq_expand : Xbar i ^ 2 =
        y i * y i + (2 * x i) • y i + algebraMap K Q (x i ^ 2) := by
      have h1 : Xbar i = y i + algebraMap K Q (x i) := (sub_add_cancel _ _).symm
      rw [h1]
      have h2 : (y i + algebraMap K Q (x i)) ^ 2 =
          y i * y i + algebraMap K Q (2 * x i) * y i + algebraMap K Q (x i ^ 2) := by
        simp only [map_mul, map_ofNat, map_pow]
        ring
      rw [h2, ← Algebra.smul_def]
    have hsum_expand : ∑ j : Fin n, A i j • Xbar j =
        (∑ j : Fin n, A i j • y j) + algebraMap K Q (∑ j : Fin n, A i j * x j) := by
      have hterm : ∀ j : Fin n, A i j • Xbar j =
          A i j • y j + algebraMap K Q (A i j * x j) := fun j ↦ by
        have h1 : Xbar j = y j + algebraMap K Q (x j) := (sub_add_cancel _ _).symm
        rw [h1, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul,
          ← Algebra.algebraMap_eq_smul_one]
      simp_rw [hterm, Finset.sum_add_distrib, ← map_sum]
    have hrel : y i * y i + (2 * x i) • y i = ∑ j : Fin n, A i j • y j := by
      have hmk := mk_X_sq A i
      change Xbar i ^ 2 = ∑ j : Fin n, A i j • Xbar j at hmk
      rw [hsq_expand, hsum_expand, hx i] at hmk
      exact add_right_cancel hmk
    have hJ : ∀ j : Fin n, J i j • y j =
        (if i = j then (2 * x i) • y j else 0) - A i j • y j := fun j ↦ by
      simp only [J, jacobianAt, Matrix.of_apply, sub_smul]
      split_ifs <;> simp
    simp only [hJ, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [eq_neg_iff_add_eq_zero, ← hrel]
    abel
  have hle_sq : 𝔪 ≤ 𝔪 • 𝔪 := by
    rw [h𝔪_eq, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hadj_sum : J.det • y k = ∑ i : Fin n, J.adjugate k i • (- (y i * y i)) := by
      calc J.det • y k
          = ∑ j : Fin n, (J.det * (1 : Matrix (Fin n) (Fin n) K) k j) • y j := by
              simp [Matrix.one_apply]
        _ = ∑ j : Fin n, (∑ i : Fin n, J.adjugate k i * J i j) • y j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h : J.det * (1 : Matrix (Fin n) (Fin n) K) k j =
                  ∑ i : Fin n, J.adjugate k i * J i j := by
                simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using
                  (congrFun (congrFun (Matrix.adjugate_mul J) k) j).symm
              rw [h]
        _ = ∑ j : Fin n, ∑ i : Fin n, J.adjugate k i • (J i j • y j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
        _ = ∑ i : Fin n, J.adjugate k i • ∑ j : Fin n, J i j • y j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
        _ = ∑ i : Fin n, J.adjugate k i • (- (y i * y i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hjac_row i]
    have hy_eq : y k = J.det⁻¹ • ∑ i : Fin n, J.adjugate k i • (- (y i * y i)) := by
      rw [← hadj_sum, smul_smul, inv_mul_cancel₀ hJdet, one_smul]
    have hKsmul : ∀ (c : K) (z : Q), z ∈ 𝔪 • 𝔪 → c • z ∈ 𝔪 • 𝔪 := fun c z hz ↦ by
      rw [← algebraMap_smul Q c z]
      exact (𝔪 • 𝔪).smul_mem (algebraMap K Q c) hz
    rw [hy_eq, ← h𝔪_eq]
    refine hKsmul J.det⁻¹ _ (Submodule.sum_mem _ fun i _ ↦ hKsmul (J.adjugate k i) _ ?_)
    exact (𝔪 • 𝔪).neg_mem (Submodule.smul_mem_smul (hy_mem i) (hy_mem i))
  have hfg : 𝔪.FG := ⟨Finset.univ.image y, by simp [h𝔪_eq]⟩
  obtain ⟨e, he_sub, he_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 𝔪 hfg hle_sq
  refine ⟨e, ?_, fun q ↦ ?_⟩
  · have h0 : ev (e - 1) = 0 := he_sub
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  · have hq_mem : q - algebraMap K Q (ev q) ∈ 𝔪 := by
      change ev (q - algebraMap K Q (ev q)) = 0
      rw [map_sub, AlgHom.commutes]
      simp
    have h0 : e • (q - algebraMap K Q (ev q)) = 0 := he_ann _ hq_mem
    rw [smul_eq_mul, mul_sub, mul_comm e (algebraMap K Q _), ← Algebra.smul_def, mul_comm e q]
      at h0
    exact sub_eq_zero.mp h0

/-- Over an algebraically closed field `K`, for any `n ≥ 1` and any invertible matrix
`A : Matrix (Fin n) (Fin n) K`, the quadratic system `x i ^ 2 = ∑ j, A i j * x j` admits a
nonzero solution `x : Fin n → K`. -/
theorem exists_ne_zero_sq_eq_mulVec {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) :
    ∃ x : Fin n → K, (∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) ∧ x ≠ 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let ω : Matrix (Fin n) (Fin n) K := A.transpose⁻¹
  have hunitT : IsUnit A.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hdetω : ω.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hunitT.ne_zero
  have hperf : NonAssocAlgebra.IsPerfect K (OfMatrix ω) :=
    (isPerfect_ofMatrix_iff_det_ne_zero ω).mpr hdetω
  obtain ⟨u, hu_ne, hu_sq⟩ :=
    exists_isNonzeroIdempotent_of_isAlgClosed (stdBasis ω) (isNaturalBasis_stdBasis ω) hperf
  have hmem : u ∈ NonAssocAlgebra.idempotents (OfMatrix ω) := hu_sq
  rw [mem_idempotents_ofMatrix_iff_sq_eq ω hdetω] at hmem
  have hω_inv : ω.transpose⁻¹ = A := by
    have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    simp only [ω]
    rw [← Matrix.transpose_nonsing_inv A, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv A hunitA]
  rw [hω_inv] at hmem
  exact ⟨u, hmem, hu_ne⟩

/-- Over an algebraically closed field `K`, for any `n ≥ 2` and any invertible matrix
`A : Matrix (Fin n) (Fin n) K`, the quadratic system `x i ^ 2 = ∑ j, A i j * x j` admits a
solution `x : Fin n → K` with at least two nonzero coordinates. -/
theorem exists_card_support_ge_two_sq_eq_mulVec {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) :
    ∃ x : Fin n → K,
      (∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j) ∧
        2 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := by
  classical
  by_contra hcontra
  let S : Set (Fin n → K) := {x | ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, A i j * x j}
  have hsupp_le : ∀ x ∈ S, (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card ≤ 1 := by
    intro x hx
    by_contra hgt
    exact hcontra ⟨x, hx, by omega⟩
  let T : Finset (Fin n → K) :=
    insert (0 : Fin n → K) (Finset.univ.image fun k : Fin n ↦ fun i : Fin n ↦
      if i = k then A k k else 0)
  have hS_sub : S ⊆ (T : Set (Fin n → K)) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx0
      have hxi_zero : ∀ i : Fin n, i ≠ k → x i = 0 := by
        intro i hik
        by_contra hxi
        have hsub : ({i, k} : Finset (Fin n)) ⊆ Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl <;> assumption
        have hcard : 2 ≤ (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card :=
          (Finset.card_pair hik) ▸ Finset.card_le_card hsub
        have := hsupp_le x hx
        omega
      have hsum : ∑ j : Fin n, A k j * x j = A k k * x k :=
        Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hxi_zero j hjk, mul_zero])
          (fun hk_mem ↦ (hk_mem (Finset.mem_univ k)).elim)
      have hxk_eq : x k = A k k := by
        have hkk := hx k
        rw [hsum, sq] at hkk
        exact mul_right_cancel₀ hxk hkk
      have hx_fun : x = fun i : Fin n ↦ if i = k then A k k else 0 := by
        ext i
        by_cases hik : i = k
        · subst hik
          simp [hxk_eq]
        · simp [hik, hxi_zero i hik]
      rw [hx_fun]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  have hS_fin : S.Finite := T.finite_toSet.subset hS_sub
  let S_fin : Finset (Fin n → K) := hS_fin.toFinset
  have hS_card : S_fin.card ≤ n + 1 := by
    have hsub : S_fin ⊆ T := fun x hx ↦ Finset.mem_coe.mp (hS_sub (hS_fin.mem_toFinset.mp hx))
    have h1 : S_fin.card ≤ T.card := Finset.card_le_card hsub
    have h2 : T.card ≤ (Finset.univ.image fun k : Fin n ↦ fun i : Fin n ↦
        if i = k then A k k else 0).card + 1 := Finset.card_insert_le _ _
    have h3 : (Finset.univ.image fun k : Fin n ↦ fun i : Fin n ↦
        if i = k then A k k else 0).card ≤ n :=
      (Finset.card_image_le).trans_eq (Fintype.card_fin n)
    omega
  let Q := idempotentQuot A
  have hex_idem : ∀ x : S_fin, ∃ e : Q,
      evalPoint A x.val (hS_fin.mem_toFinset.mp x.property) e = 1 ∧
        ∀ q : Q, q * e = evalPoint A x.val (hS_fin.mem_toFinset.mp x.property) q • e := fun x ↦
    exists_nakayama_idempotent_at A hdet x.val (hS_fin.mem_toFinset.mp x.property)
      (hsupp_le x.val (hS_fin.mem_toFinset.mp x.property))
  let e : S_fin → Q := fun x ↦ Classical.choose (hex_idem x)
  have he_one : ∀ x : S_fin, evalPoint A x.val (hS_fin.mem_toFinset.mp x.property) (e x) = 1 :=
      fun x ↦
    (Classical.choose_spec (hex_idem x)).1
  have he_mul : ∀ (x : S_fin) (q : Q),
      q * e x = evalPoint A x.val (hS_fin.mem_toFinset.mp x.property) q • e x := fun x ↦
    (Classical.choose_spec (hex_idem x)).2
  let I_S : Ideal Q := Ideal.span (Set.range e)
  have hI_top : I_S = ⊤ := by
    by_contra hI_ne
    obtain ⟨𝔓, hmax, hI_le⟩ := Ideal.exists_le_maximal I_S hI_ne
    let _ : Field (Q ⧸ 𝔓) := Ideal.Quotient.field 𝔓
    have _ : Module.Finite K (Q ⧸ 𝔓) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ K 𝔓).toLinearMap
        Ideal.Quotient.mk_surjective
    have hdimP : Module.finrank K (Q ⧸ 𝔓) = 1 := finrank_eq_one_of_isAlgClosed
    have hbij : Function.Bijective (algebraMap K (Q ⧸ 𝔓)) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := K) (E := Q ⧸ 𝔓)).mp hdimP
    let iso : (Q ⧸ 𝔓) ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (Q ⧸ 𝔓)) hbij).symm
    let ψ : Q →ₐ[K] K := iso.toAlgHom.comp (Ideal.Quotient.mkₐ K 𝔓)
    let y : Fin n → K := fun i ↦ ψ (Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i))
    have hy : y ∈ S := fun i ↦ by
      have hmk := congrArg ψ (mk_X_sq A i)
      simpa [y, map_pow, map_sum, map_smul, smul_eq_mul] using hmk
    have hψ_eq : ψ = evalPoint A y hy := by
      refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun i ↦ ?_)
      change ψ (Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i)) =
        evalPoint A y hy (Ideal.Quotient.mk (idempotentIdeal A) (MvPolynomial.X i))
      rw [evalPoint_mk_X]
    let y' : S_fin := ⟨y, hS_fin.mem_toFinset.mpr hy⟩
    have hy'_mem : e y' ∈ 𝔓 := hI_le (Ideal.subset_span ⟨y', rfl⟩)
    have h0 : ψ (e y') = 0 := by
      change iso (Ideal.Quotient.mk 𝔓 (e y')) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy'_mem, map_zero]
    have h1 : ψ (e y') = 1 := by
      rw [hψ_eq]
      exact he_one y'
    exact zero_ne_one (h0.symm.trans h1)
  have hspan_le : I_S.restrictScalars K ≤ Submodule.span K (Set.range e) := by
    have hmul_closed : ∀ z ∈ Submodule.span K (Set.range e), ∀ q : Q,
        q * z ∈ Submodule.span K (Set.range e) := by
      intro z hz
      refine Submodule.span_induction ?_ (fun q ↦ by simp)
        (fun a b _ _ ha hb q ↦ by rw [mul_add]; exact Submodule.add_mem _ (ha q) (hb q))
        (fun c a _ ha q ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c (ha q)) hz
      rintro _ ⟨x, rfl⟩ q
      rw [he_mul x q]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    intro z hz
    change z ∈ Ideal.span (Set.range e) at hz
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun q a _ ha ↦ hmul_closed a ha q) hz
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
  have hdim_le : 2 ^ n ≤ n + 1 := by
    have htopK : (⊤ : Submodule K Q) ≤ Submodule.span K (Set.range e) := by
      intro z _
      have hzI : z ∈ I_S := hI_top ▸ Submodule.mem_top
      exact hspan_le hzI
    have hrange : Set.range e = ↑(Finset.univ.image e) := by
      ext z
      simp
    have hle1 : Module.finrank K Q ≤ Module.finrank K (Submodule.span K (Set.range e)) := by
      rw [← finrank_top K Q]
      exact Submodule.finrank_mono htopK
    have hle2 : Module.finrank K (Submodule.span K (Set.range e)) ≤ S_fin.card := by
      rw [hrange]
      exact (finrank_span_finset_le_card (Finset.univ.image e)).trans
        ((Finset.card_image_le).trans_eq (Finset.card_attach))
    rw [finrank_idempotentQuot A] at hle1
    exact hle1.trans (hle2.trans hS_card)
  exact (nat_add_one_lt_two_pow hn).not_ge hdim_le

private lemma stdBasis_repr_apply {ι K : Type*} [Fintype ι] [Field K]
    (ω : Matrix ι ι K) (v : OfMatrix ω) (i : ι) :
    (stdBasis ω).repr v i = ofMatrixEquiv ω v i := by
  classical
  let f : ι → K := ofMatrixEquiv ω v
  have hv : v = ∑ j : ι, f j • stdBasis ω j := by
    apply (ofMatrixEquiv ω).injective
    ext k
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, ofMatrixEquiv_apply]
    change f k = ∑ j : ι, f j * stdBasis ω j k
    simp_rw [stdBasis_apply]
    simp [mul_ite]
  conv_lhs => rw [hv, (stdBasis ω).repr_sum_self]

/-- Over an algebraically closed field `K`, for any `n ≥ 2` and any invertible matrix
`ω : Matrix (Fin n) (Fin n) K`, `OfMatrix ω` admits a nonzero idempotent whose support in the
standard basis has cardinality at least `2`. -/
theorem exists_isNonzeroIdempotent_card_support_ge_two_ofMatrix {n : ℕ} {K : Type*}
    [Field K] [IsAlgClosed K] (hn : 2 ≤ n) (ω : Matrix (Fin n) (Fin n) K) (hdet : ω.det ≠ 0) :
    ∃ u : OfMatrix ω,
      NonAssocAlgebra.IsNonzeroIdempotent u ∧ 2 ≤ (support (stdBasis ω) u).card := by
  classical
  let A : Matrix (Fin n) (Fin n) K := ω.transpose⁻¹
  have hunitT : IsUnit ω.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hunitT.ne_zero
  obtain ⟨x, hx_sq, hx_card⟩ := exists_card_support_ge_two_sq_eq_mulVec hn A hdetA
  let u : OfMatrix ω := (ofMatrixEquiv ω).symm x
  have hidem : u * u = u :=
    (mem_idempotents_ofMatrix_iff_sq_eq ω hdet u).mpr hx_sq
  have hsupp_eq : support (stdBasis ω) u = Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := by
    ext i
    simp only [mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [stdBasis_repr_apply ω u i]
    change ofMatrixEquiv ω ((ofMatrixEquiv ω).symm x) i ≠ 0 ↔ x i ≠ 0
    rw [(ofMatrixEquiv ω).apply_symm_apply x]
  have hcard' : 2 ≤ (support (stdBasis ω) u).card := by
    simpa [hsupp_eq] using hx_card
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 : (support (stdBasis ω) u).card = 0 := by
      rw [hu0, support_zero, Finset.card_empty]
    omega
  exact ⟨u, ⟨hu_ne, hidem⟩, hcard'⟩

/-- Every finite-dimensional perfect evolution algebra of dimension at least `2` over an
algebraically closed field admits a nonzero idempotent whose support relative to a natural basis
has cardinality at least `2`. -/
theorem exists_isNonzeroIdempotent_card_support_ge_two {ι : Type*} {K : Type*} {E : Type*}
    [Fintype ι] [Field K] [IsAlgClosed K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E] (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) (hperf : NonAssocAlgebra.IsPerfect K E)
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ u : E, NonAssocAlgebra.IsNonzeroIdempotent u ∧ 2 ≤ (support b u).card := by
  classical
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b' : Module.Basis (Fin (Fintype.card ι)) K E := b.reindex eι
  have hb' : IsNaturalBasis b' := fun i j hij ↦ by
    simp only [b', Module.Basis.reindex_apply]
    exact hb _ _ fun h ↦ hij (eι.symm.injective h)
  let ω := structureMatrix b'
  have hunit : IsUnit ω := (isPerfect_iff_isUnit_structureMatrix b' hb').mp hperf
  have hdet : ω.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det ω).mp hunit)
  obtain ⟨v, hv_idem, hv_card⟩ :=
    exists_isNonzeroIdempotent_card_support_ge_two_ofMatrix hcard ω hdet
  let e := equivOfMatrix b' hb'
  let u : E := e.symm v
  have hu_idem : NonAssocAlgebra.IsNonzeroIdempotent u :=
    (NonAssocAlgebra.isNonzeroIdempotent_map_iff e u).mp (by simpa [u] using hv_idem)
  have hrepr_eq : ∀ i : ι, b.repr u i = b'.repr u (eι i) := fun i ↦ by
    have hu_sum : u = ∑ i' : ι, b'.repr u (eι i') • b i' := by
      conv_lhs => rw [← b'.sum_repr u]
      refine Fintype.sum_equiv eι.symm _ _ fun j ↦ ?_
      simp [b', Module.Basis.reindex_apply]
    conv_lhs => rw [hu_sum, b.repr_sum_self]
  have hsupp_card : (support (stdBasis ω) v).card = (support b u).card := by
    refine Finset.card_bij (fun j _ ↦ eι.symm j)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ eι.symm.injective h) (fun i hi ↦ ?_)
    · rw [mem_support_iff] at hj ⊢
      have h1 : (stdBasis ω).repr v j = ofMatrixEquiv ω v j := stdBasis_repr_apply ω v j
      have h2 : b.repr u (eι.symm j) = b'.repr u j := by
        simpa using hrepr_eq (eι.symm j)
      have h3 : b'.repr u j = ofMatrixEquiv ω (e u) j := by
        rw [ofMatrixEquiv_apply, equivOfMatrix_apply b' hb' u j]
      have h4 : e u = v := e.apply_symm_apply v
      rwa [h2, h3, h4, ← h1]
    · refine ⟨eι i, ?_, eι.symm_apply_apply i⟩
      rw [mem_support_iff] at hi ⊢
      have h1 : (stdBasis ω).repr v (eι i) = ofMatrixEquiv ω v (eι i) :=
        stdBasis_repr_apply ω v (eι i)
      have h2 : b.repr u i = b'.repr u (eι i) := hrepr_eq i
      have h3 : b'.repr u (eι i) = ofMatrixEquiv ω (e u) (eι i) := by
        rw [ofMatrixEquiv_apply, equivOfMatrix_apply b' hb' u (eι i)]
      have h4 : e u = v := e.apply_symm_apply v
      rwa [h1, ← h4, ← h3, ← h2]
  exact ⟨u, hu_idem, hsupp_card ▸ hv_card⟩

end QuadraticMatrixSystem

/-! ### 2. Sharpness Counterexamples in Dimension One and Over the Reals -/

section Counterexamples

/-- In dimension `1` over `ℂ`, the identity matrix has nonzero determinant while every vector
`x : Fin 1 → ℂ` has support of cardinality at most `1`. -/
theorem not_exists_card_support_ge_two_fin1_complex :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).det ≠ 0 ∧
      ∀ x : Fin 1 → ℂ, (Finset.univ.filter fun i : Fin 1 ↦ x i ≠ 0).card ≤ 1 :=
  ⟨by simp, fun x ↦ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 1)⟩

/-- Real `3 × 3` invertible matrix whose quadratic system `x i ^ 2 = ∑ j, A i j * x j` admits
no real solution with at least two nonzero coordinates. -/
def realCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -2, -3], ![0, 0, 1], ![0, 1, 1]]

/-- Definitional unfolding of `EvolutionAlgebra.realCounterexampleMatrix`. -/
theorem realCounterexampleMatrix_def :
    realCounterexampleMatrix = Matrix.of ![![1, -2, -3], ![0, 0, 1], ![0, 1, 1]] := rfl

/-- Entrywise evaluation of `EvolutionAlgebra.realCounterexampleMatrix`. -/
@[simp, grind =]
theorem realCounterexampleMatrix_apply (i j : Fin 3) :
    realCounterexampleMatrix i j =
      (![![1, -2, -3], ![0, 0, 1], ![0, 1, 1]] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- The determinant of `realCounterexampleMatrix` is `-1` (hence invertible). -/
theorem det_realCounterexampleMatrix : realCounterexampleMatrix.det = -1 := by
  rw [Matrix.det_fin_three]
  norm_num [realCounterexampleMatrix_apply]

/-- Every real solution `x : Fin 3 → ℝ` to `∀ i, x i ^ 2 = ∑ j, realCounterexampleMatrix i j * x j`
is either `0` or `![1, 0, 0]`. -/
theorem realCounterexampleMatrix_solutions (x : Fin 3 → ℝ)
    (hx : ∀ i : Fin 3, x i ^ 2 = ∑ j : Fin 3, realCounterexampleMatrix i j * x j) :
    x = 0 ∨ x = ![1, 0, 0] := by
  have h0 : x 0 ^ 2 = x 0 - 2 * x 1 - 3 * x 2 := by
    have h := hx 0
    rw [Fin.sum_univ_three] at h
    simp only [realCounterexampleMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    linarith
  have h1 : x 1 ^ 2 = x 2 := by
    have h := hx 1
    rw [Fin.sum_univ_three] at h
    simpa [realCounterexampleMatrix_apply] using h
  have h2 : x 2 ^ 2 = x 1 + x 2 := by
    have h := hx 2
    rw [Fin.sum_univ_three] at h
    simpa [realCounterexampleMatrix_apply] using h
  by_cases hx1 : x 1 = 0
  · have hx2 : x 2 = 0 := by
      simpa [hx1] using h1.symm
    have hx0_sq : x 0 * (x 0 - 1) = 0 := by
      rw [hx1, hx2] at h0
      linarith
    rcases mul_eq_zero.mp hx0_sq with hx0 | hx0
    · refine Or.inl (funext fun i ↦ ?_)
      fin_cases i <;> simp [hx0, hx1, hx2]
    · have hx0' : x 0 = 1 := sub_eq_zero.mp hx0
      refine Or.inr (funext fun i ↦ ?_)
      fin_cases i <;> simp [hx0', hx1, hx2]
  · exfalso
    have hpow4 : x 1 ^ 4 = x 1 + x 1 ^ 2 := by
      calc x 1 ^ 4 = (x 1 ^ 2) ^ 2 := by ring
        _ = x 2 ^ 2 := by rw [h1]
        _ = x 1 + x 2 := h2
        _ = x 1 + x 1 ^ 2 := by rw [h1]
    have hfac : x 1 * (x 1 ^ 3 - x 1 - 1) = 0 := by
      calc x 1 * (x 1 ^ 3 - x 1 - 1) = x 1 ^ 4 - (x 1 + x 1 ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr hpow4
    have hcube : x 1 ^ 3 = x 1 + 1 := by
      linear_combination (mul_eq_zero.mp hfac).resolve_left hx1
    have hx1_gt : 1 < x 1 := by
      by_contra hle1
      push Not at hle1
      rcases le_or_gt (x 1) (-1) with hm1 | hm1
      · nlinarith [sq_nonneg (x 1 + 1)]
      · rcases le_or_gt (x 1) 0 with h0' | h0'
        · nlinarith [sq_nonneg (x 1)]
        · nlinarith [sq_nonneg (x 1)]
    have hx2_gt : 1 < x 2 := by
      rw [← h1]
      nlinarith
    have hsq_nonneg : 0 ≤ (2 * x 0 - 1) ^ 2 := sq_nonneg _
    have hsq_val : (2 * x 0 - 1) ^ 2 = -8 * x 1 - 12 * x 2 + 1 := by
      calc (2 * x 0 - 1) ^ 2 = 4 * x 0 ^ 2 - 4 * x 0 + 1 := by ring
        _ = 4 * (x 0 - 2 * x 1 - 3 * x 2) - 4 * x 0 + 1 := by rw [h0]
        _ = -8 * x 1 - 12 * x 2 + 1 := by ring
    linarith

/-- Every real solution to the `realCounterexampleMatrix` quadratic system has at most one
nonzero coordinate. -/
theorem forall_card_support_le_one_realCounterexampleMatrix (x : Fin 3 → ℝ)
    (hx : ∀ i : Fin 3, x i ^ 2 = ∑ j : Fin 3, realCounterexampleMatrix i j * x j) :
    (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ 0).card ≤ 1 := by
  rcases realCounterexampleMatrix_solutions x hx with rfl | rfl
  · simp
  · have hsub : (Finset.univ.filter fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ℝ) i ≠ 0) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      fin_cases i
      · simp
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)

end Counterexamples

/-! ### 3. The Solvability Conjecture for Complex Evolution Algebras -/

section SolvabilityConjecture

/-- **The Solvability Conjecture for Finite-Dimensional Complex Evolution Algebras**:
for every finite-dimensional complex evolution algebra `E`, the following are equivalent:
1. `E` is solvable (`NonAssocAlgebra.IsSolvable ℂ E`);
2. `E` admits no nonzero idempotents (`NonAssocAlgebra.nonzeroIdempotents E = ∅`);
3. for every natural basis `b : Module.Basis (Fin n) ℂ E`, the quadratic system
   `∑ j, structureMatrix b j i * x j ^ 2 = x i` admits only the trivial solution `x = 0`.

Proposed by Xabier García-Martínez and Andrés Pérez-Rodríguez (2025). -/
def SolvabilityConjecture.{u} : Prop :=
  ∀ (E : Type u) [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E]
    [SMulCommClass ℂ E E] [FiniteDimensional ℂ E],
    IsEvolutionAlgebra ℂ E →
      (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
        (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
          ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
            ∀ x : Fin n → ℂ, (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0)

/-- Definitional unfolding of `EvolutionAlgebra.SolvabilityConjecture`. -/
theorem solvabilityConjecture_def.{u} :
    SolvabilityConjecture.{u} =
      (∀ (E : Type u) [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E]
        [SMulCommClass ℂ E E] [FiniteDimensional ℂ E],
        IsEvolutionAlgebra ℂ E →
          (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
            (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
              ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
                ∀ x : Fin n → ℂ,
                  (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0)) :=
  rfl

/-- Characterization of `EvolutionAlgebra.SolvabilityConjecture`. -/
theorem solvabilityConjecture_iff.{u} :
    SolvabilityConjecture.{u} ↔
      ∀ (E : Type u) [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E]
        [SMulCommClass ℂ E E] [FiniteDimensional ℂ E],
        IsEvolutionAlgebra ℂ E →
          (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
            (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
              ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
                ∀ x : Fin n → ℂ,
                  (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0) :=
  Iff.rfl

/-- An algebra admitting a nonzero idempotent cannot be solvable (unconditional `(i) → (ii)`). -/
theorem not_isSolvable_of_exists_isNonzeroIdempotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A]
    (h : ∃ u : A, NonAssocAlgebra.IsNonzeroIdempotent u) :
    ¬ NonAssocAlgebra.IsSolvable R A :=
  let ⟨_, hu⟩ := h
  NonAssocAlgebra.not_isSolvable_of_isNonzeroIdempotent hu

private theorem nonzeroIdempotents_eq_empty_of_isSolvable {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (hsolv : NonAssocAlgebra.IsSolvable R A) :
    NonAssocAlgebra.nonzeroIdempotents A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  exact NonAssocAlgebra.not_isSolvable_of_isNonzeroIdempotent hu hsolv

/-- Unconditional equivalence between absence of nonzero idempotents and triviality of the
quadratic idempotent system across all natural bases of a finite-dimensional evolution algebra. -/
theorem nonzeroIdempotents_eq_empty_iff_eq_zero_of_mulVec_sq {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (hE : IsEvolutionAlgebra K E) :
    NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
      ∀ {n : ℕ} (b : Module.Basis (Fin n) K E), IsNaturalBasis b →
        ∀ x : Fin n → K, (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0 := by
  constructor
  · intro hempty n b hb x hx
    let e := equivOfMatrix b hb
    let u : E := e.symm ((ofMatrixEquiv (structureMatrix b)).symm x)
    have heu : ∀ j : Fin n, e u j = x j := fun j ↦ by
      change e (e.symm ((ofMatrixEquiv (structureMatrix b)).symm x)) j = x j
      rw [e.apply_symm_apply]
      rfl
    have hidem : e u ∈ NonAssocAlgebra.idempotents (OfMatrix (structureMatrix b)) := by
      rw [mem_idempotents_ofMatrix_iff]
      intro i
      rw [heu i]
      simp_rw [heu]
      exact (hx i).symm
    have husq : u * u = u := e.injective (by
      rw [map_mul]
      exact hidem)
    have hu0 : u = 0 := by
      by_contra hne
      have hmem : u ∈ NonAssocAlgebra.nonzeroIdempotents E := ⟨hne, husq⟩
      rw [hempty] at hmem
      exact hmem
    ext j
    rw [← heu j, hu0, map_zero]
    rfl
  · intro hzero
    rw [Set.eq_empty_iff_forall_notMem]
    intro u ⟨hu_ne, hu_sq⟩
    obtain ⟨s, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
    have hfin : Finite s := Module.Finite.finite_basis b₀
    let _ : Fintype s := Fintype.ofFinite s
    let n := Fintype.card s
    let eι : s ≃ Fin n := Fintype.equivFin s
    let b : Module.Basis (Fin n) K E := b₀.reindex eι
    have hb : IsNaturalBasis b := fun i j hij ↦ by
      simp only [b, Module.Basis.reindex_apply]
      exact hb₀ _ _ fun h ↦ hij (eι.symm.injective h)
    let e := equivOfMatrix b hb
    let x : Fin n → K := fun j ↦ e u j
    have hidem : e u ∈ NonAssocAlgebra.idempotents (OfMatrix (structureMatrix b)) := by
      change e u * e u = e u
      rw [← map_mul, hu_sq]
    rw [mem_idempotents_ofMatrix_iff] at hidem
    have hx : ∀ i : Fin n, ∑ j : Fin n, structureMatrix b j i * x j ^ 2 = x i := fun i ↦
      (hidem i).symm
    have hx0 : x = 0 := hzero b hb x hx
    have heu0 : e u = 0 := funext fun j ↦ congrFun hx0 j
    exact hu_ne (e.injective (by simpa using heu0))

private lemma isSolvable_or_exists_isNonzeroIdempotent_of_finrank_square_le_one
    {K E : Type*} [Field K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E]
    [SMulCommClass K E E] [Module.Finite K E]
    (hdim : Module.finrank K (NonAssocAlgebra.squareSubmodule K E) ≤ 1) :
    NonAssocAlgebra.IsSolvable K E ∨ ∃ u : E, NonAssocAlgebra.IsNonzeroIdempotent u := by
  by_cases hbot : NonAssocAlgebra.squareSubmodule K E = ⊥
  · exact Or.inl ⟨1, by rw [NonAssocAlgebra.derivedSeries_one, hbot]⟩
  · have : Nontrivial (NonAssocAlgebra.squareSubmodule K E) :=
      Submodule.nontrivial_iff_ne_bot.mpr hbot
    have hpos : 0 < Module.finrank K (NonAssocAlgebra.squareSubmodule K E) :=
      Module.finrank_pos
    have h1 : Module.finrank K (NonAssocAlgebra.squareSubmodule K E) = 1 := by omega
    obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp h1
    have hv_ne' : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hvv_mem : v * v ∈ NonAssocAlgebra.squareSubmodule K E :=
      NonAssocAlgebra.mul_mem_squareSubmodule v v
    obtain ⟨c, hc⟩ := hv_span ⟨v * v, hvv_mem⟩
    have hvv : v * v = c • v := (congrArg Subtype.val hc).symm
    by_cases hc0 : c = 0
    · refine Or.inl ⟨2, le_bot_iff.mp ?_⟩
      rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_one,
        NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      obtain ⟨a, ha⟩ := hv_span ⟨x, hx⟩
      obtain ⟨b, hb⟩ := hv_span ⟨y, hy⟩
      have hxa : x = a • v := (congrArg Subtype.val ha).symm
      have hyb : y = b • v := (congrArg Subtype.val hb).symm
      rw [hxa, hyb, smul_mul_assoc, mul_smul_comm, smul_smul, hvv, hc0, zero_smul, smul_zero]
      exact Submodule.zero_mem ⊥
    · refine Or.inr ⟨c⁻¹ • v, smul_ne_zero (inv_ne_zero hc0) hv_ne', ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hvv, smul_smul,
        mul_assoc, inv_mul_cancel₀ hc0, mul_one]

private lemma finrank_span_pair_le_one_of_eq_smul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {w₀ w₁ : V} (c : K) (hw : w₁ = c • w₀) :
    Module.finrank K (Submodule.span K ({w₀, w₁} : Set V)) ≤ 1 := by
  have hle : Submodule.span K ({w₀, w₁} : Set V) ≤ Submodule.span K ({w₀} : Set V) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_singleton z)
    · rw [hw]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w₀))
  have hcard : Module.finrank K (Submodule.span K ({w₀} : Set V)) ≤ 1 := by
    rw [← Finset.coe_singleton w₀]
    exact (finrank_span_finset_le_card ({w₀} : Finset V)).trans_eq (Finset.card_singleton w₀)
  exact (Submodule.finrank_mono hle).trans hcard

/-- Unconditional verification of `EvolutionAlgebra.SolvabilityConjecture` in dimension `1`. -/
theorem solvabilityConjecture_of_finrank_eq_one (E : Type*) [NonUnitalNonAssocRing E]
    [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [FiniteDimensional ℂ E]
    (hE : IsEvolutionAlgebra ℂ E) (hdim : Module.finrank ℂ E = 1) :
    (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
      (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
        ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
          ∀ x : Fin n → ℂ, (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0) := by
  refine ⟨⟨nonzeroIdempotents_eq_empty_of_isSolvable, fun hempty ↦ ?_⟩,
    nonzeroIdempotents_eq_empty_iff_eq_zero_of_mulVec_sq hE⟩
  have hle : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ E) ≤ 1 := by
    have := Submodule.finrank_le (NonAssocAlgebra.squareSubmodule ℂ E)
    omega
  rcases isSolvable_or_exists_isNonzeroIdempotent_of_finrank_square_le_one hle with
    hsolv | ⟨u, hu⟩
  · exact hsolv
  · exfalso
    have hmem : u ∈ NonAssocAlgebra.nonzeroIdempotents E := hu
    rw [hempty] at hmem
    exact hmem

/-- Unconditional verification of `EvolutionAlgebra.SolvabilityConjecture` in dimension `2`. -/
theorem solvabilityConjecture_of_finrank_eq_two (E : Type*) [NonUnitalNonAssocRing E]
    [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [FiniteDimensional ℂ E]
    (hE : IsEvolutionAlgebra ℂ E) (hdim : Module.finrank ℂ E = 2) :
    (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
      (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
        ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
          ∀ x : Fin n → ℂ, (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0) := by
  refine ⟨⟨nonzeroIdempotents_eq_empty_of_isSolvable, fun hempty ↦ ?_⟩,
    nonzeroIdempotents_eq_empty_iff_eq_zero_of_mulVec_sq hE⟩
  obtain ⟨s, b₀, hb₀⟩ := isEvolutionAlgebra_iff_exists_basis.mp hE
  have hfin : Finite s := Module.Finite.finite_basis b₀
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = 2 := by
    rw [← Module.finrank_eq_card_basis b₀, hdim]
  let eι : s ≃ Fin 2 := (Fintype.equivFin s).trans (finCongr hcard)
  let b : Module.Basis (Fin 2) ℂ E := b₀.reindex eι
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ _ _ fun h ↦ hij (eι.symm.injective h)
  let ω := structureMatrix b
  by_cases hdet : ω.det = 0
  · have hle : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ E) ≤ 1 := by
      rw [squareSubmodule_eq_span_mul_self b hb]
      have hdet2 : ω 0 0 * ω 1 1 - ω 0 1 * ω 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hdet
      have hw0 : b 0 * b 0 = ω 0 0 • b 0 + ω 0 1 • b 1 := by
        rw [mul_self_eq_sum_structureMatrix b 0, Fin.sum_univ_two]
      have hw1 : b 1 * b 1 = ω 1 0 • b 0 + ω 1 1 • b 1 := by
        rw [mul_self_eq_sum_structureMatrix b 1, Fin.sum_univ_two]
      have hrange : Set.range (fun i : Fin 2 ↦ b i * b i) = {b 0 * b 0, b 1 * b 1} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hrange]
      by_cases h00 : ω 0 0 = 0
      · by_cases h01 : ω 0 1 = 0
        · rw [Set.pair_comm]
          refine finrank_span_pair_le_one_of_eq_smul 0 ?_
          rw [hw0, h00, h01, zero_smul, zero_smul, add_zero, zero_smul]
        · have h10 : ω 1 0 = 0 := by
            rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet2
            exact (mul_eq_zero.mp hdet2).resolve_left h01
          by_cases h11 : ω 1 1 = 0
          · refine finrank_span_pair_le_one_of_eq_smul 0 ?_
            rw [hw1, h10, h11, zero_smul, zero_smul, add_zero, zero_smul]
          · rw [Set.pair_comm]
            refine finrank_span_pair_le_one_of_eq_smul (ω 0 1 * (ω 1 1)⁻¹) ?_
            simp only [hw0, hw1, h00, h10, zero_smul, zero_add, smul_smul, mul_assoc,
              inv_mul_cancel₀ h11, mul_one]
      · refine finrank_span_pair_le_one_of_eq_smul (ω 1 0 * (ω 0 0)⁻¹) ?_
        rw [hw0, hw1, smul_add, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h00, mul_one]
        congr 2
        have hprod : ω 1 0 * ω 0 1 = ω 0 0 * ω 1 1 := by
          linear_combination -hdet2
        symm
        calc ω 1 0 * (ω 0 0)⁻¹ * ω 0 1
            = (ω 1 0 * ω 0 1) * (ω 0 0)⁻¹ := by ring
          _ = (ω 0 0 * ω 1 1) * (ω 0 0)⁻¹ := by rw [hprod]
          _ = ω 1 1 := by
              rw [mul_comm (ω 0 0) (ω 1 1), mul_assoc, mul_inv_cancel₀ h00, mul_one]
    rcases isSolvable_or_exists_isNonzeroIdempotent_of_finrank_square_le_one hle with
      hsolv | ⟨u, hu⟩
    · exact hsolv
    · exfalso
      have hmem : u ∈ NonAssocAlgebra.nonzeroIdempotents E := hu
      rw [hempty] at hmem
      exact hmem
  · have hperf : NonAssocAlgebra.IsPerfect ℂ E :=
      (isPerfect_iff_isUnit_structureMatrix b hb).mpr
        ((Matrix.isUnit_iff_isUnit_det ω).mpr (isUnit_iff_ne_zero.mpr hdet))
    obtain ⟨u, hu⟩ := exists_isNonzeroIdempotent_of_isAlgClosed b hb hperf
    exfalso
    have hmem : u ∈ NonAssocAlgebra.nonzeroIdempotents E := hu
    rw [hempty] at hmem
    exact hmem

/-- First $2$-dimensional non-solvable complex evolution algebra structure matrix
(`e₀² = e₀`, `e₁² = 0`). -/
def solvableTestMatrix₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional unfolding of `EvolutionAlgebra.solvableTestMatrix₁`. -/
theorem solvableTestMatrix₁_def :
    solvableTestMatrix₁ = Matrix.of ![![1, 0], ![0, 0]] := rfl

/-- Entrywise evaluation of `EvolutionAlgebra.solvableTestMatrix₁`. -/
@[simp, grind =]
theorem solvableTestMatrix₁_apply (i j : Fin 2) :
    solvableTestMatrix₁ i j = (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℂ) i j := rfl

/-- In `OfMatrix solvableTestMatrix₁`, the first standard basis vector is a nonzero idempotent. -/
theorem stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₁ :
    stdBasis solvableTestMatrix₁ 0 ∈
      NonAssocAlgebra.nonzeroIdempotents (OfMatrix solvableTestMatrix₁) := by
  refine ⟨(stdBasis solvableTestMatrix₁).ne_zero 0, funext fun j ↦ ?_⟩
  rw [stdBasis_mul_self, solvableTestMatrix₁_apply, stdBasis_apply]
  fin_cases j <;> simp

/-- `OfMatrix solvableTestMatrix₁` is not solvable over `ℂ`. -/
theorem not_isSolvable_ofMatrix_solvableTestMatrix₁ :
    ¬ NonAssocAlgebra.IsSolvable ℂ (OfMatrix solvableTestMatrix₁) :=
  not_isSolvable_of_exists_isNonzeroIdempotent
    ⟨stdBasis solvableTestMatrix₁ 0, stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₁⟩

/-- Second $2$-dimensional non-solvable complex evolution algebra structure matrix
(`e₀² = e₀`, `e₁² = e₀`). -/
def solvableTestMatrix₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![1, 0]]

/-- Definitional unfolding of `EvolutionAlgebra.solvableTestMatrix₂`. -/
theorem solvableTestMatrix₂_def :
    solvableTestMatrix₂ = Matrix.of ![![1, 0], ![1, 0]] := rfl

/-- Entrywise evaluation of `EvolutionAlgebra.solvableTestMatrix₂`. -/
@[simp, grind =]
theorem solvableTestMatrix₂_apply (i j : Fin 2) :
    solvableTestMatrix₂ i j = (![![1, 0], ![1, 0]] : Fin 2 → Fin 2 → ℂ) i j := rfl

/-- In `OfMatrix solvableTestMatrix₂`, the first standard basis vector is a nonzero idempotent. -/
theorem stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₂ :
    stdBasis solvableTestMatrix₂ 0 ∈
      NonAssocAlgebra.nonzeroIdempotents (OfMatrix solvableTestMatrix₂) := by
  refine ⟨(stdBasis solvableTestMatrix₂).ne_zero 0, funext fun j ↦ ?_⟩
  rw [stdBasis_mul_self, solvableTestMatrix₂_apply, stdBasis_apply]
  fin_cases j <;> simp

/-- `OfMatrix solvableTestMatrix₂` is not solvable over `ℂ`. -/
theorem not_isSolvable_ofMatrix_solvableTestMatrix₂ :
    ¬ NonAssocAlgebra.IsSolvable ℂ (OfMatrix solvableTestMatrix₂) :=
  not_isSolvable_of_exists_isNonzeroIdempotent
    ⟨stdBasis solvableTestMatrix₂ 0, stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₂⟩

end SolvabilityConjecture

end EvolutionAlgebra
