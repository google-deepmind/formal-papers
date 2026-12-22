/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.LinearAlgebra.Determinant.Cauchy

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cauchy–Vandermonde Matrices and Rational–Polynomial Nonsingularity

Over an arbitrary field `K`, the `(L + M) × (L + M)` **Cauchy–Vandermonde matrix**
`Matrix.cauchyVandermonde x y` associated with row nodes `x : Fin (L + M) → K` and pole shifts
`y : Fin L → K` adjoins `L` Cauchy columns `(x i + y j)⁻¹` (`0 ≤ j < L`) to `M` Vandermonde
monomial columns `x i ^ e` (`0 ≤ e < M`). All results are proved under standard Lean axioms.

## Main definitions

* `Matrix.cauchyVandermonde`: the `(L + M) × (L + M)` Cauchy–Vandermonde matrix over a field `K`.

## Main results

* `Matrix.cauchyVandermonde_def`, `Matrix.cauchyVandermonde_apply_castAdd`,
  `Matrix.cauchyVandermonde_apply_natAdd`, `Matrix.cauchyVandermonde_submatrix_row`,
  `Matrix.cauchyVandermonde_zero_right`, `Matrix.cauchyVandermonde_zero_left`.
* `Matrix.mulVec_cauchyVandermonde_eq_zero`, `Matrix.det_cauchyVandermonde_ne_zero_iff`,
  `Matrix.det_cauchyVandermonde_ne_zero`, `Matrix.isUnit_cauchyVandermonde_iff`,
  `Matrix.isUnit_cauchyVandermonde`, `Matrix.det_cauchyVandermonde_eq_zero_of_not_injective`,
  `Matrix.det_cauchyVandermonde_eq_zero_of_not_injective_right`.
* `Matrix.det_cauchyVandermonde_rat_witness`,
  `Matrix.isUnit_cauchyVandermonde_zmod_witness`,
  `Matrix.det_cauchyVandermonde_not_inj_counterexample`,
  `Matrix.det_cauchyVandermonde_pole_counterexample`.

## Implementation notes

Entrywise reciprocals `(x i + y j)⁻¹` use Lean's totalized field division (`0⁻¹ = 0`), so
nonsingularity criteria explicitly guard all denominators with `∀ i j, x i + y j ≠ 0`.

## References

* T. Finck, G. Heinig, and K. Rost, *An inversion formula and fast algorithms for
  Cauchy–Vandermonde matrices*, Linear Algebra Appl. 183 (1993), 179–191,
  doi:10.1016/0024-3795(93)90431-m.
* J.-J. Martínez and J. M. Peña, *Factorizations of Cauchy–Vandermonde matrices*, Linear Algebra
  Appl. 284 (1998), 229–237, doi:10.1016/s0024-3795(98)10073-3.
* R. M. Roth and A. Lempel, *On MDS codes via Cauchy matrices*, IEEE Trans. Inform. Theory 35
  (1989), no. 6, 1314–1319, doi:10.1109/18.45291.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  doi:10.1137/1.9780898718027.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944.
* Jiale Cheng, Nan Liu, Wei Kang, *On the Asymptotic Capacity of Information Theoretical
  Privacy-preserving Epidemiological Data Collection*, arXiv:2212.05914 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace Matrix

/-! ### 1. Definition and basic structural properties -/

section Defs

variable {K : Type*} [Field K]

/-- The `(L + M) × (L + M)` Cauchy–Vandermonde matrix over a field `K` with row nodes
`x : Fin (L + M) → K` and Cauchy pole shifts `y : Fin L → K`: its first `L` columns have
`(i, j)`-entry `(x i + y j)⁻¹`, and its last `M` columns have `(i, e)`-entry `x i ^ (e : ℕ)`. -/
@[expose] def cauchyVandermonde {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K) :
    Matrix (Fin (L + M)) (Fin (L + M)) K :=
  Matrix.of fun i ↦ Fin.addCases (fun j ↦ (x i + y j)⁻¹) (fun e : Fin M ↦ x i ^ (e : ℕ))

/-- Definitional unfolding of `Matrix.cauchyVandermonde`. -/
theorem cauchyVandermonde_def {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K) :
    cauchyVandermonde x y =
      Matrix.of fun i ↦ Fin.addCases (fun j ↦ (x i + y j)⁻¹) (fun e : Fin M ↦ x i ^ (e : ℕ)) :=
  rfl

@[simp, grind =]
theorem cauchyVandermonde_apply_castAdd {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K)
    (i : Fin (L + M)) (j : Fin L) :
    cauchyVandermonde x y i (Fin.castAdd M j) = (x i + y j)⁻¹ := by
  simp [cauchyVandermonde]

@[simp, grind =]
theorem cauchyVandermonde_apply_natAdd {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K)
    (i : Fin (L + M)) (e : Fin M) :
    cauchyVandermonde x y i (Fin.natAdd L e) = x i ^ (e : ℕ) := by
  simp [cauchyVandermonde]

/-- Permuting or reindexing rows of `cauchyVandermonde x y` along `σ` gives
`cauchyVandermonde (x ∘ σ) y`. -/
theorem cauchyVandermonde_submatrix_row {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K)
    (σ : Fin (L + M) → Fin (L + M)) :
    (cauchyVandermonde x y).submatrix σ id = cauchyVandermonde (x ∘ σ) y := by
  ext i k
  refine Fin.addCases (fun j ↦ ?_) (fun e ↦ ?_) k <;> simp

/-- When `M = 0`, `cauchyVandermonde` specializes (up to `Fin.cast`) to `cauchyMatrix`. -/
theorem cauchyVandermonde_zero_right {L : ℕ} (x y : Fin L → K) :
    (cauchyVandermonde x y).submatrix (Fin.cast (add_zero L).symm)
        (Fin.cast (add_zero L).symm) =
      cauchyMatrix x y := by
  ext i j
  have hcast : Fin.cast (add_zero L).symm j = Fin.castAdd 0 j := Fin.ext rfl
  rw [Matrix.submatrix_apply, hcast, cauchyVandermonde_apply_castAdd, cauchyMatrix_apply]
  rfl

/-- When `L = 0`, `cauchyVandermonde` specializes (up to `Fin.cast`) to `vandermonde`. -/
theorem cauchyVandermonde_zero_left {M : ℕ} (x : Fin M → K) (y : Fin 0 → K) :
    (cauchyVandermonde (x ∘ Fin.cast (zero_add M)) y).submatrix (Fin.cast (zero_add M).symm)
        (Fin.cast (zero_add M).symm) =
      vandermonde x := by
  ext i e
  have hcast : Fin.cast (zero_add M).symm e = Fin.natAdd 0 e := Fin.ext (zero_add e.val).symm
  rw [Matrix.submatrix_apply, hcast, cauchyVandermonde_apply_natAdd, vandermonde_apply]
  simp

end Defs

/-! ### 2. Kernel triviality, determinant nonvanishing, and invertibility -/

section Nonsingularity

variable {K : Type*} [Field K]

private theorem mulVec_cauchyVandermonde_apply {L M : ℕ} (x : Fin (L + M) → K) (y : Fin L → K)
    (v : Fin (L + M) → K) (i : Fin (L + M)) :
    (cauchyVandermonde x y).mulVec v i =
      (∑ j : Fin L, (x i + y j)⁻¹ * v (Fin.castAdd M j)) +
        ∑ e : Fin M, x i ^ (e : ℕ) * v (Fin.natAdd L e) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cauchyVandermonde_apply_castAdd]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [cauchyVandermonde_apply_natAdd]

private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simp only [← Polynomial.coe_evalRingHom, map_sum]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff K n) f s

private theorem degree_finset_sum_lt {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (n : ℕ) (hf : ∀ i ∈ s, (f i).degree < (n : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_sum_le s f).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_natCast n)).mpr hf)

private theorem degree_cauchyVandermonde_poly_lt {L M : ℕ} (y : Fin L → K)
    (u : Fin L → K) (c : Fin M → K) :
    ((∑ j : Fin L, Polynomial.C (u j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y k))) +
      (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) *
        ∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).degree <
      ((L + M : ℕ) : WithBot ℕ) := by
  have hqErase_deg : ∀ j : Fin L,
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y k))).degree =
        ((L - 1 : ℕ) : WithBot ℕ) := fun j ↦ by
    rw [Polynomial.degree_prod_of_monic (Finset.univ.erase j)
      (fun k : Fin L ↦ Polynomial.X + Polynomial.C (y k))
      (fun k _ ↦ Polynomial.monic_X_add_C (y k))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hs1_lt : (∑ j : Fin L, Polynomial.C (u j) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y k))).degree <
      ((L + M : ℕ) : WithBot ℕ) := by
    refine degree_finset_sum_lt Finset.univ _ (L + M) fun j _ ↦ ?_
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine (add_le_add (Polynomial.degree_C_le (a := u j)) (hqErase_deg j).le).trans_lt ?_
    rw [zero_add]
    exact_mod_cast (show L - 1 < L + M by have := j.isLt; omega)
  have hp_lt : (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)).degree <
      (M : WithBot ℕ) := by
    refine degree_finset_sum_lt Finset.univ
      (fun e : Fin M ↦ Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) M fun e _ ↦ ?_
    calc
      (Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)).degree
        ≤ (Polynomial.C (c e)).degree + (Polynomial.X ^ (e : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((e : ℕ) : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (e : ℕ))
      _ = ((e : ℕ) : WithBot ℕ) := zero_add _
      _ < (M : WithBot ℕ) := by exact_mod_cast e.isLt
  have hs2_lt : ((∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) *
      ∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).degree <
      ((L + M : ℕ) : WithBot ℕ) := by
    by_cases hP : (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) = 0
    · simp [hP, WithBot.bot_lt_natCast]
    · have hp_nat : (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)).natDegree < M :=
        (Polynomial.natDegree_lt_iff_degree_lt hP).mpr hp_lt
      have hq_nat : (∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).natDegree = L := by
        rw [Polynomial.natDegree_prod_of_monic Finset.univ
          (fun k : Fin L ↦ Polynomial.X + Polynomial.C (y k))
          (fun k _ ↦ Polynomial.monic_X_add_C (y k))]
        simp
      refine Polynomial.degree_le_natDegree.trans_lt ?_
      have hmul_nat : ((∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) *
          ∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).natDegree < L + M := by
        calc
          ((∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) *
              ∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).natDegree
            ≤ (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)).natDegree +
                (∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))).natDegree :=
              Polynomial.natDegree_mul_le
          _ < M + L := by omega
          _ = L + M := add_comm M L
      exact_mod_cast hmul_nat
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hs1_lt hs2_lt)

/-- Over any field `K`, if all Cauchy denominators `x i + y j` are nonzero and both `x` and `y`
are injective, then the Cauchy–Vandermonde matrix `cauchyVandermonde x y` has trivial kernel:
`(cauchyVandermonde x y).mulVec v = 0 → v = 0`. -/
theorem mulVec_cauchyVandermonde_eq_zero {L M : ℕ} {x : Fin (L + M) → K} {y : Fin L → K}
    (hxy : ∀ i j, x i + y j ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y)
    {v : Fin (L + M) → K} (hv : (cauchyVandermonde x y).mulVec v = 0) :
    v = 0 := by
  classical
  -- Step 1: Clear denominators via the monic nodal polynomial `q` and form `F` of degree `< L + M`.
  let u : Fin L → K := fun j ↦ v (Fin.castAdd M j)
  let c : Fin M → K := fun e ↦ v (Fin.natAdd L e)
  let q : K[X] := ∏ k : Fin L, (Polynomial.X + Polynomial.C (y k))
  let qErase : Fin L → K[X] := fun j ↦
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y k))
  let F : K[X] :=
    (∑ j : Fin L, Polynomial.C (u j) * qErase j) +
      (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) * q
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C (y k)
  have hq_mul : ∀ j : Fin L, (Polynomial.X + Polynomial.C (y j)) * qErase j = q := fun j ↦
    Finset.mul_prod_erase Finset.univ (fun k : Fin L ↦ Polynomial.X + Polynomial.C (y k))
      (Finset.mem_univ j)
  -- Step 2: Show `F` vanishes at all `L + M` distinct nodes `x i`, forcing `F = 0`.
  have hF_eval_x : ∀ i : Fin (L + M), F.eval (x i) = 0 := by
    intro i
    have hq_eval : ∀ j : Fin L, (qErase j).eval (x i) = q.eval (x i) * (x i + y j)⁻¹ := by
      intro j
      have hmul := congrArg (Polynomial.eval (x i)) (hq_mul j)
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hmul
      exact (eq_mul_inv_iff_mul_eq₀ (hxy i j)).mpr (mul_comm (x i + y j) _ ▸ hmul)
    dsimp only [F]
    rw [Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul, eval_finset_sum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      hq_eval]
    have hmul_v := congrFun hv i
    rw [Pi.zero_apply, mulVec_cauchyVandermonde_apply] at hmul_v
    have h1 : (∑ j : Fin L, u j * (q.eval (x i) * (x i + y j)⁻¹)) =
        q.eval (x i) * ∑ j : Fin L, (x i + y j)⁻¹ * u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ e : Fin M, c e * x i ^ (e : ℕ)) * q.eval (x i) =
        q.eval (x i) * ∑ e : Fin M, x i ^ (e : ℕ) * c e := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, h2, ← mul_add, hmul_v, mul_zero]
  have hF_zero : F = 0 := by
    by_contra hF_ne
    have hdeg_lt : F.natDegree < L + M :=
      (Polynomial.natDegree_lt_iff_degree_lt hF_ne).mpr (degree_cauchyVandermonde_poly_lt y u c)
    let roots : Finset K := Finset.univ.image x
    have hsub : roots.val ⊆ F.roots := by
      rw [Multiset.subset_iff]
      intro r hr
      rcases Finset.mem_image.mp (Finset.mem_val.mp hr) with ⟨i, _, rfl⟩
      exact (Polynomial.mem_roots hF_ne).mpr (hF_eval_x i)
    have hcard_le : roots.card ≤ F.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  -- Step 3: Evaluate `F` at `-y j₀` to annihilate `q` and `qErase j` (`j ≠ j₀`), giving `u = 0`.
  have hu_zero : ∀ j₀ : Fin L, u j₀ = 0 := by
    intro j₀
    have h_at_neg := congrArg (Polynomial.eval (-y j₀)) hF_zero
    have hq_neg : q.eval (-y j₀) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp)
    have hqErase_neg : ∀ j : Fin L, j ≠ j₀ → (qErase j).eval (-y j₀) = 0 := by
      intro j hj
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₀⟩) (by simp)
    dsimp only [F] at h_at_neg
    rw [Polynomial.eval_add, eval_finset_sum, Polynomial.eval_mul, hq_neg, mul_zero, add_zero,
      Polynomial.eval_zero] at h_at_neg
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C] at h_at_neg
    rw [Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [hqErase_neg j hj, mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))] at h_at_neg
    have hprod_ne : (qErase j₀).eval (-y j₀) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro k hk
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro heq
      have hky : y k = y j₀ := (neg_add_eq_zero.mp heq).symm
      exact (Finset.mem_erase.mp hk).1 (hy hky)
    exact (mul_eq_zero.mp h_at_neg).resolve_right hprod_ne
  -- Step 4: Cancel the monic factor `q` from `F = 0` to extract `c = 0`.
  have hc_zero : ∀ e₀ : Fin M, c e₀ = 0 := by
    have hP_mul : (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) * q = 0 := by
      simpa [F, hu_zero] using hF_zero
    have hP_zero : (∑ e : Fin M, Polynomial.C (c e) * Polynomial.X ^ (e : ℕ)) = 0 :=
      (mul_eq_zero.mp hP_mul).resolve_right hq_monic.ne_zero
    intro e₀
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (e₀ : ℕ)) hP_zero
    rw [coeff_finset_sum, Polynomial.coeff_zero,
      Finset.sum_eq_single e₀
        (fun e _ he ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · exact False.elim (he (Fin.ext h.symm))
          · rfl)
        (fun h ↦ False.elim (h (Finset.mem_univ e₀)))] at hcoeff
    simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
  ext i
  exact Fin.addCases hu_zero hc_zero i

/-- If the row-node vector `x` is not injective, then `cauchyVandermonde x y` has two equal rows
and hence determinant zero (even without a nonvanishing-denominator hypothesis). -/
theorem det_cauchyVandermonde_eq_zero_of_not_injective {L M : ℕ} {x : Fin (L + M) → K}
    {y : Fin L → K} (hx : ¬ Function.Injective x) :
    (cauchyVandermonde x y).det = 0 := by
  simp only [Function.Injective, not_forall] at hx
  rcases hx with ⟨i, j, hij, hne⟩
  refine Matrix.det_zero_of_row_eq hne ?_
  ext k
  refine Fin.addCases (fun r ↦ ?_) (fun e ↦ ?_) k <;> simp [hij]

/-- If the pole-shift vector `y` is not injective, then `cauchyVandermonde x y` has two equal
Cauchy columns and hence determinant zero (even without a nonvanishing-denominator hypothesis). -/
theorem det_cauchyVandermonde_eq_zero_of_not_injective_right {L M : ℕ} {x : Fin (L + M) → K}
    {y : Fin L → K} (hy : ¬ Function.Injective y) :
    (cauchyVandermonde x y).det = 0 := by
  simp only [Function.Injective, not_forall] at hy
  rcases hy with ⟨j₁, j₂, hij, hne⟩
  have hcol_ne : Fin.castAdd M j₁ ≠ Fin.castAdd M j₂ := fun h ↦
    hne (Fin.ext (by simpa using congrArg Fin.val h))
  refine Matrix.det_zero_of_column_eq hcol_ne ?_
  intro i
  simp [hij]

/-- **Cauchy–Vandermonde nonvanishing criterion**: over any field `K`, whenever all Cauchy
denominators `x i + y j` are nonzero, `(cauchyVandermonde x y).det ≠ 0` if and only if both
`x` and `y` are injective. -/
theorem det_cauchyVandermonde_ne_zero_iff {L M : ℕ} {x : Fin (L + M) → K} {y : Fin L → K}
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyVandermonde x y).det ≠ 0 ↔ Function.Injective x ∧ Function.Injective y := by
  constructor
  · intro hdet
    refine ⟨?_, ?_⟩
    · by_contra hx
      exact hdet (det_cauchyVandermonde_eq_zero_of_not_injective hx)
    · by_contra hy
      exact hdet (det_cauchyVandermonde_eq_zero_of_not_injective_right hy)
  · rintro ⟨hx, hy⟩
    by_contra hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (mulVec_cauchyVandermonde_eq_zero hxy hx hy hv_mul)

/-- A Cauchy–Vandermonde matrix over a field `K` with nonzero denominators and injective node
vectors has nonzero determinant. -/
theorem det_cauchyVandermonde_ne_zero {L M : ℕ} {x : Fin (L + M) → K} {y : Fin L → K}
    (hxy : ∀ i j, x i + y j ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y) :
    (cauchyVandermonde x y).det ≠ 0 :=
  (det_cauchyVandermonde_ne_zero_iff hxy).mpr ⟨hx, hy⟩

/-- **Cauchy–Vandermonde invertibility criterion**: over any field `K`, whenever
`∀ i j, x i + y j ≠ 0`, `cauchyVandermonde x y` is a unit in `Matrix (Fin (L + M)) (Fin (L + M)) K`
if and only if both `x` and `y` are injective. -/
theorem isUnit_cauchyVandermonde_iff {L M : ℕ} {x : Fin (L + M) → K} {y : Fin L → K}
    (hxy : ∀ i j, x i + y j ≠ 0) :
    IsUnit (cauchyVandermonde x y) ↔ Function.Injective x ∧ Function.Injective y := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_cauchyVandermonde_ne_zero_iff hxy]

/-- A Cauchy–Vandermonde matrix over a field `K` with nonzero denominators and injective node
vectors is invertible (`IsUnit`). -/
theorem isUnit_cauchyVandermonde {L M : ℕ} {x : Fin (L + M) → K} {y : Fin L → K}
    (hxy : ∀ i j, x i + y j ≠ 0) (hx : Function.Injective x) (hy : Function.Injective y) :
    IsUnit (cauchyVandermonde x y) :=
  (isUnit_cauchyVandermonde_iff hxy).mpr ⟨hx, hy⟩

end Nonsingularity

/-! ### 3. Concrete positive evaluations and sharpness counterexamples -/

section Witnesses

/-- Positive rational witness (`L = 2, M = 1`): for `x i = (i : ℚ) + 1` and `y j = (j : ℚ)`,
`cauchyVandermonde x y` has nonzero determinant and is a unit. -/
theorem det_cauchyVandermonde_rat_witness :
    let x : Fin (2 + 1) → ℚ := fun i ↦ (i : ℚ) + 1
    let y : Fin 2 → ℚ := fun j ↦ (j : ℚ)
    (cauchyVandermonde x y).det ≠ 0 ∧ IsUnit (cauchyVandermonde x y) := by
  dsimp only
  have hxy : ∀ (i : Fin (2 + 1)) (j : Fin 2), ((i : ℚ) + 1) + (j : ℚ) ≠ 0 := by
    intro i j
    positivity
  have hx : Function.Injective (fun i : Fin (2 + 1) ↦ (i : ℚ) + 1) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij))
  have hy : Function.Injective (fun j : Fin 2 ↦ (j : ℚ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  exact ⟨det_cauchyVandermonde_ne_zero hxy hx hy, isUnit_cauchyVandermonde hxy hx hy⟩

/-- Positive prime-field witness (`L = 2, M = 1`): over `ZMod p` for any prime `p ≥ 5` with
`x i = (i : ZMod p)` and `y j = (j : ZMod p) + 1`, every sum `x i + y j ∈ {1, 2, 3, 4}` is
nonzero in `ZMod p`, and `cauchyVandermonde x y` is a unit. -/
theorem isUnit_cauchyVandermonde_zmod_witness (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    let x : Fin (2 + 1) → ZMod p := fun i ↦ (i : ZMod p)
    let y : Fin 2 → ZMod p := fun j ↦ (j : ZMod p) + 1
    IsUnit (cauchyVandermonde x y) := by
  dsimp only
  have hcast_ne : ∀ {a b : ℕ}, a < p → b < p → (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a b ha hb hab
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  have hxy : ∀ (i : Fin (2 + 1)) (j : Fin 2),
      (i : ZMod p) + ((j : ZMod p) + 1) ≠ 0 := by
    intro i j h0
    have hcast : ((i.val + j.val + 1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      push_cast
      rw [add_assoc (i : ZMod p), h0]
    have heq := hcast_ne (by omega) (by omega) hcast
    omega
  have hx : Function.Injective (fun i : Fin (2 + 1) ↦ (i : ZMod p)) := by
    intro i j hij
    exact Fin.ext (hcast_ne (by omega) (by omega) hij)
  have hy : Function.Injective (fun j : Fin 2 ↦ (j : ZMod p) + 1) := by
    intro i j hij
    have hcast : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := by
      push_cast
      exact hij
    have heq := hcast_ne (by omega) (by omega) hcast
    exact Fin.ext (by omega)
  exact isUnit_cauchyVandermonde hxy hx hy

/-- Sharpness witness for injectivity of `y`: over `ℚ` with injective `x i = (i : ℚ) + 1` and
non-injective `y _ = 1`, all denominators are positive yet `det (cauchyVandermonde x y) = 0`
and `¬ IsUnit (cauchyVandermonde x y)`. -/
theorem det_cauchyVandermonde_not_inj_counterexample :
    let x : Fin (2 + 1) → ℚ := fun i ↦ (i : ℚ) + 1
    let y : Fin 2 → ℚ := fun _ ↦ 1
    (∀ i j, x i + y j ≠ 0) ∧ Function.Injective x ∧ ¬ Function.Injective y ∧
      (cauchyVandermonde x y).det = 0 ∧ ¬ IsUnit (cauchyVandermonde x y) := by
  dsimp only
  have hxy : ∀ (i : Fin (2 + 1)) (_ : Fin 2), ((i : ℚ) + 1) + (1 : ℚ) ≠ 0 := by
    intro i _
    positivity
  have hx : Function.Injective (fun i : Fin (2 + 1) ↦ (i : ℚ) + 1) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij))
  have hy : ¬ Function.Injective (fun _ : Fin 2 ↦ (1 : ℚ)) := by
    intro h
    have : (0 : Fin 2) = 1 := h rfl
    cases this
  have hdet :
      (cauchyVandermonde (fun i : Fin (2 + 1) ↦ (i : ℚ) + 1) (fun _ : Fin 2 ↦ (1 : ℚ))).det =
        0 :=
    det_cauchyVandermonde_eq_zero_of_not_injective_right hy
  refine ⟨hxy, hx, hy, hdet, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet]
  exact not_isUnit_zero

/-- Sharpness witness for the nonvanishing-denominator guard: over `ℚ` with `L = 1, M = 1`,
injective `x i = (i : ℚ)`, and injective `y _ = 0`, the pole `x 0 + y 0 = 0` gives totalized
matrix `Matrix.of (fun i j : Fin 2 ↦ if i = j then (i : ℚ) else 1)` of determinant `-1 ≠ 0`
(showing `∀ i j, x i + y j ≠ 0` is essential for cancellation by `∏ (X + y_k)`). -/
theorem det_cauchyVandermonde_pole_counterexample :
    let x : Fin (1 + 1) → ℚ := fun i ↦ (i : ℚ)
    let y : Fin 1 → ℚ := fun _ ↦ 0
    Function.Injective x ∧ Function.Injective y ∧ x 0 + y 0 = 0 ∧
      (cauchyVandermonde x y).det = -1 := by
  dsimp only
  have hx : Function.Injective (fun i : Fin (1 + 1) ↦ (i : ℚ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hy : Function.Injective (fun _ : Fin 1 ↦ (0 : ℚ)) := fun i j _ ↦ Fin.ext (by omega)
  have hmat : cauchyVandermonde (fun i : Fin (1 + 1) ↦ (i : ℚ)) (fun _ : Fin 1 ↦ (0 : ℚ)) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (i : ℚ) else 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cauchyVandermonde, Fin.addCases]
  refine ⟨hx, hy, by norm_num, ?_⟩
  rw [hmat, Matrix.det_fin_two]
  norm_num

end Witnesses

end Matrix
