/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.KhatriRao
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Column Vandermonde and Khatri–Rao Vandermonde Rank Theory

This module defines the `M × P` column Vandermonde matrix `PaperLib.Matrix.colVandermonde M z` as
the transpose `(Matrix.rectVandermonde z 1 M)ᵀ` of Mathlib's rectangular Vandermonde matrix
`Matrix.rectVandermonde`, and establishes full column rank over arbitrary fields for both
`PaperLib.Matrix.colVandermonde M z` and its column-wise Khatri–Rao product
`PaperLib.Matrix.colVandermonde m a ⊙ₖᵣ PaperLib.Matrix.colVandermonde n b` (using
`Matrix.khatriRao` from `PaperLib.LinearAlgebra.Matrix.CrossApproximation` and notation from
`PaperLib.LinearAlgebra.Matrix.KhatriRao`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Matrix.colVandermonde`: `M × P` column Vandermonde matrix
  `(Matrix.rectVandermonde z 1 M)ᵀ` with `(i, p)` entry `z p ^ (i : ℕ)`.

## Main results

- `PaperLib.Matrix.mulVec_colVandermonde_injective`: injectivity of `(colVandermonde M z).mulVec`
  when `P ≤ M` and `z` is injective over a field.
- `PaperLib.Matrix.rank_colVandermonde_of_injective`: full column rank
  `(colVandermonde M z).rank = P` when `P ≤ M` and `z` is injective over a field.
- `PaperLib.Matrix.mulVec_khatriRao_colVandermonde_injective`: injectivity of
  `(colVandermonde m a ⊙ₖᵣ colVandermonde n b).mulVec` when `P ≤ m`, `P ≤ n`, and
  `p ↦ (a p, b p)` is injective over a field.
- `PaperLib.Matrix.rank_khatriRao_colVandermonde_of_injective`: full column rank
  `(colVandermonde m a ⊙ₖᵣ colVandermonde n b).rank = P` when `P ≤ m`, `P ≤ n`, and
  `p ↦ (a p, b p)` is injective over a field.

## References

- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  ISBN 978-0-521-46713-1, `doi:10.1017/cbo9780511840371`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, `doi:10.1017/cbo9781139020411`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002,
  ISBN 978-0-387-95385-4, `doi:10.1007/978-1-4613-0041-0`.
* Weidong Li, Haifan Yin, Ziao Qin, Yandi Cao, Merouane Debbah, *A Multi-Dimensional Matrix
  Pencil-Based Channel Prediction Method for Massive MIMO with Mobility*, arXiv:2208.01935
  (2022) (source licensed under CC BY 4.0).

## Tags

Vandermonde matrix, Khatri-Rao product, matrix rank, linear independence
-/

public section

open Matrix
open scoped Kronecker Matrix

namespace PaperLib.Matrix

section CommRingDef

variable {R : Type*} [CommRing R]

/-- Column Vandermonde matrix `colVandermonde M z` of size `M × P` over a commutative ring `R`,
defined as `(Matrix.rectVandermonde z 1 M)ᵀ` so its `(i, p)` entry is `z p ^ (i : ℕ)`. -/
@[expose] def colVandermonde {P : ℕ} (M : ℕ) (z : Fin P → R) : Matrix (Fin M) (Fin P) R :=
  (Matrix.rectVandermonde z 1 M)ᵀ

/-- Definitional expansion of `PaperLib.Matrix.colVandermonde`. -/
theorem colVandermonde_def {P : ℕ} (M : ℕ) (z : Fin P → R) :
    colVandermonde M z = (Matrix.rectVandermonde z 1 M)ᵀ :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.colVandermonde`. -/
@[simp, grind =]
theorem colVandermonde_apply {P : ℕ} (M : ℕ) (z : Fin P → R) (i : Fin M) (p : Fin P) :
    colVandermonde M z i p = z p ^ (i : ℕ) := by
  simp [colVandermonde, Matrix.rectVandermonde_apply]

end CommRingDef

section FieldRank

variable {K : Type*} [Field K]

private theorem rank_eq_card_of_mulVec_injective {α β : Type*} [Fintype β]
    {A : Matrix α β K} (hinj : Function.Injective A.mulVec) :
    A.rank = Fintype.card β := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

/-- A column Vandermonde matrix `colVandermonde M z` over a field `K` with at least `P` rows
(`P ≤ M`) and pairwise distinct generators `z` has injective `mulVec`. -/
theorem mulVec_colVandermonde_injective {P M : ℕ} {z : Fin P → K}
    (hM : P ≤ M) (hz : Function.Injective z) :
    Function.Injective (colVandermonde M z).mulVec := by
  intro x y hxy
  have hsub : (Matrix.vandermonde z)ᵀ *ᵥ x = (Matrix.vandermonde z)ᵀ *ᵥ y := by
    ext i
    have hi := congr_fun hxy ⟨i.val, lt_of_lt_of_le i.isLt hM⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, colVandermonde_apply] using hi
  have hdet : ((Matrix.vandermonde z)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hz
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit) hsub

/-- A column Vandermonde matrix `colVandermonde M z` over a field `K` with `P ≤ M` and
pairwise distinct generators `z` has full column rank `P`. -/
theorem rank_colVandermonde_of_injective {P M : ℕ} {z : Fin P → K}
    (hM : P ≤ M) (hz : Function.Injective z) :
    (colVandermonde M z).rank = P := by
  simpa using rank_eq_card_of_mulVec_injective (mulVec_colVandermonde_injective hM hz)

private theorem polynomial_natDegree_prod_X_sub_C_le {ι : Type*} (S : Finset ι) (c : ι → K) :
    (∏ q ∈ S, (Polynomial.X - Polynomial.C (c q))).natDegree ≤ S.card := by
  refine le_trans (Polynomial.natDegree_prod_le S _) (le_of_eq ?_)
  calc
    ∑ q ∈ S, (Polynomial.X - Polynomial.C (c q)).natDegree
      = ∑ _q ∈ S, 1 := Finset.sum_congr rfl fun q _ ↦ Polynomial.natDegree_X_sub_C (c q)
    _ = S.card := by simp

private theorem eval_poly_eq_sum_fin {m : ℕ} (f : Polynomial K) (hf : f.natDegree < m) (z : K) :
    f.eval z = ∑ i : Fin m, f.coeff (i : ℕ) * z ^ (i : ℕ) := by
  rw [Polynomial.eval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range]

private theorem card_filter_lt_of_not_mem {P : ℕ} (S : Finset (Fin P)) {p₀ : Fin P}
    (hnot : p₀ ∉ S) : S.card < P := by
  have hss : S ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_univ _, fun h ↦ hnot (h ▸ Finset.mem_univ p₀)⟩
  simpa using Finset.card_lt_card hss

private theorem eval_prod_X_sub_C_eq_zero_of_mem {ι : Type*} {S : Finset ι} {c : ι → K} {q : ι}
    (hq : q ∈ S) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C (c r))).eval (c q) = 0 := by
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero hq (sub_self _)

private theorem eval_prod_X_sub_C_ne_zero {ι : Type*} {S : Finset ι} {c : ι → K} {y : K}
    (hy : ∀ q ∈ S, c q ≠ y) :
    (∏ q ∈ S, (Polynomial.X - Polynomial.C (c q))).eval y ≠ 0 := by
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_ne_zero_iff]
  intro q hq
  exact sub_ne_zero.mpr (Ne.symm (hy q hq))

private theorem sum_eval_mul_eval_mul_eq_zero_of_khatriRao_mulVec_eq_zero
    {P m n : ℕ} {a b x : Fin P → K}
    (hzero : ∀ (i : Fin m) (j : Fin n), ∑ p : Fin P, a p ^ (i : ℕ) * b p ^ (j : ℕ) * x p = 0)
    (f g : Polynomial K) (hf : f.natDegree < m) (hg : g.natDegree < n) :
    ∑ p : Fin P, f.eval (a p) * g.eval (b p) * x p = 0 := by
  calc
    ∑ p : Fin P, f.eval (a p) * g.eval (b p) * x p
      = ∑ p : Fin P, (∑ i : Fin m, f.coeff (i : ℕ) * a p ^ (i : ℕ)) *
          (∑ j : Fin n, g.coeff (j : ℕ) * b p ^ (j : ℕ)) * x p := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [eval_poly_eq_sum_fin f hf (a p), eval_poly_eq_sum_fin g hg (b p)]
    _ = ∑ p : Fin P, ∑ i : Fin m, ∑ j : Fin n,
          f.coeff (i : ℕ) * g.coeff (j : ℕ) * (a p ^ (i : ℕ) * b p ^ (j : ℕ) * x p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i : Fin m, ∑ j : Fin n, f.coeff (i : ℕ) * g.coeff (j : ℕ) *
          (∑ p : Fin P, a p ^ (i : ℕ) * b p ^ (j : ℕ) * x p) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
    _ = 0 := by simp [hzero]

/-- The column-wise Khatri–Rao product `colVandermonde m a ⊙ₖᵣ colVandermonde n b` over a field
`K` with `P ≤ m`, `P ≤ n`, and pairwise distinct generator pairs `(a p, b p)` has injective
`mulVec`. -/
theorem mulVec_khatriRao_colVandermonde_injective {P m n : ℕ} {a b : Fin P → K}
    (hm : P ≤ m) (hn : P ≤ n) (hab : Function.Injective fun p ↦ (a p, b p)) :
    Function.Injective (colVandermonde m a ⊙ₖᵣ colVandermonde n b).mulVec := by
  classical
  change Function.Injective (colVandermonde m a ⊙ₖᵣ colVandermonde n b).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  -- Step 1: Translate `(colVandermonde m a ⊙ₖᵣ colVandermonde n b) *ᵥ x = 0` to polynomial pairs.
  have hzero : ∀ (i : Fin m) (j : Fin n),
      ∑ p : Fin P, a p ^ (i : ℕ) * b p ^ (j : ℕ) * x p = 0 := by
    intro i j
    have hij := congr_fun hx (i, j)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, colVandermonde_apply] using hij
  -- Step 2: For each `p₀`, build degree-`< m`, `< n` polynomials isolating `p₀`.
  ext p₀
  let S : Finset (Fin P) := Finset.univ.filter fun q ↦ a q ≠ a p₀
  let T : Finset (Fin P) := Finset.univ.filter fun q ↦ a q = a p₀ ∧ q ≠ p₀
  let f : Polynomial K := ∏ q ∈ S, (Polynomial.X - Polynomial.C (a q))
  let g : Polynomial K := ∏ q ∈ T, (Polynomial.X - Polynomial.C (b q))
  have hfdeg : f.natDegree < m :=
    lt_of_le_of_lt (polynomial_natDegree_prod_X_sub_C_le S a)
      (lt_of_lt_of_le (card_filter_lt_of_not_mem (p₀ := p₀) S (by simp [S])) hm)
  have hgdeg : g.natDegree < n :=
    lt_of_le_of_lt (polynomial_natDegree_prod_X_sub_C_le T b)
      (lt_of_lt_of_le (card_filter_lt_of_not_mem (p₀ := p₀) T (by simp [T])) hn)
  have hsum := sum_eval_mul_eval_mul_eq_zero_of_khatriRao_mulVec_eq_zero hzero f g hfdeg hgdeg
  -- Step 3: Collapse the sum to `p₀` and cancel nonzero `f.eval (a p₀) * g.eval (b p₀)`.
  have hsingle : ∑ p : Fin P, f.eval (a p) * g.eval (b p) * x p =
      f.eval (a p₀) * g.eval (b p₀) * x p₀ := by
    refine Finset.sum_eq_single p₀ ?_ (fun h ↦ absurd (Finset.mem_univ p₀) h)
    intro p _ hp
    by_cases ha : a p = a p₀
    · have hpT : p ∈ T := by simp [T, ha, hp]
      simp [eval_prod_X_sub_C_eq_zero_of_mem (c := b) hpT, g]
    · have hpS : p ∈ S := by simp [S, ha]
      simp [eval_prod_X_sub_C_eq_zero_of_mem (c := a) hpS, f]
  rw [hsingle] at hsum
  have hfne : f.eval (a p₀) ≠ 0 :=
    eval_prod_X_sub_C_ne_zero fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hgne : g.eval (b p₀) ≠ 0 := by
    refine eval_prod_X_sub_C_ne_zero fun q hq hbe ↦ ?_
    rcases (Finset.mem_filter.mp hq).2 with ⟨hqa, hqp⟩
    exact hqp (hab (Prod.ext hqa hbe))
  exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero hfne hgne)

/-- The column-wise Khatri–Rao product `colVandermonde m a ⊙ₖᵣ colVandermonde n b` over a field
`K` with `P ≤ m`, `P ≤ n`, and pairwise distinct generator pairs `(a p, b p)` has full column
rank `P`. -/
theorem rank_khatriRao_colVandermonde_of_injective {P m n : ℕ} {a b : Fin P → K}
    (hm : P ≤ m) (hn : P ≤ n) (hab : Function.Injective fun p ↦ (a p, b p)) :
    (colVandermonde m a ⊙ₖᵣ colVandermonde n b).rank = P := by
  simpa using
    rank_eq_card_of_mulVec_injective (mulVec_khatriRao_colVandermonde_injective hm hn hab)

private theorem rank_lt_of_not_mulVec_injective {m P : ℕ} (A : Matrix (Fin m) (Fin P) K)
    (hnot : ¬ Function.Injective A.mulVec) : A.rank < P := by
  change ¬ Function.Injective A.mulVecLin at hnot
  rw [← LinearMap.ker_eq_bot] at hnot
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot
  have : Nontrivial (LinearMap.ker A.mulVecLin) :=
    ⟨⟨⟨v, hv_mem⟩, 0, Subtype.coe_ne_coe.mp hv_ne⟩⟩
  have hker_pos : 0 < Module.finrank K (LinearMap.ker A.mulVecLin) := Module.finrank_pos
  have hrk := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hrk
  omega

/- Concrete non-degenerate `Fin 3` witness over `ℚ`: even when individual generator coordinates
collide (`a 0 = a 1` and `b 0 = b 2`), pairwise distinctness of `(a p, b p)` ensures full
column rank `3` for `colVandermonde 3 a ⊙ₖᵣ colVandermonde 3 b`. -/
example :
    let a : Fin 3 → ℚ := ![1, 1, 2]
    let b : Fin 3 → ℚ := ![1, 2, 1]
    (colVandermonde 3 a).rank < 3 ∧
      (colVandermonde 3 b).rank < 3 ∧
      (colVandermonde 3 a ⊙ₖᵣ colVandermonde 3 b).rank = 3 := by
  intro a b
  have ha : (colVandermonde 3 a).rank < 3 := by
    refine rank_lt_of_not_mulVec_injective (colVandermonde 3 a) fun hinj ↦ ?_
    have h01 : (colVandermonde 3 a).mulVec ![1, -1, 0] = (colVandermonde 3 a).mulVec 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, a]
    have hvec := congrFun (hinj h01) 0
    norm_num at hvec
  have hb : (colVandermonde 3 b).rank < 3 := by
    refine rank_lt_of_not_mulVec_injective (colVandermonde 3 b) fun hinj ↦ ?_
    have h02 : (colVandermonde 3 b).mulVec ![1, 0, -1] = (colVandermonde 3 b).mulVec 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, b]
    have hvec := congrFun (hinj h02) 0
    norm_num at hvec
  have hab : Function.Injective fun p : Fin 3 ↦ (a p, b p) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first | rfl | (simp [a, b] at hpq)
  exact ⟨ha, hb, rank_khatriRao_colVandermonde_of_injective (by decide) (by decide) hab⟩

end FieldRank

end PaperLib.Matrix
