/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Gårding Cone Hyperbolicity, Convexity, and Minkowski Concavity

Under standard Lean axioms, algebraic and geometric theory of the $k$-Hessian Gårding cones
$\Gamma_k$ and
$\overline{\Gamma}_k$ on real symmetric $N \times N$ matrices:

* Shift identity $S_k(A + t I) = \sum_{r=0}^k S_r(A) \binom{N-r}{N-k} t^{k-r}$ and closure
  properties under adding positive multiples of the identity.
* Lower-half-plane root persistence via Rouché's theorem (`TauCeti.rouche_exists_eq_zero_iff`)
  and **Gårding's hyperbolicity theorem**: for $A \in \Gamma_k$ and symmetric $B$, all complex
  roots of $z \mapsto S_k(B + z A)$ are real.
* Convexity and closedness of $\Gamma_k$ and $\overline{\Gamma}_k$, and **Gårding–Minkowski
  concavity** and superadditivity of $S_k^{1/k}$ and $S_k$ on $\Gamma_k$ and $\overline{\Gamma}_k$.
-/

public section

noncomputable section

open Complex Filter Finset Matrix Metric Polynomial Set Topology
open scoped Matrix RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Shift Identity and Complex Lower-Half-Plane Nonvanishing -/

section ShiftAndComplex

variable {N : ℕ}

private lemma isHermitian_iff_transpose_eq_aux {A : Matrix (Fin N) (Fin N) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma poly_eq_of_eval_eq_real {p q : ℝ[X]} (h : ∀ x : ℝ, p.eval x = q.eval x) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hfin : {x : ℝ | (p - q).eval x = 0}.Finite :=
    (p - q).roots.toFinset.finite_toSet.subset fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx
      simp [Polynomial.mem_roots hsub, hx]
  have huniv : (Set.univ : Set ℝ) ⊆ {x : ℝ | (p - q).eval x = 0} := fun x _ ↦ by
    simp [h x]
  exact Set.infinite_univ (hfin.subset huniv)

private lemma poly_eq_of_eval_eq_complex {p q : ℂ[X]} (h : ∀ z : ℂ, p.eval z = q.eval z) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hfin : {z : ℂ | (p - q).eval z = 0}.Finite :=
    (p - q).roots.toFinset.finite_toSet.subset fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz
      simp [Polynomial.mem_roots hsub, hz]
  have huniv : (Set.univ : Set ℂ) ⊆ {z : ℂ | (p - q).eval z = 0} := fun z _ ↦ by
    simp [h z]
  exact Set.infinite_univ (hfin.subset huniv)

private lemma eval_finset_sum_poly_aux {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma coeff_finset_sum_poly_aux {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- Shift identity for $S_k$: for $0 \le k \le N$,
$S_k(A + t I) = \sum_{r=0}^k S_r(A) \binom{N - r}{N - k} t^{k - r}$. -/
theorem pvElemSymm_add_smul_one {k : ℕ} (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    elemSymmMatrix k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      ∑ r ∈ Finset.range (k + 1),
        elemSymmMatrix r A * (Nat.choose (N - r) (N - k) : ℝ) * t ^ (k - r) := by
  let P : ℝ[X] := ∑ j ∈ Finset.range (N + 1),
    C (elemSymmMatrix j (A + t • (1 : Matrix (Fin N) (Fin N) ℝ))) * X ^ (N - j)
  let Q : ℝ[X] := ∑ r ∈ Finset.range (N + 1),
    C (elemSymmMatrix r A) * (X + C t) ^ (N - r)
  have hPQ : P = Q := poly_eq_of_eval_eq_real fun s ↦ by
    have hP : P.eval s = (s • (1 : Matrix (Fin N) (Fin N) ℝ) + (A + t • 1)).det := by
      rw [det_smul_one_add_eq_sum]
      simp only [P, eval_finset_sum_poly_aux, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hQ : Q.eval s = ((s + t) • (1 : Matrix (Fin N) (Fin N) ℝ) + A).det := by
      rw [det_smul_one_add_eq_sum]
      simp only [Q, eval_finset_sum_poly_aux, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    rw [hP, hQ, add_smul]
    congr 1
    abel
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N - k)) hPQ
  have hL : P.coeff (N - k) = elemSymmMatrix k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    simp only [P, coeff_finset_sum_poly_aux, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : N - k ≠ N - j := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) hk'
  have hR : Q.coeff (N - k) = ∑ r ∈ Finset.range (k + 1),
      elemSymmMatrix r A * (Nat.choose (N - r) (N - k) : ℝ) * t ^ (k - r) := by
    simp only [Q, coeff_finset_sum_poly_aux, Polynomial.coeff_C_mul]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ hkN)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow : (X + C t : ℝ[X]) ^ (N - r) =
          ∑ j ∈ Finset.range (N - r + 1),
            C (t ^ (N - r - j) * (Nat.choose (N - r) j : ℝ)) * X ^ j := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm]
      rw [hpow, coeff_finset_sum_poly_aux, Finset.sum_eq_single (N - k)]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        have hexp : N - r - (N - k) = k - r := by omega
        rw [hexp]; ring
      · intro j _ hjk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · simp
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : N - k < N - r + 1)) hnot
    · intro r hr hnot
      have hrk : k < r := by
        rw [Finset.mem_range] at hnot; omega
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hdeg : ((X + C t : ℝ[X]) ^ (N - r)).natDegree < N - k := by
        have h1 : ((X + C t : ℝ[X]) ^ (N - r)).natDegree ≤ N - r := by
          calc ((X + C t : ℝ[X]) ^ (N - r)).natDegree
              ≤ (N - r) * (X + C t : ℝ[X]).natDegree := Polynomial.natDegree_pow_le
            _ ≤ (N - r) * 1 := Nat.mul_le_mul_left _ (by
                calc (X + C t : ℝ[X]).natDegree
                    ≤ max (X : ℝ[X]).natDegree (C t).natDegree := Polynomial.natDegree_add_le _ _
                  _ ≤ 1 := by simp)
            _ = N - r := mul_one _
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [← hL, ← hR, hcoeff]

/-- Adding a nonnegative multiple of the identity preserves $\Gamma_k$ and increases $S_j$. -/
theorem IsStrictKAdmPV.add_smul_one {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A) {t : ℝ} (ht : 0 ≤ t) :
    IsStrictKAdmPV k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      ∀ j, 1 ≤ j → j ≤ k →
        elemSymmMatrix j A ≤ elemSymmMatrix j (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hsym : (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian :=
    isHermitian_iff_transpose_eq_aux.mpr (by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        isHermitian_iff_transpose_eq_aux.mp hA.1])
  have hge : ∀ j, 1 ≤ j → j ≤ k →
      elemSymmMatrix j A ≤ elemSymmMatrix j (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    intro j hj1 hjk
    rw [pvElemSymm_add_smul_one (hjk.trans hkN)]
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
    have hnonneg : 0 ≤ ∑ r ∈ Finset.range j,
        elemSymmMatrix r A * (Nat.choose (N - r) (N - j) : ℝ) * t ^ (j - r) := by
      refine Finset.sum_nonneg fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hSr : 0 ≤ elemSymmMatrix r A := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp
        · exact (hA.2 r hrpos (hrj.le.trans hjk)).le
      exact mul_nonneg (mul_nonneg hSr (Nat.cast_nonneg _)) (pow_nonneg ht _)
    linarith
  exact ⟨⟨hsym, fun j hj1 hjk ↦ lt_of_lt_of_le (hA.2 j hj1 hjk) (hge j hj1 hjk)⟩, hge⟩

/-- Adding a strictly positive multiple of the identity pushes $\overline{\Gamma}_k$ into
the open cone $\Gamma_k$. -/
theorem IsKAdmissibleMatrix.add_smul_one {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {t : ℝ} (ht : 0 < t) :
    IsStrictKAdmPV k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine ⟨isHermitian_iff_transpose_eq_aux.mpr (by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      isHermitian_iff_transpose_eq_aux.mp hA'.1]), fun j hj1 hjk ↦ ?_⟩
  rw [pvElemSymm_add_smul_one (hjk.trans hkN)]
  rw [Finset.sum_range_succ']
  simp only [elemSymmMatrix_zero, one_mul, Nat.sub_zero]
  have h0 : 0 < (Nat.choose N (N - j) : ℝ) * t ^ j :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le N j))) (pow_pos ht j)
  have hrest : 0 ≤ ∑ r ∈ Finset.range j,
      elemSymmMatrix (r + 1) A * (Nat.choose (N - (r + 1)) (N - j) : ℝ) * t ^ (j - (r + 1)) := by
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hrj : r + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    exact mul_nonneg (mul_nonneg (hA'.2 (r + 1) (Nat.succ_pos r) (hrj.trans hjk))
      (Nat.cast_nonneg _)) (pow_nonneg ht.le _)
  linarith

/-- Complex conjugation commutes with `pvElemSymmC`. -/
theorem elemSymmMatrixC_conj (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    pvElemSymmC k (M.map (starRingEnd ℂ)) = starRingEnd ℂ (pvElemSymmC k M) := by
  by_cases hkN : k ≤ N
  · rw [elemSymmMatrixC_of_le hkN, elemSymmMatrixC_of_le hkN,
      Matrix.charpoly_map (f := starRingEnd ℂ), Polynomial.coeff_map, map_mul, map_pow,
      map_neg, map_one]
  · rw [elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hkN),
      elemSymmMatrixC_of_gt (Nat.lt_of_not_ge hkN), map_zero]

private lemma natDegree_derivative_charZero {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hne : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp; omega)
    exact mul_ne_zero hlc (by exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1))
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)

/-- Nonvanishing in the upper half-plane: for real symmetric $B$, $1 \le k \le N$, and
$w \in \mathbb{C}$ with $\mathrm{Im}(w) > 0$, $S_k(B + w I) \ne 0$. -/
theorem elemSymmMatrixC_add_im_pos_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) {w : ℂ} (hw : 0 < w.im) :
    pvElemSymmC k (B.map Complex.ofReal + w • (1 : Matrix (Fin N) (Fin N) ℂ)) ≠ 0 := by
  let BC : Matrix (Fin N) (Fin N) ℂ := B.map Complex.ofReal
  let P : ℂ[X] := ∑ j ∈ Finset.range (N + 1),
    C (pvElemSymmC j (BC + w • (1 : Matrix (Fin N) (Fin N) ℂ))) * X ^ (N - j)
  let Q : ℂ[X] := ∏ i : Fin N, (X + C ((hB.eigenvalues i : ℂ) + w))
  have hPQ : P = Q := poly_eq_of_eval_eq_complex fun z ↦ by
    have hP : P.eval z = ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC).det := by
      rw [add_smul, add_assoc, add_comm (w • (1 : Matrix (Fin N) (Fin N) ℂ)) BC,
        det_smul_one_add_eq_sumC]
      simp only [P, eval_finset_sum_poly_aux, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hchar : ((-(z + w)) • (1 : Matrix (Fin N) (Fin N) ℂ) - BC).det =
        (BC.charpoly).eval (-(z + w)) := by
      rw [Matrix.eval_charpoly]
      congr 1; ext i j; by_cases h : i = j <;> simp [h]
    have hneg : (-(z + w)) • (1 : Matrix (Fin N) (Fin N) ℂ) - BC =
        (-1 : ℂ) • ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC) := by
      ext i j; simp; ring
    have hBCchar : BC.charpoly = ∏ i : Fin N, (X - C (hB.eigenvalues i : ℂ)) := by
      have hBCeq : BC = B.map Complex.ofRealHom := rfl
      rw [hBCeq, Matrix.charpoly_map, hB.charpoly_eq, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Polynomial.map_sub]
    have hdet1 : (-1 : ℂ) ^ N * ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC).det =
        (-1 : ℂ) ^ N * ∏ i : Fin N, (z + (hB.eigenvalues i : ℂ) + w) := by
      calc (-1 : ℂ) ^ N * ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC).det
          = ((-1 : ℂ) • ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC)).det := by
            rw [Matrix.det_smul, Fintype.card_fin]
        _ = (BC.charpoly).eval (-(z + w)) := by rw [← hneg, hchar]
        _ = ∏ i : Fin N, (-(z + w) - (hB.eigenvalues i : ℂ)) := by
            rw [hBCchar, Polynomial.eval_prod]
            refine Finset.prod_congr rfl fun i _ ↦ by simp
        _ = ∏ i : Fin N, ((-1 : ℂ) * (z + (hB.eigenvalues i : ℂ) + w)) := by
            refine Finset.prod_congr rfl fun i _ ↦ by ring
        _ = (-1 : ℂ) ^ N * ∏ i : Fin N, (z + (hB.eigenvalues i : ℂ) + w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdet2 : ((z + w) • (1 : Matrix (Fin N) (Fin N) ℂ) + BC).det =
        ∏ i : Fin N, (z + (hB.eigenvalues i : ℂ) + w) :=
      mul_left_cancel₀ (pow_ne_zero N (by norm_num : (-1 : ℂ) ≠ 0)) hdet1
    rw [hP, hdet2]
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  have hQdeg : Q.natDegree = N := by
    have hmonic : ∀ i : Fin N, (X + C ((hB.eigenvalues i : ℂ) + w)).Monic := fun i ↦
      Polynomial.monic_X_add_C _
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ hmonic i)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hQroots : ∀ z : ℂ, Q.eval z = 0 → z.im < 0 := by
    intro z hz
    simp only [Q, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
    rcases hz with ⟨i, _, hi⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hi
    have hz_eq : z = -((hB.eigenvalues i : ℂ) + w) := eq_neg_of_add_eq_zero_left hi
    rw [hz_eq]
    simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, zero_add]
    linarith
  have hiter : ∀ m : ℕ, m ≤ N - k →
      (Polynomial.derivative^[m] Q).natDegree = N - m ∧
        ∀ z : ℂ, (Polynomial.derivative^[m] Q).eval z = 0 → z.im < 0 := by
    intro m
    induction m with
    | zero => intro _; simpa [hQdeg] using hQroots
    | succ m ih =>
      intro hm
      obtain ⟨hdeg_m, hroots_m⟩ := ih (Nat.le_of_succ_le hm)
      have hpos : 1 ≤ (Polynomial.derivative^[m] Q).natDegree := by omega
      rw [Function.iterate_succ_apply']
      refine ⟨?_, gaussLucas_im_neg hpos hroots_m⟩
      rw [natDegree_derivative_charZero hpos, hdeg_m]; omega
  obtain ⟨_, hroots_final⟩ := hiter (N - k) le_rfl
  have h0_ne : (Polynomial.derivative^[N - k] Q).eval 0 ≠ 0 := fun h0 ↦ by
    have hlt := hroots_final 0 h0
    simp at hlt
  have heval0 : (Polynomial.derivative^[N - k] Q).eval 0 =
      ((N - k).factorial : ℂ) * P.coeff (N - k) := by
    rw [← hPQ, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  have hPcoeff : P.coeff (N - k) = pvElemSymmC k (BC + w • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    simp only [P, coeff_finset_sum_poly_aux, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : N - k ≠ N - j := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) hk'
  rw [heval0, hPcoeff] at h0_ne
  exact right_ne_zero_of_mul h0_ne

/-- Nonvanishing off the real axis: if $\mathrm{Im}(w) \ne 0$, then $S_k(B + w I) \ne 0$. -/
theorem elemSymmMatrixC_add_im_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) {w : ℂ} (hw : w.im ≠ 0) :
    pvElemSymmC k (B.map Complex.ofReal + w • (1 : Matrix (Fin N) (Fin N) ℂ)) ≠ 0 := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have hpos : 0 < (starRingEnd ℂ w).im := by simp; linarith
    have hne := elemSymmMatrixC_add_im_pos_ne_zero hk1 hkN hB hpos
    intro h0
    apply hne
    have hmap : (B.map Complex.ofReal + w • (1 : Matrix (Fin N) (Fin N) ℂ)).map (starRingEnd ℂ) =
        B.map Complex.ofReal + (starRingEnd ℂ w) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [← hmap, elemSymmMatrixC_conj, h0, map_zero]
  · exact elemSymmMatrixC_add_im_pos_ne_zero hk1 hkN hB hgt

end ShiftAndComplex

/-! ### 2. Explicit Parameterized Polynomial, Rouché Persistence, and Gårding Hyperbolicity -/

section GardingHyperbolicity

variable {N : ℕ}

/-- Explicit polynomial $z \mapsto S_k(C_0 + z D)$ of degree $\le k$, with coefficients manifestly
continuous in $(C_0, D)$. -/
private def elemSymmPolyC (k : ℕ) (C₀ D : Matrix (Fin N) (Fin N) ℂ) : ℂ[X] :=
  ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) •
    ∑ T ∈ Finset.univ.powersetCard (N - k),
      (∏ l ∈ T, if σ l = l then (1 : ℂ) else 0) •
        ∏ l ∈ Finset.univ \ T, (C (C₀ (σ l) l) + C (D (σ l) l) * X)

private lemma elemSymmPolyC_eval {k : ℕ} (hkN : k ≤ N)
    (C₀ D : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (elemSymmPolyC k C₀ D).eval z = pvElemSymmC k (C₀ + z • D) := by
  set M : Matrix (Fin N) (Fin N) ℂ := C₀ + z • D
  let P : ℂ[X] := ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C).det
  let Q : ℂ[X] := ∑ j ∈ Finset.range (N + 1), C (pvElemSymmC j M) * X ^ (N - j)
  have hPQ : P = Q := poly_eq_of_eval_eq_complex fun y ↦ by
    have hmap : (Polynomial.evalRingHom y).mapMatrix
        ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C) =
        y • (1 : Matrix (Fin N) (Fin N) ℂ) + M := by
      ext i j; by_cases h : i = j <;> simp [h]
    have hdet := RingHom.map_det (Polynomial.evalRingHom y)
      ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C)
    rw [hmap] at hdet
    change (Polynomial.evalRingHom y) P = Q.eval y
    rw [hdet, det_smul_one_add_eq_sumC]
    simp only [Q, eval_finset_sum_poly_aux, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hQcoeff : Q.coeff (N - k) = pvElemSymmC k M := by
    simp only [Q, coeff_finset_sum_poly_aux, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : N - k ≠ N - j := by omega
      simp [hne]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) hk'
  have hPcoeff : P.coeff (N - k) = (elemSymmPolyC k C₀ D).eval z := by
    have hPexp : P = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) •
        ∑ T ∈ Finset.univ.powerset,
          C ((∏ l ∈ T, if σ l = l then (1 : ℂ) else 0) *
              (∏ l ∈ Finset.univ \ T, M (σ l) l)) * X ^ T.card := by
      simp only [P, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsign : (Equiv.Perm.sign σ) •
          (∏ l : Fin N, ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C) (σ l) l) =
          (Equiv.Perm.sign σ : ℂ) •
          (∏ l : Fin N, ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C) (σ l) l) := by
        rw [Units.smul_def, zsmul_eq_mul, Polynomial.smul_eq_C_mul]
        simp
      rw [hsign]
      congr 1
      have hprod_entry : ∀ l : Fin N,
          ((X : ℂ[X]) • (1 : Matrix (Fin N) (Fin N) ℂ[X]) + M.map C) (σ l) l =
            C (if σ l = l then (1 : ℂ) else 0) * X + C (M (σ l) l) := fun l ↦ by
        by_cases h : σ l = l <;> simp [h]
      simp_rw [hprod_entry]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod C, ← map_prod C, map_mul]
      ring
    rw [hPexp, coeff_finset_sum_poly_aux]
    simp only [elemSymmPolyC, eval_finset_sum_poly_aux, Polynomial.eval_smul, smul_eq_mul,
      AddMonoidAlgebra.coeff_smul_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [coeff_finset_sum_poly_aux]
    have hsub : (Finset.univ : Finset (Fin N)).powersetCard (N - k) ⊆ Finset.univ.powerset :=
      fun T hT ↦ Finset.mem_powerset.mpr (Finset.subset_univ T)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hcard : T.card = N - k := (Finset.mem_powersetCard.mp hT).2
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hcard, ite_true, mul_one,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      simp [M, mul_comm]
    · intro T hT hnot
      have hcard_ne : T.card ≠ N - k := fun hc ↦
        hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hc⟩)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · omega
      · simp
  rw [← hPcoeff, hPQ, hQcoeff]

private lemma elemSymmPolyC_natDegree_le {k : ℕ} (hkN : k ≤ N)
    (C₀ D : Matrix (Fin N) (Fin N) ℂ) :
    (elemSymmPolyC k C₀ D).natDegree ≤ k := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T hT ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  have hcard : (Finset.univ \ T).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hT).2]
    omega
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∑ l ∈ Finset.univ \ T, (C (C₀ (σ l) l) + C (D (σ l) l) * X).natDegree ≤
      ∑ _l ∈ Finset.univ \ T, 1 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, Nat.zero_max]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  exact hle.trans (by simp [hcard])

private lemma elemSymmPolyC_coeff_top {k : ℕ} (hkN : k ≤ N)
    (C₀ D : Matrix (Fin N) (Fin N) ℂ) :
    (elemSymmPolyC k C₀ D).coeff k = pvElemSymmC k D := by
  obtain ⟨p, _, hpk, hpeval⟩ := exists_poly_elemSymmMatrixC_add_smul k C₀ D
  have heq : elemSymmPolyC k C₀ D = p :=
    poly_eq_of_eval_eq_complex fun z ↦ by rw [elemSymmPolyC_eval hkN, hpeval]
  rw [heq, hpk]

private lemma continuousOn_finset_sum_aux {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Finset ι} {f : ι → α → β} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_coeff_prod_poly {ι : Type*} {S : Set ℝ}
    (s : Finset ι) (f : ι → ℝ → ℂ[X])
    (hf : ∀ i ∈ s, ∀ m : ℕ, ContinuousOn (fun t ↦ (f i t).coeff m) S) :
    ∀ m : ℕ, ContinuousOn (fun t ↦ (∏ i ∈ s, f i t).coeff m) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [Finset.prod_empty]; exact continuousOn_const
  | @insert a s ha ih =>
    intro m
    have hfun : (fun t ↦ (∏ i ∈ insert a s, f i t).coeff m) =
        fun t ↦ ∑ p ∈ Finset.antidiagonal m,
          (f a t).coeff p.1 * (∏ i ∈ s, f i t).coeff p.2 := by
      funext t; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hfun]
    exact continuousOn_finset_sum_aux fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma continuousOn_elemSymmPolyC_coeff {k : ℕ} {S : Set ℝ}
    (C₀ D : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (hC₀ : ∀ i j, ContinuousOn (fun s ↦ C₀ s i j) S)
    (hD : ∀ i j, ContinuousOn (fun s ↦ D s i j) S) (m : ℕ) :
    ContinuousOn (fun s ↦ (elemSymmPolyC k (C₀ s) (D s)).coeff m) S := by
  have hfun : (fun s ↦ (elemSymmPolyC k (C₀ s) (D s)).coeff m) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
        ∑ T ∈ Finset.univ.powersetCard (N - k),
          (∏ l ∈ T, if σ l = l then (1 : ℂ) else 0) *
            (∏ l ∈ Finset.univ \ T, (C (C₀ s (σ l) l) + C (D s (σ l) l) * X)).coeff m := by
    funext s
    simp only [elemSymmPolyC, coeff_finset_sum_poly_aux, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul]
  rw [hfun]
  refine continuousOn_finset_sum_aux fun σ _ ↦ continuousOn_const.mul ?_
  refine continuousOn_finset_sum_aux fun T _ ↦ continuousOn_const.mul ?_
  refine continuousOn_coeff_prod_poly (Finset.univ \ T) _ (fun l _ n ↦ ?_) m
  have hlin : (fun s ↦ (C (C₀ s (σ l) l) + C (D s (σ l) l) * X).coeff n) =
      fun s ↦ (if n = 0 then C₀ s (σ l) l else 0) + (if n = 1 then D s (σ l) l else 0) := by
    funext s
    simp [Polynomial.coeff_C, Polynomial.coeff_X]
  rw [hlin]
  refine ContinuousOn.add ?_ ?_
  · split_ifs
    · exact hC₀ (σ l) l
    · exact continuousOn_const
  · split_ifs
    · exact hD (σ l) l
    · exact continuousOn_const

private lemma analyticOnNhd_eval_poly (p : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ p.eval z) s := by
  have hfun : (fun z : ℂ ↦ p.eval z) =
      fun z ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * z ^ j := by
    funext z; rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  refine Finset.analyticOnNhd_fun_sum _ fun j _ ↦ ?_
  exact analyticOnNhd_const.mul (analyticOnNhd_id.pow j)

private lemma eval_sub_lt_of_coeff_lt {k : ℕ} {p q : ℂ[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k)
    {M η : ℝ} (hM1 : 1 ≤ M) (hη : 0 < η) {z : ℂ} (hzM : ‖z‖ ≤ M)
    (hcoeff : ∀ j ∈ Finset.range (k + 1),
      ‖p.coeff j - q.coeff j‖ < η / ((k + 1 : ℝ) * M ^ k)) :
    ‖p.eval z - q.eval z‖ < η := by
  have hMk_pos : 0 < (k + 1 : ℝ) * M ^ k := mul_pos (by positivity) (pow_pos (by linarith) k)
  have hdiff : p.eval z - q.eval z =
      ∑ j ∈ Finset.range (k + 1), (p.coeff j - q.coeff j) * z ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc ‖∑ j ∈ Finset.range (k + 1), (p.coeff j - q.coeff j) * z ^ j‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖(p.coeff j - q.coeff j) * z ^ j‖ := norm_sum_le _ _
    _ < ∑ _j ∈ Finset.range (k + 1), (η / ((k + 1 : ℝ) * M ^ k)) * M ^ k := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
        intro j hj
        rw [norm_mul, norm_pow]
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : ‖z‖ ^ j ≤ M ^ k :=
          (pow_le_pow_left₀ (norm_nonneg z) hzM j).trans (pow_le_pow_right₀ hM1 hjk)
        exact (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (hcoeff j hj) (pow_pos (by linarith) k))
    _ = η := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hMk_ne : ((k + 1 : ℝ) * M ^ k) ≠ 0 := hMk_pos.ne'
        simp only [Nat.cast_add, Nat.cast_one]
        field_simp [hMk_ne]

/-- **Rouché limit lemma**: if a sequence of polynomials $p_n$ of degree $\le k$ converges
coefficientwise to $p$ with $p.\mathrm{coeff}\ k \ne 0$, and every root of every $p_n$ has
$\mathrm{Im}(z) < 0$, then every root of $p$ has $\mathrm{Im}(z) \le 0$. -/
private lemma roots_im_nonpos_of_tendsto {k : ℕ} (p_seq : ℕ → ℂ[X]) (p : ℂ[X])
    (hdeg_seq : ∀ n, (p_seq n).natDegree ≤ k) (hdeg : p.natDegree ≤ k)
    (hlc : p.coeff k ≠ 0)
    (htend : ∀ j ≤ k, Tendsto (fun n ↦ (p_seq n).coeff j) atTop (𝓝 (p.coeff j)))
    (hroots : ∀ n (z : ℂ), (p_seq n).eval z = 0 → z.im < 0) :
    ∀ z : ℂ, p.eval z = 0 → z.im ≤ 0 := by
  intro z₀ hz₀
  by_contra hpos
  push Not at hpos
  have hpne : p ≠ 0 := fun h0 ↦ hlc (by rw [h0, Polynomial.coeff_zero])
  have hfin_dist : (p.roots.toFinset.image (fun w ↦ dist z₀ w) : Set ℝ).Finite :=
    Finset.finite_toSet _
  have hinf : (Set.Ioo (0 : ℝ) (z₀.im / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨r, ⟨hr0, hrim⟩, hr_not⟩ := (hinf.sdiff hfin_dist).nonempty
  have hsph_ne : ∀ z ∈ sphere z₀ r, p.eval z ≠ 0 := by
    intro z hz h0
    apply hr_not
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr h0), ?_⟩
    rw [dist_comm, Metric.mem_sphere.mp hz]
  have hsph_nonempty : (sphere z₀ r).Nonempty :=
    ⟨z₀ + (r : ℂ), by rw [Metric.mem_sphere, dist_eq_norm]; simp [abs_of_pos hr0]⟩
  obtain ⟨z_min, hz_min, hmin⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn hsph_nonempty
      (continuous_norm.comp_continuousOn
        ((analyticOnNhd_eval_poly p Set.univ).continuousOn.mono (Set.subset_univ _)))
  set η : ℝ := ‖p.eval z_min‖
  have hη : 0 < η := norm_pos_iff.mpr (hsph_ne z_min hz_min)
  set M : ℝ := max 1 (‖z₀‖ + r)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hε : 0 < η / ((k + 1 : ℝ) * M ^ k) :=
    div_pos hη (mul_pos (by positivity) (pow_pos (by linarith) k))
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (k + 1),
      ‖(p_seq n).coeff j - p.coeff j‖ < η / ((k + 1 : ℝ) * M ^ k) := by
    rw [eventually_all_finset]
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlim := (htend j hjk).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hlim] with n hn
    simpa [Metric.mem_ball, dist_eq_norm] using hn
  obtain ⟨n, hn⟩ := hev_all.exists
  have hrouche : ∀ z ∈ sphere z₀ r, ‖p.eval z - (p_seq n).eval z‖ < ‖p.eval z‖ := by
    intro z hz
    have hzM : ‖z‖ ≤ M := by
      have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      have h2 : ‖z - z₀‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
      linarith [le_max_right (1 : ℝ) (‖z₀‖ + r)]
    have hbound := eval_sub_lt_of_coeff_lt hdeg (hdeg_seq n) hM1 hη hzM fun j hj ↦ by
      rw [norm_sub_rev]; exact hn j hj
    exact hbound.trans_le (hmin hz)
  have hex := (TauCeti.rouche_exists_eq_zero_iff
    (analyticOnNhd_eval_poly p _) (analyticOnNhd_eval_poly (p_seq n) _) hrouche).mp
    ⟨z₀, Metric.mem_ball_self hr0, hz₀⟩
  rcases hex with ⟨z₁, hz₁_ball, hz₁_root⟩
  have hz₁_dist : ‖z₁ - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_ball
  have him_diff : |z₁.im - z₀.im| ≤ ‖z₁ - z₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z₁ - z₀)
  have hz₁_im : 0 < z₁.im := by
    have := (abs_le.mp (him_diff.trans hz₁_dist.le)).1
    linarith
  linarith [hroots n z₁ hz₁_root]

/-- **Half-plane root persistence via Rouché's theorem**: if a continuous family of complex
polynomials $p_s$ on $[0, 1]$ of exact degree $k \ge 1$ never vanishes on $\mathbb{R}$ and has
all roots in $\{\mathrm{Im}(z) < 0\}$ at $s = 0$, then all roots of $p_s$ lie in
$\{\mathrm{Im}(z) < 0\}$ for every $s \in [0, 1]$. -/
private lemma roots_im_neg_of_homotopy {k : ℕ} (hk1 : 1 ≤ k) (p : ℝ → ℂ[X])
    (hdeg : ∀ s ∈ Icc (0 : ℝ) 1, (p s).natDegree ≤ k)
    (hcont : ∀ j ≤ k, ContinuousOn (fun s ↦ (p s).coeff j) (Icc 0 1))
    (hlc : ∀ s ∈ Icc (0 : ℝ) 1, (p s).coeff k ≠ 0)
    (hreal : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, (p s).eval (x : ℂ) ≠ 0)
    (hbase : ∀ z : ℂ, (p 0).eval z = 0 → z.im < 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, (p s).eval z = 0 → z.im < 0 := by
  -- Step 1: Uniform Cauchy root radius R on [0, 1].
  have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨s_m, hs_m, hmin_lc⟩ := hIcc.exists_isMinOn hIcc_ne
    (continuous_norm.comp_continuousOn (hcont k le_rfl))
  set m : ℝ := ‖(p s_m).coeff k‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hlc s_m hs_m)
  have hex_M : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ∈ Finset.range k, ∀ s ∈ Icc (0 : ℝ) 1, ‖(p s).coeff j‖ ≤ M := by
    have hmax : ∀ j ∈ Finset.range k, ∃ Mj : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ‖(p s).coeff j‖ ≤ Mj := by
      intro j hj
      have hjk : j ≤ k := (Finset.mem_range.mp hj).le
      obtain ⟨s_j, _, hs_j⟩ := hIcc.exists_isMaxOn hIcc_ne
        (continuous_norm.comp_continuousOn (hcont j hjk))
      exact ⟨‖(p s_j).coeff j‖, fun s hs ↦ hs_j hs⟩
    choose Mj hMj using hmax
    refine ⟨∑ j ∈ Finset.range k, max 0 (if hj : j ∈ Finset.range k then Mj j hj else 0),
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun j hj s hs ↦ ?_⟩
    calc ‖(p s).coeff j‖
        ≤ Mj j hj := hMj j hj s hs
      _ ≤ max 0 (if hj' : j ∈ Finset.range k then Mj j hj' else 0) := by
          simp only [hj, ↓reduceDIte]; exact le_max_right _ _
      _ ≤ ∑ i ∈ Finset.range k, max 0 (if hi : i ∈ Finset.range k then Mj i hi else 0) :=
          Finset.single_le_sum (f := fun i ↦ max 0 (if hi : i ∈ Finset.range k then Mj i hi else 0))
            (fun _ _ ↦ le_max_left _ _) hj
  obtain ⟨M, hM0, hM⟩ := hex_M
  set R : ℝ := 1 + (k : ℝ) * M / m
  have hR1 : 1 ≤ R := by
    have : 0 ≤ (k : ℝ) * M / m := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hM0) hm_pos.le
    linarith
  have hroot_bound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, (p s).eval z = 0 → ‖z‖ ≤ R := by
    intro s hs z hz
    by_contra hgt
    push Not at hgt
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hR1 hgt
    have hz0 : 0 < ‖z‖ := by linarith
    have heval : (p s).eval z = (p s).coeff k * z ^ k +
        ∑ j ∈ Finset.range k, (p s).coeff j * z ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg s hs)), Finset.sum_range_succ,
        add_comm]
    have hlt_tail : ‖∑ j ∈ Finset.range k, (p s).coeff j * z ^ j‖ < ‖(p s).coeff k * z ^ k‖ := by
      calc ‖∑ j ∈ Finset.range k, (p s).coeff j * z ^ j‖
          ≤ ∑ j ∈ Finset.range k, ‖(p s).coeff j * z ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range k, M * ‖z‖ ^ (k - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, norm_pow]
            have hjk : j ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul (hM j hj s hs) (pow_le_pow_right₀ hz1.le hjk)
              (pow_nonneg hz0.le j) hM0
        _ = (k : ℝ) * M * ‖z‖ ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ < m * ‖z‖ * ‖z‖ ^ (k - 1) := by
            have hkMm : (k : ℝ) * M < m * ‖z‖ := by
              have h1 : (k : ℝ) * M / m < ‖z‖ := by linarith
              exact (div_lt_iff₀ hm_pos).mp h1 |>.trans_eq (mul_comm _ _)
            exact mul_lt_mul_of_pos_right hkMm (pow_pos hz0 _)
        _ = m * ‖z‖ ^ k := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
        _ ≤ ‖(p s).coeff k * z ^ k‖ := by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right (hmin_lc hs) (pow_nonneg hz0.le k)
    have hne : (p s).eval z ≠ 0 := by
      rw [heval]
      intro h0
      have heq : (p s).coeff k * z ^ k = -(∑ j ∈ Finset.range k, (p s).coeff j * z ^ j) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm := congrArg norm heq
      rw [norm_neg] at hnorm
      linarith
    exact hne hz
  -- Step 2: Clopen connectedness argument on [0, 1].
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ z : ℂ, (p s).eval z = 0 → z.im < 0}
  have hS_open : ∀ s ∈ S, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < δ → t ∈ S := by
    intro s ⟨hsI, hsS⟩
    let K : Set ℂ := closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R).inter_right
        (isClosed_le continuous_const Complex.continuous_im)
    have hK_ne : K.Nonempty := ⟨0, by simp [K, show (0 : ℝ) ≤ R by linarith]⟩
    obtain ⟨z_min, hz_min, hminK⟩ :=
      hK_comp.exists_isMinOn hK_ne
        (continuous_norm.comp_continuousOn
          ((analyticOnNhd_eval_poly (p s) Set.univ).continuousOn.mono (Set.subset_univ _)))
    set η : ℝ := ‖(p s).eval z_min‖
    have hη : 0 < η := norm_pos_iff.mpr fun h0 ↦ not_lt.mpr hz_min.2 (hsS z_min h0)
    set ε : ℝ := η / ((k + 1 : ℝ) * R ^ k)
    have hε : 0 < ε := div_pos hη (mul_pos (by positivity) (pow_pos (by linarith) k))
    have hδ_each : ∀ j ∈ Finset.range (k + 1), ∃ δj > 0, ∀ t ∈ Icc (0 : ℝ) 1,
        |t - s| < δj → ‖(p t).coeff j - (p s).coeff j‖ < ε := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcw := Metric.continuousWithinAt_iff.mp ((hcont j hjk).continuousWithinAt hsI) ε hε
      rcases hcw with ⟨δj, hδj, hball⟩
      exact ⟨δj, hδj, fun t ht hts ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using hball ht (by simpa [Real.dist_eq] using hts)⟩
    choose δj hδj_pos hδj using hδ_each
    set δ : ℝ := (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ if hj : j ∈ Finset.range (k + 1) then δj j hj else 1)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro j hj; simp [hj, hδj_pos j hj]
    refine ⟨δ, hδ_pos, fun t ht hts ↦ ⟨ht, fun z hz ↦ ?_⟩⟩
    by_contra hge
    push Not at hge
    have hzK : z ∈ K :=
      ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hroot_bound t ht z hz, hge⟩
    have hlt_η := eval_sub_lt_of_coeff_lt (hdeg t ht) (hdeg s hsI) hR1 hη
      (hroot_bound t ht z hz) fun j hj ↦ by
        have hδ_le : δ ≤ δj j hj := by
          have h1 := Finset.inf'_le
            (fun i ↦ if hi : i ∈ Finset.range (k + 1) then δj i hi else 1) hj
          simpa only [δ, hj, ↓reduceDIte] using h1
        exact hδj j hj t ht (hts.trans_le hδ_le)
    rw [hz, zero_sub, norm_neg] at hlt_η
    have hge_η : η ≤ ‖(p s).eval z‖ := hminK hzK
    linarith
  have hSc_open : ∀ s ∈ Icc (0 : ℝ) 1 \ S,
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < δ → t ∉ S := by
    intro s ⟨hsI, hs_notS⟩
    have hex_z : ∃ z₀ : ℂ, (p s).eval z₀ = 0 ∧ 0 ≤ z₀.im := by
      by_contra hall; push Not at hall; exact hs_notS ⟨hsI, hall⟩
    obtain ⟨z₀, hz₀, hz₀_ge⟩ := hex_z
    have hz₀_pos : 0 < z₀.im := lt_of_le_of_ne hz₀_ge fun heq ↦ by
      have hzreal : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [heq.symm])
      rw [hzreal] at hz₀
      exact hreal s hsI z₀.re hz₀
    have hpne : p s ≠ 0 := fun h0 ↦ hlc s hsI (by rw [h0, Polynomial.coeff_zero])
    have hfin_dist : ((p s).roots.toFinset.image (fun w ↦ dist z₀ w) : Set ℝ).Finite :=
      Finset.finite_toSet _
    have hinf : (Set.Ioo (0 : ℝ) (z₀.im / 2)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨r, ⟨hr0, hrim⟩, hr_not⟩ := (hinf.sdiff hfin_dist).nonempty
    have hsph_ne : ∀ z ∈ sphere z₀ r, (p s).eval z ≠ 0 := by
      intro z hz h0
      apply hr_not
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr h0), ?_⟩
      rw [dist_comm, Metric.mem_sphere.mp hz]
    have hsph_ne' : (sphere z₀ r).Nonempty :=
      ⟨z₀ + (r : ℂ), by rw [Metric.mem_sphere, dist_eq_norm]; simp [abs_of_pos hr0]⟩
    obtain ⟨z_min, hz_min, hminS⟩ :=
      (isCompact_sphere z₀ r).exists_isMinOn hsph_ne'
        (continuous_norm.comp_continuousOn
          ((analyticOnNhd_eval_poly (p s) Set.univ).continuousOn.mono (Set.subset_univ _)))
    set η : ℝ := ‖(p s).eval z_min‖
    have hη : 0 < η := norm_pos_iff.mpr (hsph_ne z_min hz_min)
    set M' : ℝ := max 1 (‖z₀‖ + r)
    have hM'1 : 1 ≤ M' := le_max_left _ _
    set ε : ℝ := η / ((k + 1 : ℝ) * M' ^ k)
    have hε : 0 < ε := div_pos hη (mul_pos (by positivity) (pow_pos (by linarith) k))
    have hδ_each : ∀ j ∈ Finset.range (k + 1), ∃ δj > 0, ∀ t ∈ Icc (0 : ℝ) 1,
        |t - s| < δj → ‖(p s).coeff j - (p t).coeff j‖ < ε := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcw := Metric.continuousWithinAt_iff.mp ((hcont j hjk).continuousWithinAt hsI) ε hε
      rcases hcw with ⟨δj, hδj, hball⟩
      exact ⟨δj, hδj, fun t ht hts ↦ by
        rw [norm_sub_rev]
        simpa [Real.dist_eq, dist_eq_norm] using hball ht (by simpa [Real.dist_eq] using hts)⟩
    choose δj hδj_pos hδj using hδ_each
    set δ : ℝ := (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ if hj : j ∈ Finset.range (k + 1) then δj j hj else 1)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro j hj; simp [hj, hδj_pos j hj]
    refine ⟨δ, hδ_pos, fun t ht hts htS ↦ ?_⟩
    have hrouche : ∀ z ∈ sphere z₀ r, ‖(p s).eval z - (p t).eval z‖ < ‖(p s).eval z‖ := by
      intro z hz
      have hzM : ‖z‖ ≤ M' := by
        have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
        have h2 : ‖z - z₀‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
        linarith [le_max_right (1 : ℝ) (‖z₀‖ + r)]
      have hlt_η := eval_sub_lt_of_coeff_lt (hdeg s hsI) (hdeg t ht) hM'1 hη hzM fun j hj ↦ by
        have hδ_le : δ ≤ δj j hj := by
          have h1 := Finset.inf'_le
            (fun i ↦ if hi : i ∈ Finset.range (k + 1) then δj i hi else 1) hj
          simpa only [δ, hj, ↓reduceDIte] using h1
        exact hδj j hj t ht (hts.trans_le hδ_le)
      exact hlt_η.trans_le (hminS hz)
    have hex := (TauCeti.rouche_exists_eq_zero_iff
      (analyticOnNhd_eval_poly (p s) _) (analyticOnNhd_eval_poly (p t) _) hrouche).mp
      ⟨z₀, Metric.mem_ball_self hr0, hz₀⟩
    rcases hex with ⟨z₁, hz₁_ball, hz₁_root⟩
    have hz₁_dist : ‖z₁ - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_ball
    have him_diff : |z₁.im - z₀.im| ≤ ‖z₁ - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z₁ - z₀)
    have hz₁_im : 0 < z₁.im := by
      have := (abs_le.mp (him_diff.trans hz₁_dist.le)).1
      linarith
    linarith [htS.2 z₁ hz₁_root]
  -- Step 3: Conclude S = Icc 0 1 by connectedness of [0, 1].
  let U : Set ℝ := ⋃ s : S, Metric.ball s.val (Classical.choose (hS_open s.val s.property))
  let V : Set ℝ :=
    ⋃ s : ↑(Icc (0 : ℝ) 1 \ S), Metric.ball s.val (Classical.choose (hSc_open s.val s.property))
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hcover : Icc (0 : ℝ) 1 ⊆ U ∪ V := fun s hs ↦ by
    by_cases hsS : s ∈ S
    · left
      exact Set.mem_iUnion.mpr ⟨⟨s, hsS⟩,
        Metric.mem_ball_self (Classical.choose_spec (hS_open s hsS)).1⟩
    · right
      have hsc : s ∈ Icc (0 : ℝ) 1 \ S := ⟨hs, hsS⟩
      exact Set.mem_iUnion.mpr ⟨⟨s, hsc⟩,
        Metric.mem_ball_self (Classical.choose_spec (hSc_open s hsc)).1⟩
  have hU_in_S : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U → t ∈ S := by
    intro t ht htU
    rcases Set.mem_iUnion.mp htU with ⟨⟨s, hsS⟩, hball⟩
    exact (Classical.choose_spec (hS_open s hsS)).2 t ht
      (by simpa [Metric.mem_ball, Real.dist_eq] using hball)
  have hV_not_S : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ V → t ∉ S := by
    intro t ht htV
    rcases Set.mem_iUnion.mp htV with ⟨⟨s, hsc⟩, hball⟩
    exact (Classical.choose_spec (hSc_open s hsc)).2 t ht
      (by simpa [Metric.mem_ball, Real.dist_eq] using hball)
  have h0S : (0 : ℝ) ∈ S := ⟨by norm_num, hbase⟩
  have hneU : (Icc (0 : ℝ) 1 ∩ U).Nonempty :=
    ⟨0, by norm_num, Set.mem_iUnion.mpr ⟨⟨0, h0S⟩,
      Metric.mem_ball_self (Classical.choose_spec (hS_open 0 h0S)).1⟩⟩
  have hV_empty : ¬ (Icc (0 : ℝ) 1 ∩ V).Nonempty := fun hneV ↦ by
    have hinter := isPreconnected_Icc U V hU_open hV_open hcover hneU hneV
    rcases hinter with ⟨t, htI, htU, htV⟩
    exact hV_not_S t htI htV (hU_in_S t htI htU)
  intro s hs
  rcases hcover hs with hsU | hsV
  · exact (hU_in_S s hs hsU).2
  · exact absurd ⟨s, hs, hsV⟩ hV_empty

private lemma strictKAdmissible_convex_one {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsStrictKAdmPV k ((1 - s) • (1 : Matrix (Fin N) (Fin N) ℝ) + s • A) := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simpa using pv_isStrictKAdm_one hkN
  · have heq : (1 - s) • (1 : Matrix (Fin N) (Fin N) ℝ) + s • A =
        s • (A + ((1 - s) / s) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_comm]
    rw [heq]
    have hshift := (hA.add_smul_one hkN (div_nonneg (by linarith : 0 ≤ 1 - s) hs_pos.le)).1
    exact hshift.smul hs_pos

/-- Perturbed Gårding hyperbolicity: for $A \in \Gamma_k$, symmetric $B$, and $v > 0$, all roots
of $z \mapsto S_k(B + z A + i v I)$ lie in the lower half-plane $\{\mathrm{Im}(z) < 0\}$. -/
private lemma garding_im_neg_of_im_pos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A)
    (hB : B.IsHermitian) {v : ℝ} (hv : 0 < v) :
    ∀ z : ℂ, pvElemSymmC k (B.map Complex.ofReal + z • A.map Complex.ofReal +
      ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 → z.im < 0 := by
  let As : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦
    (1 - s) • (1 : Matrix (Fin N) (Fin N) ℝ) + s • A
  let C₀ : Matrix (Fin N) (Fin N) ℂ :=
    B.map Complex.ofReal + ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ)
  let p : ℝ → ℂ[X] := fun s ↦ elemSymmPolyC k C₀ ((As s).map Complex.ofReal)
  have hAll := roots_im_neg_of_homotopy hk1 p
    (fun s _ ↦ elemSymmPolyC_natDegree_le hkN _ _)
    (fun j _ ↦ continuousOn_elemSymmPolyC_coeff (fun _ ↦ C₀) (fun s ↦ (As s).map Complex.ofReal)
      (fun _ _ ↦ continuousOn_const)
      (fun r c ↦ by
        have hfun : (fun s : ℝ ↦ ((As s).map Complex.ofReal) r c) =
            fun s ↦ (((1 - s) * (1 : Matrix (Fin N) (Fin N) ℝ) r c + s * A r c : ℝ) : ℂ) := by
          funext s; simp [As]
        rw [hfun]
        exact Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
            (continuousOn_id.mul continuousOn_const))
          (Set.mapsTo_univ _ _))
      j)
    (fun s hs ↦ by
      rw [elemSymmPolyC_coeff_top hkN, elemSymmMatrixC_map_ofReal]
      have hpos := (strictKAdmissible_convex_one hkN hA hs.1 hs.2).2 k hk1 le_rfl
      exact Complex.ofReal_ne_zero.mpr hpos.ne')
    (fun s hs x ↦ by
      rw [elemSymmPolyC_eval hkN]
      have hBx : (B + x • As s).IsHermitian :=
        isHermitian_iff_transpose_eq_aux.mpr (by
          rw [Matrix.transpose_add, Matrix.transpose_smul,
            isHermitian_iff_transpose_eq_aux.mp hB,
            isHermitian_iff_transpose_eq_aux.mp (strictKAdmissible_convex_one hkN hA hs.1 hs.2).1])
      have hmat : C₀ + (x : ℂ) • (As s).map Complex.ofReal =
          (B + x • As s).map Complex.ofReal +
            ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext r c; simp [C₀]; ring
      rw [hmat]
      exact elemSymmMatrixC_add_im_pos_ne_zero hk1 hkN hBx (by simp [hv]))
    (fun z hz ↦ by
      rw [elemSymmPolyC_eval hkN] at hz
      have hAs0 : As 0 = 1 := by simp [As]
      have hmat : C₀ + z • (As 0).map Complex.ofReal =
          B.map Complex.ofReal + (z + (v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hAs0]; ext r c; by_cases h : r = c <;> simp [C₀, h]; ring
      rw [hmat] at hz
      have him0 : (z + (v : ℂ) * Complex.I).im = 0 := by
        by_contra hne
        exact elemSymmMatrixC_add_im_ne_zero hk1 hkN hB hne hz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him0
      linarith)
  intro z hz
  refine hAll 1 ⟨zero_le_one, le_rfl⟩ z ?_
  rw [elemSymmPolyC_eval hkN]
  have hAs1 : As 1 = A := by simp [As]
  rw [hAs1]
  have hmat : C₀ + z • A.map Complex.ofReal =
      B.map Complex.ofReal + z • A.map Complex.ofReal +
        ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [C₀]; abel
  rw [hmat]; exact hz

/-- **Gårding's hyperbolicity theorem**: for $1 \le k \le N$, $A \in \Gamma_k$, and real symmetric
$B$, every complex root of $z \mapsto S_k(B + z A)$ is real. -/
theorem garding_real_roots {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A)
    (hB : B.IsHermitian) :
    ∀ z : ℂ, pvElemSymmC k (B.map Complex.ofReal + z • A.map Complex.ofReal) = 0 →
      z.im = 0 := by
  let p_seq : ℕ → ℂ[X] := fun n ↦
    elemSymmPolyC k
      (B.map Complex.ofReal + (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) •
        (1 : Matrix (Fin N) (Fin N) ℂ))
      (A.map Complex.ofReal)
  let p : ℂ[X] := elemSymmPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)
  have hle0 : ∀ z : ℂ, p.eval z = 0 → z.im ≤ 0 := by
    refine roots_im_nonpos_of_tendsto p_seq p
      (fun n ↦ elemSymmPolyC_natDegree_le hkN _ _)
      (elemSymmPolyC_natDegree_le hkN _ _)
      (by
        rw [elemSymmPolyC_coeff_top hkN, elemSymmMatrixC_map_ofReal]
        exact Complex.ofReal_ne_zero.mpr (hA.2 k hk1 le_rfl).ne')
      (fun j _ ↦ ?_)
      (fun n z hz ↦ ?_)
    · let f : ℝ → ℂ := fun v ↦
        (elemSymmPolyC k
          (B.map Complex.ofReal + ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ))
          (A.map Complex.ofReal)).coeff j
      have hf_cont : Continuous f := by
        rw [← continuousOn_univ]
        exact continuousOn_elemSymmPolyC_coeff
          (fun v ↦ B.map Complex.ofReal + ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ))
          (fun _ ↦ A.map Complex.ofReal)
          (fun r c ↦ by
            have hfun : (fun v : ℝ ↦ (B.map Complex.ofReal +
                ((v : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ)) r c) =
                fun v : ℝ ↦ (B r c : ℂ) + (v : ℂ) * Complex.I *
                  (1 : Matrix (Fin N) (Fin N) ℂ) r c := by
              funext v; simp [smul_eq_mul]
            rw [hfun]
            exact continuousOn_const.add
              ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
                continuousOn_const))
          (fun _ _ ↦ continuousOn_const) j
      have hv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hp0 : f 0 = p.coeff j := by simp [f, p]
      have hcomp : Tendsto (fun n : ℕ ↦ f ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (p.coeff j)) := by
        rw [← hp0]
        exact (hf_cont.tendsto 0).comp hv_lim
      exact hcomp
    · rw [elemSymmPolyC_eval hkN] at hz
      have hmat : B.map Complex.ofReal +
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          z • A.map Complex.ofReal =
          B.map Complex.ofReal + z • A.map Complex.ofReal +
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        abel
      rw [hmat] at hz
      exact garding_im_neg_of_im_pos hk1 hkN hA hB (by positivity) z hz
  intro z hz
  have hz1 : z.im ≤ 0 := hle0 z (by rw [elemSymmPolyC_eval hkN]; exact hz)
  have hconj : pvElemSymmC k (B.map Complex.ofReal +
      (starRingEnd ℂ z) • A.map Complex.ofReal) = 0 := by
    have hmap : (B.map Complex.ofReal + z • A.map Complex.ofReal).map (starRingEnd ℂ) =
        B.map Complex.ofReal + (starRingEnd ℂ z) • A.map Complex.ofReal := by
      ext r c; simp
    rw [← hmap, elemSymmMatrixC_conj, hz, map_zero]
  have hz2 : (starRingEnd ℂ z).im ≤ 0 := hle0 (starRingEnd ℂ z) (by
    rw [elemSymmPolyC_eval hkN]; exact hconj)
  simp only [Complex.conj_im] at hz2
  linarith

end GardingHyperbolicity

/-! ### 3. Convexity of $\Gamma_k$, Gårding–Minkowski Concavity, and Closure -/

section ConeConvexityAndConcavity

variable {N : ℕ}

/-- Every complex root of $z \mapsto S_j(B + z A)$ for $A, B \in \Gamma_k$ and $1 \le j \le k$
is a strictly negative real number. -/
theorem roots_neg_of_strictKAdmissible {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmPV k A) (hB : IsStrictKAdmPV k B) :
    ∀ z : ℂ, pvElemSymmC j (B.map Complex.ofReal + z • A.map Complex.ofReal) = 0 →
      z.im = 0 ∧ z.re < 0 := by
  have hjN : j ≤ N := hjk.trans hkN
  have hAj : IsStrictKAdmPV j A := ⟨hA.1, fun m hm1 hmj ↦ hA.2 m hm1 (hmj.trans hjk)⟩
  have hBj : IsStrictKAdmPV j B := ⟨hB.1, fun m hm1 hmj ↦ hB.2 m hm1 (hmj.trans hjk)⟩
  let Bs : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s ↦
    (1 - s) • (1 : Matrix (Fin N) (Fin N) ℝ) + s • B
  -- Substitute z = -I * w so {Re(z) < 0} corresponds to {Im(w) < 0}.
  let q : ℝ → ℂ[X] := fun s ↦
    elemSymmPolyC j ((Bs s).map Complex.ofReal) ((-Complex.I) • A.map Complex.ofReal)
  have hAll := roots_im_neg_of_homotopy hj1 q
    (fun s _ ↦ elemSymmPolyC_natDegree_le hjN _ _)
    (fun m _ ↦ continuousOn_elemSymmPolyC_coeff (fun s ↦ (Bs s).map Complex.ofReal)
      (fun _ ↦ (-Complex.I) • A.map Complex.ofReal)
      (fun r c ↦ by
        have hfun : (fun s : ℝ ↦ ((Bs s).map Complex.ofReal) r c) =
            fun s ↦ (((1 - s) * (1 : Matrix (Fin N) (Fin N) ℝ) r c + s * B r c : ℝ) : ℂ) := by
          funext s; simp [Bs]
        rw [hfun]
        exact Complex.continuous_ofReal.continuousOn.comp
          (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
            (continuousOn_id.mul continuousOn_const))
          (Set.mapsTo_univ _ _))
      (fun _ _ ↦ continuousOn_const) m)
    (fun s _ ↦ by
      rw [elemSymmPolyC_coeff_top hjN, elemSymmMatrixC_smul, elemSymmMatrixC_map_ofReal]
      exact mul_ne_zero (pow_ne_zero j (neg_ne_zero.mpr Complex.I_ne_zero))
        (Complex.ofReal_ne_zero.mpr (hAj.2 j hj1 le_rfl).ne'))
    (fun s hs x ↦ by
      rw [elemSymmPolyC_eval hjN, smul_smul]
      have hBss := strictKAdmissible_convex_one hjN hBj hs.1 hs.2
      by_cases hx : x = 0
      · subst hx
        simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero, elemSymmMatrixC_map_ofReal]
        exact Complex.ofReal_ne_zero.mpr (hBss.2 j hj1 le_rfl).ne'
      · intro h0
        have him := garding_real_roots hj1 hjN hAj hBss.1 ((x : ℂ) * (-Complex.I)) h0
        simp only [mul_neg, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, neg_eq_zero] at him
        exact hx him)
    (fun w hw ↦ by
      rw [elemSymmPolyC_eval hjN, smul_smul] at hw
      have hBs0 : Bs 0 = 1 := by simp [Bs]
      rw [hBs0] at hw
      set z : ℂ := w * (-Complex.I)
      have hzim : z.im = 0 := garding_real_roots hj1 hjN hAj Matrix.isHermitian_one z hw
      have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      have hmat : (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal +
          z • A.map Complex.ofReal =
          ((1 : Matrix (Fin N) (Fin N) ℝ) + z.re • A).map Complex.ofReal := by
        rw [hzreal]; ext r c; by_cases h : r = c <;> simp [h]
      rw [hmat, elemSymmMatrixC_map_ofReal] at hw
      have hS0 : elemSymmMatrix j ((1 : Matrix (Fin N) (Fin N) ℝ) + z.re • A) = 0 :=
        Complex.ofReal_eq_zero.mp hw
      have hzre_neg : z.re < 0 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with h0 | hpos
        · rw [← h0, zero_smul, add_zero] at hS0
          have h1 := (pv_isStrictKAdm_one hjN).2 j hj1 le_rfl
          linarith
        · have heq : (1 : Matrix (Fin N) (Fin N) ℝ) + z.re • A =
              z.re • (A + z.re⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_comm]
          rw [heq, pvElemSymm_smul] at hS0
          have hshift := (hAj.add_smul_one hjN (inv_nonneg.mpr hpos.le)).1.2 j hj1 le_rfl
          have hpos_prod := mul_pos (pow_pos hpos j) hshift
          linarith
      have hwim : w.im = z.re := by simp [z]
      rw [hwim]; exact hzre_neg)
  intro z hz
  refine ⟨garding_real_roots hj1 hjN hAj hB.1 z hz, ?_⟩
  have hw := hAll 1 ⟨zero_le_one, le_rfl⟩ (Complex.I * z) (by
    rw [elemSymmPolyC_eval hjN, smul_smul]
    have hBs1 : Bs 1 = B := by simp [Bs]
    have hIz : Complex.I * z * -Complex.I = z := by
      calc Complex.I * z * -Complex.I = -(Complex.I * Complex.I) * z := by ring
        _ = z := by simp [Complex.I_mul_I]
    rw [hBs1, hIz]; exact hz)
  simpa using hw

/-- **Convexity of $\Gamma_k$**: if $A, B \in \Gamma_k$ and $1 \le k \le N$, then
$A + B \in \Gamma_k$. -/
theorem IsStrictKAdmPV.add {k : ℕ} (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmPV k A) (hB : IsStrictKAdmPV k B) :
    IsStrictKAdmPV k (A + B) := by
  refine ⟨isHermitian_iff_transpose_eq_aux.mpr (by
    rw [Matrix.transpose_add, isHermitian_iff_transpose_eq_aux.mp hA.1,
      isHermitian_iff_transpose_eq_aux.mp hB.1]), fun j hj1 hjk ↦ ?_⟩
  have hjN : j ≤ N := hjk.trans hkN
  set p : ℂ[X] := elemSymmPolyC j (B.map Complex.ofReal) (A.map Complex.ofReal)
  have hlc_ne : p.coeff j ≠ 0 := by
    rw [elemSymmPolyC_coeff_top hjN, elemSymmMatrixC_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr (hA.2 j hj1 hjk).ne'
  have hdeg : p.natDegree = j :=
    le_antisymm (elemSymmPolyC_natDegree_le hjN _ _) (Polynomial.le_natDegree_of_ne_zero hlc_ne)
  have hpne : p ≠ 0 := fun h0 ↦ hlc_ne (by rw [h0, Polynomial.coeff_zero])
  have hsplit : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have heval1 : p.eval 1 = (elemSymmMatrix j (A + B) : ℂ) := by
    rw [elemSymmPolyC_eval hjN, one_smul, add_comm]
    have hmap : A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
      ext r c; simp
    rw [hmap, elemSymmMatrixC_map_ofReal]
  have hlc_eq : p.leadingCoeff = (elemSymmMatrix j A : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg, elemSymmPolyC_coeff_top hjN, elemSymmMatrixC_map_ofReal]
  have hprod_real : ((p.roots.map fun r ↦ X - C r).prod).eval 1 =
      ((p.roots.map fun r : ℂ ↦ (1 : ℝ) - r.re).prod : ℂ) := by
    have hof : (((p.roots.map fun r : ℂ ↦ (1 : ℝ) - r.re).prod : ℝ) : ℂ) =
        (p.roots.map fun r : ℂ ↦ (((1 : ℝ) - r.re : ℝ) : ℂ)).prod := by
      simpa [Multiset.map_map] using
        map_multiset_prod Complex.ofRealHom (p.roots.map fun r : ℂ ↦ (1 : ℝ) - r.re)
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, hof]
    congr 1
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    have hr0 : p.eval r = 0 := (Polynomial.mem_roots hpne).mp hr
    rw [elemSymmPolyC_eval hjN] at hr0
    obtain ⟨hrim, _⟩ := roots_neg_of_strictKAdmissible hj1 hjk hkN hA hB r hr0
    exact Complex.ext (by simp) (by simp [hrim])
  have hpos_prod : 0 < (p.roots.map fun r : ℂ ↦ (1 : ℝ) - r.re).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
    have hr0 : p.eval r = 0 := (Polynomial.mem_roots hpne).mp hr
    rw [elemSymmPolyC_eval hjN] at hr0
    obtain ⟨_, hrneg⟩ := roots_neg_of_strictKAdmissible hj1 hjk hkN hA hB r hr0
    linarith
  have hval : p.eval 1 =
      ((elemSymmMatrix j A * (p.roots.map fun r : ℂ ↦ (1 : ℝ) - r.re).prod : ℝ) : ℂ) := by
    conv_lhs => rw [hsplit]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hlc_eq, hprod_real, Complex.ofReal_mul]
  rw [heval1] at hval
  have hreal_eq := Complex.ofReal_injective hval
  rw [hreal_eq]
  exact mul_pos (hA.2 j hj1 hjk) hpos_prod

private lemma finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Gårding–Minkowski concavity**: for $1 \le k \le N$ and $A, B \in \Gamma_k$,
$S_k(A)^{1/k} + S_k(B)^{1/k} \le S_k(A + B)^{1/k}$. -/
theorem elemSymmMatrix_rpow_add_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmPV k A) (hB : IsStrictKAdmPV k B) :
    (elemSymmMatrix k A) ^ ((1 : ℝ) / k) + (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
      (elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) := by
  set p : ℂ[X] := elemSymmPolyC k (B.map Complex.ofReal) (A.map Complex.ofReal)
  have hlc_ne : p.coeff k ≠ 0 := by
    rw [elemSymmPolyC_coeff_top hkN, elemSymmMatrixC_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr (hA.2 k hk1 le_rfl).ne'
  have hdeg : p.natDegree = k :=
    le_antisymm (elemSymmPolyC_natDegree_le hkN _ _) (Polynomial.le_natDegree_of_ne_zero hlc_ne)
  have hpne : p ≠ 0 := fun h0 ↦ hlc_ne (by rw [h0, Polynomial.coeff_zero])
  have hsplit : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits p).eq_prod_roots
  have hlc_eq : p.leadingCoeff = (elemSymmMatrix k A : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg, elemSymmPolyC_coeff_top hkN, elemSymmMatrixC_map_ofReal]
  have hcard : p.roots.card = k := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  -- Extract the k positive numbers r_m = -z_m.re via a list indexing Fin k.
  let L : List ℂ := p.roots.toList
  have hLlen : L.length = k := by simp [L, hcard]
  let ρ : Fin k → ℝ := fun m ↦ -(L.get (m.cast hLlen.symm)).re
  have hρ_pos : ∀ m : Fin k, 0 < ρ m := fun m ↦ by
    have hmem : L.get (m.cast hLlen.symm) ∈ p.roots :=
      Multiset.mem_toList.mp (List.get_mem _ _)
    have hr0 : p.eval (L.get (m.cast hLlen.symm)) = 0 := (Polynomial.mem_roots hpne).mp hmem
    rw [elemSymmPolyC_eval hkN] at hr0
    have hneg := (roots_neg_of_strictKAdmissible hk1 le_rfl hkN hA hB _ hr0).2
    simp only [ρ]; linarith
  have hL_real : ∀ m : Fin k, L.get (m.cast hLlen.symm) = (-(ρ m) : ℂ) := fun m ↦ by
    have hmem : L.get (m.cast hLlen.symm) ∈ p.roots :=
      Multiset.mem_toList.mp (List.get_mem _ _)
    have hr0 : p.eval (L.get (m.cast hLlen.symm)) = 0 := (Polynomial.mem_roots hpne).mp hmem
    rw [elemSymmPolyC_eval hkN] at hr0
    have him := (roots_neg_of_strictKAdmissible hk1 le_rfl hkN hA hB _ hr0).1
    exact Complex.ext (by simp [ρ]) (by simpa [List.get_eq_getElem] using him)
  have hprod_eval : ∀ x : ℝ, ((p.roots.map fun r ↦ X - C r).prod).eval (x : ℂ) =
      ((∏ m : Fin k, (x + ρ m) : ℝ) : ℂ) := fun x ↦ by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    have hms : (p.roots.map ((Polynomial.eval (x : ℂ)) ∘ fun r ↦ X - C r)).prod =
        (L.map fun r ↦ (x : ℂ) - r).prod := by
      have h1 : p.roots = (L : Multiset ℂ) := (Multiset.coe_toList p.roots).symm
      rw [h1, Multiset.map_coe, Multiset.prod_coe]
      congr 1; exact List.map_congr_left fun r _ ↦ by simp
    have hlist : L.map (fun r ↦ (x : ℂ) - r) = List.ofFn (fun m : Fin k ↦ ((x + ρ m : ℝ) : ℂ)) := by
      refine List.ext_get (by simp [hLlen]) fun i hi1 hi2 ↦ ?_
      have hik : i < k := by simpa using hi2
      have hget := hL_real ⟨i, hik⟩
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
      simp only [Fin.cast_mk, List.get_eq_getElem] at hget
      rw [hget]
      push_cast; ring
    rw [hms, hlist, List.prod_ofFn]
    exact (Complex.ofReal_prod _ _).symm
  have hSB : elemSymmMatrix k B = elemSymmMatrix k A * ∏ m : Fin k, ρ m := by
    have h0 : p.eval 0 = (elemSymmMatrix k B : ℂ) := by
      rw [elemSymmPolyC_eval hkN, zero_smul, add_zero, elemSymmMatrixC_map_ofReal]
    have h1 : p.eval 0 = ((elemSymmMatrix k A * ∏ m : Fin k, ρ m : ℝ) : ℂ) := by
      conv_lhs => rw [hsplit]
      have hpe := hprod_eval 0
      simp only [Complex.ofReal_zero, zero_add] at hpe
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hlc_eq, hpe, Complex.ofReal_mul]
    exact Complex.ofReal_injective (h0.symm.trans h1)
  have hSAB : elemSymmMatrix k (A + B) = elemSymmMatrix k A * ∏ m : Fin k, (1 + ρ m) := by
    have h0 : p.eval 1 = (elemSymmMatrix k (A + B) : ℂ) := by
      rw [elemSymmPolyC_eval hkN, one_smul, add_comm]
      have hmap : A.map Complex.ofReal + B.map Complex.ofReal = (A + B).map Complex.ofReal := by
        ext r c; simp
      rw [hmap, elemSymmMatrixC_map_ofReal]
    have h1 : p.eval 1 = ((elemSymmMatrix k A * ∏ m : Fin k, (1 + ρ m) : ℝ) : ℂ) := by
      conv_lhs => rw [hsplit]
      have hpe := hprod_eval 1
      simp only [Complex.ofReal_one] at hpe
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hlc_eq, hpe, Complex.ofReal_mul]
    exact Complex.ofReal_injective (h0.symm.trans h1)
  have hSA_pos : 0 < elemSymmMatrix k A := hA.2 k hk1 le_rfl
  have hSB_pos : 0 < elemSymmMatrix k B := hB.2 k hk1 le_rfl
  have hSAB_pos : 0 < elemSymmMatrix k (A + B) := (hA.add hkN hB).2 k hk1 le_rfl
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hw_sum : ∑ _m : Fin k, ((1 : ℝ) / k) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk_pos.ne']
  have hAM1 : (∏ m : Fin k, (1 / (1 + ρ m)) ^ ((1 : ℝ) / k)) ≤
      ∑ m : Fin k, ((1 : ℝ) / k) * (1 / (1 + ρ m)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / k)
      (fun m ↦ 1 / (1 + ρ m)) (fun _ _ ↦ by positivity) hw_sum
      (fun m _ ↦ div_nonneg zero_le_one (by linarith [hρ_pos m]))
  have hAM2 : (∏ m : Fin k, (ρ m / (1 + ρ m)) ^ ((1 : ℝ) / k)) ≤
      ∑ m : Fin k, ((1 : ℝ) / k) * (ρ m / (1 + ρ m)) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / k)
      (fun m ↦ ρ m / (1 + ρ m)) (fun _ _ ↦ by positivity) hw_sum
      (fun m _ ↦ div_nonneg (hρ_pos m).le (by linarith [hρ_pos m]))
  have hprod1 : ∏ m : Fin k, (1 / (1 + ρ m)) ^ ((1 : ℝ) / k) =
      (elemSymmMatrix k A / elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) := by
    rw [← finset_prod_rpow_aux _ _ _ (fun m _ ↦ div_nonneg zero_le_one (by linarith [hρ_pos m]))]
    congr 1
    rw [hSAB, Finset.prod_div_distrib, Finset.prod_const_one,
      div_mul_eq_div_div, div_self hSA_pos.ne']
  have hprod2 : ∏ m : Fin k, (ρ m / (1 + ρ m)) ^ ((1 : ℝ) / k) =
      (elemSymmMatrix k B / elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) := by
    rw [← finset_prod_rpow_aux _ _ _ (fun m _ ↦ div_nonneg (hρ_pos m).le (by linarith [hρ_pos m]))]
    congr 1
    rw [hSB, hSAB, Finset.prod_div_distrib, mul_div_mul_left _ _ hSA_pos.ne']
  have hsum_eq : (∑ m : Fin k, ((1 : ℝ) / k) * (1 / (1 + ρ m))) +
      (∑ m : Fin k, ((1 : ℝ) / k) * (ρ m / (1 + ρ m))) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ m : Fin k,
        ((1 : ℝ) / k) * (1 / (1 + ρ m)) + ((1 : ℝ) / k) * (ρ m / (1 + ρ m)) = (1 : ℝ) / k := by
      intro m
      have hne : 1 + ρ m ≠ 0 := by linarith [hρ_pos m]
      field_simp [hne]
    simp_rw [hterm]
    exact hw_sum
  have hle1 : (elemSymmMatrix k A / elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) +
      (elemSymmMatrix k B / elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) ≤ 1 := by
    linarith [hAM1, hAM2, hprod1, hprod2, hsum_eq]
  rw [Real.div_rpow hSA_pos.le hSAB_pos.le, Real.div_rpow hSB_pos.le hSAB_pos.le,
    ← add_div, div_le_one (Real.rpow_pos_of_pos hSAB_pos _)] at hle1
  exact hle1

private lemma add_pow_ge_pow_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk1 : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  rw [add_pow]
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hne : (0 : ℕ) ≠ k := by omega
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc a ^ k + b ^ k
      = ∑ m ∈ ({0, k} : Finset ℕ), a ^ m * b ^ (k - m) * (Nat.choose k m : ℝ) := by
        rw [Finset.sum_pair hne]; simp [add_comm]
    _ ≤ ∑ m ∈ Finset.range (k + 1), a ^ m * b ^ (k - m) * (Nat.choose k m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
          mul_nonneg (mul_nonneg (pow_nonneg ha m) (pow_nonneg hb _)) (Nat.cast_nonneg _)

/-- **Superadditivity of $S_k$ on $\Gamma_k$**: $S_k(A) + S_k(B) \le S_k(A + B)$. -/
theorem elemSymmMatrix_add_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsStrictKAdmPV k A) (hB : IsStrictKAdmPV k B) :
    elemSymmMatrix k A + elemSymmMatrix k B ≤ elemSymmMatrix k (A + B) := by
  have hSA := (hA.2 k hk1 le_rfl).le
  have hSB := (hB.2 k hk1 le_rfl).le
  have hSAB := ((hA.add hkN hB).2 k hk1 le_rfl).le
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := elemSymmMatrix_rpow_add_ge hk1 hkN hA hB
  have hpow := pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg hSA _) (Real.rpow_nonneg hSB _)) h1 k
  have h2 := add_pow_ge_pow_add_pow (Real.rpow_nonneg hSA ((1 : ℝ) / k))
    (Real.rpow_nonneg hSB ((1 : ℝ) / k)) hk1
  have hrpow_k : ∀ x : ℝ, 0 ≤ x → (x ^ ((1 : ℝ) / k)) ^ k = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk_ne, Real.rpow_one]
  rw [hrpow_k _ hSA, hrpow_k _ hSB] at h2
  rw [hrpow_k _ hSAB] at hpow
  exact h2.trans hpow

/-- Closure of $\overline{\Gamma}_k$ under addition. -/
theorem IsKAdmissibleMatrix.addPV {k : ℕ} (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    IsKAdmissibleMatrix k (A + B) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  have hB' := (isKAdmissibleMatrix_iff k B).mp hB
  refine (isKAdmissibleMatrix_iff k (A + B)).mpr ⟨isHermitian_iff_transpose_eq_aux.mpr (by
    rw [Matrix.transpose_add, isHermitian_iff_transpose_eq_aux.mp hA'.1,
      isHermitian_iff_transpose_eq_aux.mp hB'.1]), fun j hj1 hjk ↦ ?_⟩
  have hlim : Tendsto
      (fun t : ℝ ↦ elemSymmMatrix j ((A + t • 1) + (B + t • 1)))
      (𝓝[>] 0) (𝓝 (elemSymmMatrix j (A + B))) := by
    have hmat : Tendsto (fun t : ℝ ↦ (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) + (B + t • 1))
        (𝓝[>] 0) (𝓝 (A + B)) := by
      have hc : Continuous (fun t : ℝ ↦ (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) + (B + t • 1)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).add
          (continuous_const.add (continuous_id.smul continuous_const))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((cont_pvElemSymm j).tendsto (A + B)).comp hmat
  have hge0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ elemSymmMatrix j ((A + t • 1) + (B + t • 1)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (((hA.add_smul_one hkN ht).add hkN (hB.add_smul_one hkN ht)).2 j hj1 hjk).le
  exact ge_of_tendsto hlim hge0

/-- Closure of $\overline{\Gamma}_k$ under nonnegative scalar multiplication. -/
theorem IsKAdmissibleMatrix.smulPV {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) {c : ℝ} (hc : 0 ≤ c) :
    IsKAdmissibleMatrix k (c • A) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine (isKAdmissibleMatrix_iff k (c • A)).mpr ⟨isHermitian_iff_transpose_eq_aux.mpr (by
    rw [Matrix.transpose_smul, isHermitian_iff_transpose_eq_aux.mp hA'.1]), fun j hj1 hjk ↦ ?_⟩
  rw [pvElemSymm_smul]
  exact mul_nonneg (pow_nonneg hc j) (hA'.2 j hj1 hjk)

/-- Zero matrix lies in $\overline{\Gamma}_k$. -/
theorem isKAdmissibleMatrix_zero (k : ℕ) :
    IsKAdmissibleMatrix k (0 : Matrix (Fin N) (Fin N) ℝ) := by
  refine (isKAdmissibleMatrix_iff k 0).mpr ⟨Matrix.isHermitian_zero, fun j hj1 _ ↦ ?_⟩
  have h0 : (0 : Matrix (Fin N) (Fin N) ℝ) = (0 : ℝ) • (0 : Matrix (Fin N) (Fin N) ℝ) := by simp
  rw [h0, pvElemSymm_smul, zero_pow (by omega), zero_mul]

/-- Every positive semidefinite matrix lies in $\overline{\Gamma}_k$. -/
theorem Matrix.PosSemidef.isKAdmissibleMatrix {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) : IsKAdmissibleMatrix k A := by
  refine (isKAdmissibleMatrix_iff k A).mpr ⟨hA.isHermitian, fun j _ _ ↦ ?_⟩
  rw [elemSymmMatrix_eq_esymm_eigenvalues_pub hA.isHermitian j]
  exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun i _ ↦ hA.eigenvalues_nonneg i

/-- Convexity of the closed Gårding cone $\overline{\Gamma}_k$. -/
theorem convex_isKAdmissibleMatrix {k : ℕ} (hkN : k ≤ N) :
    Convex ℝ {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A} := by
  intro A hA B hB a b ha hb _
  exact (hA.smulPV ha).addPV hkN (hB.smulPV hb)

/-- Closedness of $\overline{\Gamma}_k$. -/
theorem isClosed_isKAdmissibleMatrix (k : ℕ) :
    IsClosed {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A} := by
  have heq : {A : Matrix (Fin N) (Fin N) ℝ | IsKAdmissibleMatrix k A} =
      {A : Matrix (Fin N) (Fin N) ℝ | Aᵀ = A} ∩
        ⋂ j ∈ Finset.Icc 1 k, {A : Matrix (Fin N) (Fin N) ℝ | 0 ≤ elemSymmMatrix j A} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc,
      isKAdmissibleMatrix_iff, isHermitian_iff_transpose_eq_aux]
    tauto
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_biInter fun j _ ↦
    isClosed_le continuous_const (cont_pvElemSymm j))
  have htr : Continuous
      (Matrix.transpose : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp (continuous_apply j)
  exact isClosed_eq htr continuous_id

/-- **Gårding–Minkowski concavity on $\overline{\Gamma}_k$**:
$S_k(A)^{1/k} + S_k(B)^{1/k} \le S_k(A + B)^{1/k}$ for all $A, B \in \overline{\Gamma}_k$. -/
theorem elemSymmMatrix_rpow_add_ge_of_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    (elemSymmMatrix k A) ^ ((1 : ℝ) / k) + (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
      (elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k) := by
  have hcont_rpow : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / k)) :=
    Real.continuous_rpow_const (by positivity)
  have htend : ∀ M : Matrix (Fin N) (Fin N) ℝ,
      Tendsto (fun t : ℝ ↦ M + t • (1 : Matrix (Fin N) (Fin N) ℝ)) (𝓝[>] 0) (𝓝 M) := fun M ↦ by
    have hc : Continuous (fun t : ℝ ↦ M + t • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL : Tendsto
      (fun t : ℝ ↦ (elemSymmMatrix k (A + t • 1)) ^ ((1 : ℝ) / k) +
        (elemSymmMatrix k (B + t • 1)) ^ ((1 : ℝ) / k))
      (𝓝[>] 0)
      (𝓝 ((elemSymmMatrix k A) ^ ((1 : ℝ) / k) + (elemSymmMatrix k B) ^ ((1 : ℝ) / k))) :=
    ((hcont_rpow.tendsto _).comp (((cont_pvElemSymm k).tendsto A).comp (htend A))).add
      ((hcont_rpow.tendsto _).comp (((cont_pvElemSymm k).tendsto B).comp (htend B)))
  have hR : Tendsto
      (fun t : ℝ ↦ (elemSymmMatrix k ((A + t • 1) + (B + t • 1))) ^ ((1 : ℝ) / k))
      (𝓝[>] 0) (𝓝 ((elemSymmMatrix k (A + B)) ^ ((1 : ℝ) / k))) :=
    (hcont_rpow.tendsto _).comp (((cont_pvElemSymm k).tendsto (A + B)).comp
      ((htend A).add (htend B)))
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (elemSymmMatrix k (A + t • 1)) ^ ((1 : ℝ) / k) +
        (elemSymmMatrix k (B + t • 1)) ^ ((1 : ℝ) / k) ≤
        (elemSymmMatrix k ((A + t • 1) + (B + t • 1))) ^ ((1 : ℝ) / k) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact elemSymmMatrix_rpow_add_ge hk1 hkN (hA.add_smul_one hkN ht) (hB.add_smul_one hkN ht)
  exact le_of_tendsto_of_tendsto hL hR hle

/-- **Superadditivity of $S_k$ on $\overline{\Gamma}_k$**:
$S_k(A) + S_k(B) \le S_k(A + B)$ for $A, B \in \overline{\Gamma}_k$. -/
theorem elemSymmMatrix_add_ge_of_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix k A + elemSymmMatrix k B ≤ elemSymmMatrix k (A + B) := by
  have hSA := ((isKAdmissibleMatrix_iff k A).mp hA).2 k hk1 le_rfl
  have hSB := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  have hSAB := ((isKAdmissibleMatrix_iff k (A + B)).mp (hA.addPV hkN hB)).2 k hk1 le_rfl
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := elemSymmMatrix_rpow_add_ge_of_isKAdmissible hk1 hkN hA hB
  have hpow := pow_le_pow_left₀ (add_nonneg (Real.rpow_nonneg hSA _) (Real.rpow_nonneg hSB _)) h1 k
  have h2 := add_pow_ge_pow_add_pow (Real.rpow_nonneg hSA ((1 : ℝ) / k))
    (Real.rpow_nonneg hSB ((1 : ℝ) / k)) hk1
  have hrpow_k : ∀ x : ℝ, 0 ≤ x → (x ^ ((1 : ℝ) / k)) ^ k = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk_ne, Real.rpow_one]
  rw [hrpow_k _ hSA, hrpow_k _ hSB] at h2
  rw [hrpow_k _ hSAB] at hpow
  exact h2.trans hpow

/-- Concavity of $S_k^{1/k}$ on $\overline{\Gamma}_k$ for convex combinations. -/
theorem elemSymmMatrix_rpow_convex_comb {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * (elemSymmMatrix k A) ^ ((1 : ℝ) / k) +
        θ * (elemSymmMatrix k B) ^ ((1 : ℝ) / k) ≤
      (elemSymmMatrix k ((1 - θ) • A + θ • B)) ^ ((1 : ℝ) / k) := by
  have hSA := ((isKAdmissibleMatrix_iff k A).mp hA).2 k hk1 le_rfl
  have hSB := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : ∀ {c : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}, 0 ≤ c → 0 ≤ elemSymmMatrix k M →
      (elemSymmMatrix k (c • M)) ^ ((1 : ℝ) / k) = c * (elemSymmMatrix k M) ^ ((1 : ℝ) / k) := by
    intro c M hc hM
    rw [pvElemSymm_smul, Real.mul_rpow (pow_nonneg hc k) hM, ← Real.rpow_natCast,
      ← Real.rpow_mul hc, mul_one_div_cancel hk_ne, Real.rpow_one]
  have hle := elemSymmMatrix_rpow_add_ge_of_isKAdmissible hk1 hkN
    (hA.smulPV (by linarith : 0 ≤ 1 - θ)) (hB.smulPV hθ0)
  rw [hscale (by linarith) hSA, hscale hθ0 hSB] at hle
  exact hle

end ConeConvexityAndConcavity

end TauCeti.PDE
