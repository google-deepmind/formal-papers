/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Matrix Pencils, Block Companions, Matrix Analyticity, Puiseux Bridges, and Complementary Bases

Algebraic and analytic infrastructure for matrix pencils, block-companion reductions, entrywise
matrix analyticity and `IsBigO`, Puiseux fractional-power `IsBigO` / `HasSum` bridges along
`𝓝[>] (0 : ℝ)`, and Bézout spectral projectors with complementary invariant-subspace splittings.

## Main declarations

* `Matrix.pencilCharPoly`, `Matrix.pencilCharPoly_def`, `Matrix.eval_pencilCharPoly`,
  `Matrix.pencilCharPoly_one`, `Matrix.natDegree_pencilCharPoly_le`,
  `Matrix.pencilCharPoly_fromBlocks_zero`, `Matrix.pencilCharPoly_mul_left_right`,
  `Matrix.pencilCharPoly_eq_C_of_isNilpotent`: pencil characteristic polynomial API and unit
  invariance for nilpotent pencils.
* `Matrix.cyclicBlockCompanion`, `Matrix.cyclicBlockCompanion_def`,
  `Matrix.cyclicBlockCompanion_apply`, `Matrix.charpoly_cyclicBlockCompanion`: `ρ`-stage cyclic
  block companion matrices and their characteristic polynomial identity
  `(cyclicBlockCompanion ρ S).charpoly = S.charpoly.comp (Polynomial.X ^ ρ)`.
* `Matrix.analyticAt_iff`, `Matrix.analyticAt_fun_mul`, `Matrix.analyticAt_fromBlocks`,
  `Matrix.analyticAt_fun_det`, `Matrix.analyticAt_charpoly_coeff`, `Matrix.analyticAt_adjugate`,
  `Matrix.analyticAt_nonsing_inv`, `Matrix.isBigO_iff_entrywise`: matrix analyticity and
  entrywise `IsBigO` under `Matrix.Norms.Elementwise`.
* `Complex.tendsto_rpow_inv_nhdsGT`, `Complex.isBigO_rpow_inv_of_isBigO_pow`,
  `Complex.analyticAt_rpow_isBigO_pow`, `Complex.analyticAt_rpow_sub_const_isBigO`,
  `Complex.analyticAt_rpow_sub_linear_isBigO`, `Complex.analyticAt_rpow_hasSum`,
  `Complex.analyticAt_rpow_sub_linear_hasSum`: Puiseux `t ^ (1 / ρ)` `IsBigO` and `HasSum` bridges.
* `Matrix.spectralProjectorOfIsCoprime`, `Matrix.spectralProjectorOfIsCoprime_def`,
  `Matrix.spectralProjectorOfIsCoprime_eq_of_bezout`, `Matrix.commute_spectralProjectorOfIsCoprime`,
  `Matrix.spectralProjectorOfIsCoprime_mul_self`, `Matrix.spectralProjectorOfIsCoprime_mul_eq_self`,
  `Matrix.dvd_charpoly_of_mul_eq_mul_of_rank_eq_card`,
  `Matrix.exists_complementary_invariantBasis_of_isCoprime`: Bézout spectral projectors and
  complementary invariant-basis decompositions.

## References

* Hongguo Xu, *Invariant subspace perturbation of a matrix with Jordan blocks*, arXiv:2311.12219
  (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Matrix

/-! ### 1. Pencil characteristic polynomials and block companion matrices -/

section PencilCharPoly

variable {m m₁ m₂ R : Type*} [Fintype m] [Fintype m₁] [Fintype m₂]
  [DecidableEq m] [DecidableEq m₁] [DecidableEq m₂] [CommRing R]

/-- The **pencil characteristic polynomial** `det (X • U - V)` of `(U, V)` over `R`. -/
@[expose] noncomputable def pencilCharPoly (U V : Matrix m m R) : R[X] :=
  ((Polynomial.X : R[X]) • U.map Polynomial.C - V.map Polynomial.C).det

/-- Definitional unfolding of `Matrix.pencilCharPoly`. -/
theorem pencilCharPoly_def (U V : Matrix m m R) :
    pencilCharPoly U V = ((Polynomial.X : R[X]) • U.map Polynomial.C - V.map Polynomial.C).det :=
  rfl

/-- Evaluating `Matrix.pencilCharPoly U V` at `μ` yields `(μ • U - V).det`. -/
@[simp, grind =]
theorem eval_pencilCharPoly (U V : Matrix m m R) (μ : R) :
    (pencilCharPoly U V).eval μ = (μ • U - V).det := by
  rw [pencilCharPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Taking `U = 1` recovers the standard characteristic polynomial `V.charpoly`. -/
@[simp, grind =]
theorem pencilCharPoly_one (V : Matrix m m R) : pencilCharPoly 1 V = V.charpoly := by
  rw [pencilCharPoly_def, Matrix.charpoly, Matrix.charmatrix]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- The degree of `Matrix.pencilCharPoly U V` is at most `Fintype.card m`. -/
theorem natDegree_pencilCharPoly_le (U V : Matrix m m R) :
    (pencilCharPoly U V).natDegree ≤ Fintype.card m := by
  rw [pencilCharPoly_def, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  dsimp only [Function.comp_def]; rw [Units.smul_def, zsmul_eq_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [show (((Equiv.Perm.sign σ : ℤ) : R[X])).natDegree = 0 by simp, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset m),
      (((Polynomial.X : R[X]) • U.map Polynomial.C - V.map Polynomial.C) (σ i) i).natDegree ≤
        1 := fun i _ ↦ by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : R[X]))
      (q := Polynomial.C (U (σ i) i))
    have h2 : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
    rw [Polynomial.natDegree_C, add_zero] at h1
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (h1.trans h2) (by simp))
  exact (Finset.sum_le_sum hterm).trans (by simp)

/-- Multiplicativity of `Matrix.pencilCharPoly` on block upper-triangular matrix pencils. -/
@[simp, grind =]
theorem pencilCharPoly_fromBlocks_zero (U₁₁ : Matrix m₁ m₁ R) (U₁₂ : Matrix m₁ m₂ R)
    (U₂₂ : Matrix m₂ m₂ R) (V₁₁ : Matrix m₁ m₁ R) (V₁₂ : Matrix m₁ m₂ R) (V₂₂ : Matrix m₂ m₂ R) :
    pencilCharPoly (fromBlocks U₁₁ U₁₂ 0 U₂₂) (fromBlocks V₁₁ V₁₂ 0 V₂₂) =
      pencilCharPoly U₁₁ V₁₁ * pencilCharPoly U₂₂ V₂₂ := by
  rw [pencilCharPoly_def, pencilCharPoly_def, pencilCharPoly_def,
    show (Polynomial.X : R[X]) • (fromBlocks U₁₁ U₁₂ 0 U₂₂).map Polynomial.C -
        (fromBlocks V₁₁ V₁₂ 0 V₂₂).map Polynomial.C =
      fromBlocks ((Polynomial.X : R[X]) • U₁₁.map Polynomial.C - V₁₁.map Polynomial.C)
        ((Polynomial.X : R[X]) • U₁₂.map Polynomial.C - V₁₂.map Polynomial.C) 0
        ((Polynomial.X : R[X]) • U₂₂.map Polynomial.C - V₂₂.map Polynomial.C) from by
      ext (i | i) (j | j) <;> simp, det_fromBlocks_zero₂₁]

/-- Left and right square multiplication scales `Matrix.pencilCharPoly` by `P.det * Q.det`. -/
theorem pencilCharPoly_mul_left_right (P U V Q : Matrix m m R) :
    pencilCharPoly (P * U * Q) (P * V * Q) =
      Polynomial.C (P.det * Q.det) * pencilCharPoly U V := by
  have hmap (X : Matrix m m R) : (X.map Polynomial.C).det = Polynomial.C X.det := by
    change ((Polynomial.C : R →+* R[X]).mapMatrix X).det = _; rw [← RingHom.map_det]
  rw [pencilCharPoly_def, show (Polynomial.X : R[X]) • (P * U * Q).map Polynomial.C -
      (P * V * Q).map Polynomial.C = P.map Polynomial.C *
      ((Polynomial.X : R[X]) • U.map Polynomial.C - V.map Polynomial.C) * Q.map Polynomial.C from by
    simp only [Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc], det_mul, det_mul, hmap P, hmap Q, Polynomial.C_mul, ← pencilCharPoly_def]
  ring

/-- Over an integral domain, if `V` is invertible and `V⁻¹ * U` is nilpotent, then
`pencilCharPoly U V = Polynomial.C (-V).det`. -/
theorem pencilCharPoly_eq_C_of_isNilpotent [IsDomain R] {U V : Matrix m m R}
    (hV : IsUnit V) (hN : IsNilpotent (V⁻¹ * U)) :
    pencilCharPoly U V = Polynomial.C (-V).det := by
  have hVV : V * V⁻¹ = 1 := mul_nonsing_inv V ((isUnit_iff_isUnit_det V).mp hV)
  let N : Matrix m m R[X] := (Polynomial.X : R[X]) • (V⁻¹ * U).map Polynomial.C
  obtain ⟨k, hk⟩ := hN
  have hNk : N ^ k = 0 := by
    change ((Polynomial.X : R[X]) • (Polynomial.C : R →+* R[X]).mapMatrix (V⁻¹ * U)) ^ k = 0
    rw [smul_pow, ← map_pow, hk, map_zero, smul_zero]
  have hunitN : IsUnit (1 - N) := ⟨⟨1 - N, ∑ i ∈ Finset.range k, N ^ i, by
    rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ (pow_succ' N i).symm,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i ↦ N ^ i) k, pow_zero, hNk, sub_zero],
    by rw [mul_sub, mul_one, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ (pow_succ N i).symm,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i ↦ N ^ i) k, pow_zero, hNk,
      sub_zero]⟩, rfl⟩
  have hdet1 : (1 - N).det = 1 := by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit ((isUnit_iff_isUnit_det _).mp hunitN)
    have heval0 : (1 - N).det.eval 0 = 1 := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det,
        show (Polynomial.evalRingHom (0 : R)).mapMatrix (1 - N) = 1 from by
          ext i j; by_cases hij : i = j <;> simp [N, hij, Matrix.one_apply], det_one]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_zero_eq_eval_zero, heval0,
      Polynomial.C_1]
  have hfac : (-V.map Polynomial.C) * (1 - N) =
      (Polynomial.X : R[X]) • U.map Polynomial.C - V.map Polynomial.C := by
    rw [neg_mul, mul_sub, mul_one, neg_sub]
    simp only [N, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [pencilCharPoly_def, ← hfac, det_mul, hdet1, mul_one,
    show -(V.map Polynomial.C) = (-V).map Polynomial.C from by ext i j; simp]
  change ((Polynomial.C : R →+* R[X]).mapMatrix (-V)).det = _; rw [← RingHom.map_det]

end PencilCharPoly

section BlockCompanion

variable {m R : Type*} [DecidableEq m]

/-- The **`ρ`-stage cyclic block companion matrix** associated to `S : Matrix m m R`. -/
@[expose] def cyclicBlockCompanion [Zero R] [One R] (ρ : ℕ) (S : Matrix m m R) :
    Matrix (Fin ρ × m) (Fin ρ × m) R :=
  Matrix.of fun l l' ↦
    if (l.1 : ℕ) + 1 = (l'.1 : ℕ) then (1 : Matrix m m R) l.2 l'.2
    else if (l.1 : ℕ) + 1 = ρ ∧ (l'.1 : ℕ) = 0 then S l.2 l'.2 else 0

/-- Definitional unfolding of `Matrix.cyclicBlockCompanion`. -/
theorem cyclicBlockCompanion_def [Zero R] [One R] (ρ : ℕ) (S : Matrix m m R) :
    cyclicBlockCompanion ρ S = Matrix.of fun l l' ↦
      if (l.1 : ℕ) + 1 = (l'.1 : ℕ) then (1 : Matrix m m R) l.2 l'.2
      else if (l.1 : ℕ) + 1 = ρ ∧ (l'.1 : ℕ) = 0 then S l.2 l'.2 else 0 := rfl

/-- Entrywise formula for `Matrix.cyclicBlockCompanion`. -/
@[simp, grind =]
theorem cyclicBlockCompanion_apply [Zero R] [One R] (ρ : ℕ) (S : Matrix m m R)
    (l l' : Fin ρ × m) :
    cyclicBlockCompanion ρ S l l' =
      if (l.1 : ℕ) + 1 = (l'.1 : ℕ) then (1 : Matrix m m R) l.2 l'.2
      else if (l.1 : ℕ) + 1 = ρ ∧ (l'.1 : ℕ) = 0 then S l.2 l'.2 else 0 := rfl

/-- **Characteristic polynomial of a `ρ`-stage cyclic block companion matrix**:
`(cyclicBlockCompanion ρ S).charpoly = S.charpoly.comp (Polynomial.X ^ ρ)`. -/
theorem charpoly_cyclicBlockCompanion [Fintype m] [CommRing R] (ρ : ℕ) [NeZero ρ]
    (S : Matrix m m R) :
    (cyclicBlockCompanion ρ S).charpoly = S.charpoly.comp (Polynomial.X ^ ρ) := by
  by_cases hm : IsEmpty m
  · simp [Matrix.charpoly, Matrix.det_isEmpty]
  obtain ⟨m₀⟩ := not_isEmpty_iff.mp hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ρ)
  let A := (cyclicBlockCompanion (k + 1) S).charmatrix
  let U : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) R[X] := Matrix.of fun x y ↦
    if x.2 = y.2 then if x.1 = y.1 then 1
      else if (y.1 : ℕ) = 0 then (Polynomial.X : R[X]) ^ (x.1 : ℕ) else 0 else 0
  have hU_bt : U.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hlt; have hab : (a : ℕ) < (b : ℕ) := OrderDual.toDual_lt_toDual.mp hlt
    simp [U, show a ≠ b from fun h ↦ hab.ne (congrArg Fin.val h),
      show b ≠ 0 from fun h ↦ by subst h; simp at hab]
  have hU_det : U.det = 1 := by
    rw [hU_bt.det]; refine Finset.prod_eq_one fun d _ ↦ ?_
    rw [show U.toSquareBlock (OrderDual.toDual ∘ Prod.fst) d = 1 from by
      ext ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩; have hab : a = b := ha.trans hb.symm; subst hab
      by_cases hij : i = j <;> simp [U, Matrix.one_apply, hij], det_one]
  have hA_eq (a c : Fin (k + 1)) (i j : m) :
      A (a, i) (c, j) = (if i = j then (if a = c then (Polynomial.X : R[X]) else 0) -
          (if (a : ℕ) + 1 = (c : ℕ) then 1 else 0) else 0) -
        (if (a : ℕ) = k ∧ (c : ℕ) = 0 then Polynomial.C (S i j) else 0) := by
    have hbc_R : cyclicBlockCompanion (k + 1) S (a, i) (c, j) =
        (if i = j then (if (a : ℕ) + 1 = (c : ℕ) then 1 else 0) else 0) +
          (if (a : ℕ) = k ∧ (c : ℕ) = 0 then S i j else 0) := by
      rw [cyclicBlockCompanion_apply]; split_ifs with h1 h2 hij <;> simp_all [Matrix.one_apply]
    change Matrix.scalar (Fin (k + 1) × m) Polynomial.X (a, i) (c, j) -
        Polynomial.C.mapMatrix (cyclicBlockCompanion (k + 1) S) (a, i) (c, j) = _
    rw [show Matrix.scalar (Fin (k + 1) × m) (Polynomial.X : R[X]) (a, i) (c, j) =
        if a = c ∧ i = j then Polynomial.X else 0 from by
      by_cases hac : a = c <;> by_cases hij : i = j <;> simp [hac, hij],
      show Polynomial.C.mapMatrix (cyclicBlockCompanion (k + 1) S) (a, i) (c, j) =
        (if i = j then (if (a : ℕ) + 1 = (c : ℕ) then 1 else 0) else 0) +
          (if (a : ℕ) = k ∧ (c : ℕ) = 0 then Polynomial.C (S i j) else 0) from by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, hbc_R, map_add]
        congr 1; exacts [by split_ifs <;> simp, by split_ifs <;> simp]]
    by_cases hac : a = c <;> by_cases hij : i = j <;> simp [hac, hij]; ring
  have hAU_mul (a b : Fin (k + 1)) (i j : m) :
      (A * U) (a, i) (b, j) = if (b : ℕ) = 0 then if (a : ℕ) = k then
        (if i = j then (Polynomial.X : R[X]) ^ (k + 1) else 0) - Polynomial.C (S i j) else 0
        else A (a, i) (b, j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hb0 : (b : ℕ) = 0
    · have hb' : b = 0 := Fin.ext hb0; subst hb'; simp only [Fin.val_zero, ↓reduceIte]
      have hcol (c : Fin (k + 1)) : (∑ r : m, A (a, i) (c, r) * U (c, r) (0, j)) =
          A (a, i) (c, j) * (Polynomial.X : R[X]) ^ (c : ℕ) := by
        rw [Finset.sum_eq_single j]
        exacts [by by_cases hc0 : c = 0 <;> simp [U, hc0], fun r _ hrj ↦ by simp [U, hrj], by simp]
      simp_rw [hcol, hA_eq, sub_mul, Finset.sum_sub_distrib]
      have hsum1 : ∑ c : Fin (k + 1), (if i = j then (if a = c then (Polynomial.X : R[X]) else 0) -
          (if (a : ℕ) + 1 = (c : ℕ) then 1 else 0) else 0) * (Polynomial.X : R[X]) ^ (c : ℕ) =
          if (a : ℕ) = k then (if i = j then (Polynomial.X : R[X]) ^ (k + 1) else 0) else 0 := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
          rw [show ∑ c : Fin (k + 1), (if a = c then (Polynomial.X : R[X]) else 0) *
              (Polynomial.X : R[X]) ^ (c : ℕ) = (Polynomial.X : R[X]) ^ ((a : ℕ) + 1) from by
            rw [Finset.sum_eq_single a]
            exacts [by simp [pow_succ'], fun c _ hca ↦ by simp [hca.symm], by simp],
            show ∑ c : Fin (k + 1), (if (a : ℕ) + 1 = (c : ℕ) then (1 : R[X]) else 0) *
              (Polynomial.X : R[X]) ^ (c : ℕ) =
              if (a : ℕ) = k then 0 else (Polynomial.X : R[X]) ^ ((a : ℕ) + 1) from by
            by_cases hak : (a : ℕ) = k
            · simp only [hak, ↓reduceIte, ite_mul, one_mul, zero_mul]
              exact Finset.sum_eq_zero fun c _ ↦ by simp [Nat.ne_of_gt c.isLt]
            · simp only [hak, ↓reduceIte]; let asucc : Fin (k + 1) := ⟨(a : ℕ) + 1, by omega⟩
              rw [Finset.sum_eq_single asucc]
              exacts [by simp [asucc], fun c _ hcas ↦ by
                simp [show (a : ℕ) + 1 ≠ (c : ℕ) from fun h ↦ hcas (Fin.ext h.symm)], by simp]]
          by_cases hak : (a : ℕ) = k <;> simp [hak]
        · simp [hij]
      rw [hsum1, show ∑ c : Fin (k + 1), (if (a : ℕ) = k ∧ (c : ℕ) = 0 then Polynomial.C (S i j)
            else 0) * (Polynomial.X : R[X]) ^ (c : ℕ) =
          if (a : ℕ) = k then Polynomial.C (S i j) else 0 from by
        rw [Finset.sum_eq_single 0]
        exacts [by simp, fun c _ hc0 ↦ by simp [show (c : ℕ) ≠ 0 from fun h ↦ hc0 (Fin.ext h)],
          by simp]]
      by_cases hak : (a : ℕ) = k <;> simp [hak]
    · simp only [hb0, ↓reduceIte]; have hb0' : b ≠ 0 := fun h ↦ hb0 (congrArg Fin.val h)
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single j]
        exacts [by simp [U], fun r _ hrj ↦ by simp [U, hrj], by simp]
      exacts [fun c _ hcb ↦ Finset.sum_eq_zero fun r _ ↦ by simp [U, hcb, hb0'], by simp]
  let cyc := finRotate (k + 1)
  let σ : Equiv.Perm (Fin (k + 1) × m) := Equiv.prodCongr cyc (Equiv.refl m)
  have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (k * Fintype.card m) := by
    rw [show σ = Equiv.prodCongrLeft (fun _ : m ↦ cyc) from by ext ⟨a, i⟩ <;> rfl,
      Equiv.Perm.sign_prodCongrLeft, sign_finRotate]; simp [pow_mul]
  have hAU_bt : ((A * U).submatrix id σ).BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hlt; have hab : (a : ℕ) < (b : ℕ) := OrderDual.toDual_lt_toDual.mp hlt
    simp only [Matrix.submatrix_apply, id_eq, show σ (b, j) = (cyc b, j) from rfl, hAU_mul]
    by_cases hcb0 : (cyc b : ℕ) = 0
    · have hbk : (b : ℕ) = k := by
        by_contra hbk
        have hcb_val : (cyc b : ℕ) = (b : ℕ) + 1 :=
          coe_finRotate_of_ne_last (fun h ↦ hbk (by rw [h, Fin.val_last]))
        omega
      simp [hcb0, show (a : ℕ) ≠ k by omega]
    · simp only [hcb0, ↓reduceIte]
      have hcb_val : (cyc b : ℕ) = (b : ℕ) + 1 :=
        coe_finRotate_of_ne_last (fun h ↦ hcb0 (by subst h; simp [cyc]))
      have hne : (a, i) ≠ (cyc b, j) := fun h ↦ by
        have h1 := congrArg (fun x ↦ (x.1 : ℕ)) h; dsimp at h1; omega
      simp [A, Matrix.charmatrix, hne, show (a : ℕ) + 1 ≠ (cyc b : ℕ) by omega, hcb0]
  have hdet_bt : ((A * U).submatrix id σ).det = ((-1 : R[X]) ^ Fintype.card m) ^ k *
      ((Polynomial.X : R[X]) ^ (k + 1) • (1 : Matrix m m R[X]) - S.map Polynomial.C).det := by
    rw [hAU_bt.det]
    have hprod_split : ∀ d ∈ Finset.image (OrderDual.toDual ∘ Prod.fst)
        (Finset.univ : Finset (Fin (k + 1) × m)),
        (((A * U).submatrix id σ).toSquareBlock (OrderDual.toDual ∘ Prod.fst) d).det =
          if d = OrderDual.toDual (Fin.last k) then
            ((Polynomial.X : R[X]) ^ (k + 1) • (1 : Matrix m m R[X]) - S.map Polynomial.C).det
          else (-1 : R[X]) ^ Fintype.card m := by
      intro d _
      let e_d : m ≃ { x : Fin (k + 1) × m // (OrderDual.toDual ∘ Prod.fst) x = d } :=
        { toFun := fun i ↦ ⟨(OrderDual.ofDual d, i), rfl⟩, invFun := fun x ↦ x.val.2,
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨a, i⟩, ha⟩ ↦
            Subtype.ext (Prod.ext (congrArg OrderDual.ofDual ha.symm) rfl) }
      rw [← Matrix.det_submatrix_equiv_self e_d]
      by_cases hdk : d = OrderDual.toDual (Fin.last k)
      · simp only [hdk, ↓reduceIte]; congr 1; refine Matrix.ext fun i j ↦ ?_
        have hof : OrderDual.ofDual d = Fin.last k := by rw [hdk]; rfl
        change (A * U) (OrderDual.ofDual d, i) (σ (OrderDual.ofDual d, j)) = _
        rw [hof, show σ (Fin.last k, j) = (0, j) from by simp [σ, cyc], hAU_mul]
        by_cases hij : i = j <;> simp [hij]
      · simp only [hdk, ↓reduceIte]
        have hsq : (((A * U).submatrix id σ).toSquareBlock (OrderDual.toDual ∘ Prod.fst)
            d).submatrix e_d e_d = -1 := by
          refine Matrix.ext fun i j ↦ ?_; set b := OrderDual.ofDual d
          have hcb_val : (cyc b : ℕ) = (b : ℕ) + 1 :=
            coe_finRotate_of_ne_last (fun h ↦ hdk (congrArg OrderDual.toDual h))
          have hcb0 : (cyc b : ℕ) ≠ 0 := by omega
          have hne : (b, i) ≠ (cyc b, j) := fun h ↦ by
            have h1 := congrArg (fun x ↦ (x.1 : ℕ)) h; dsimp at h1; omega
          change (A * U) (b, i) (σ (b, j)) = (-1 : Matrix m m R[X]) i j
          rw [show σ (b, j) = (cyc b, j) from rfl, hAU_mul, ite_eq_right hcb0]
          simp [A, Matrix.charmatrix, hne, hcb_val, Matrix.one_apply]
        rw [hsq, det_neg, det_one, mul_one]
    rw [Finset.prod_congr rfl hprod_split, show Finset.image (OrderDual.toDual ∘ Prod.fst)
        (Finset.univ : Finset (Fin (k + 1) × m)) = Finset.univ from by
      ext d; exact ⟨fun _ ↦ Finset.mem_univ _,
        fun _ ↦ Finset.mem_image.mpr ⟨(OrderDual.ofDual d, m₀), Finset.mem_univ _, rfl⟩⟩,
      Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']
    simp [Finset.card_erase_of_mem, mul_comm]
  have hdet_eq : (A * U).det =
      ((Polynomial.X : R[X]) ^ (k + 1) • (1 : Matrix m m R[X]) - S.map Polynomial.C).det := by
    have h1 : (Equiv.Perm.sign σ : R[X]) * (Equiv.Perm.sign σ : R[X]) = 1 := by
      rw [hsign]; push_cast; rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h2 := congrArg (fun x : R[X] ↦ (Equiv.Perm.sign σ : R[X]) * x) (det_permute' σ (A * U))
    rw [← mul_assoc, h1, one_mul] at h2
    rw [← h2, hdet_bt, hsign]; push_cast
    rw [← pow_mul, mul_comm (Fintype.card m) k, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]
  rw [Matrix.charpoly]; change A.det = _
  rw [← mul_one A.det, ← hU_det, ← det_mul, hdet_eq]
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ (k + 1))
  rw [show ((Polynomial.X : R[X]) ^ (k + 1) • (1 : Matrix m m R[X]) - S.map Polynomial.C) =
      S.charmatrix.map φ from by
    ext i j; by_cases hij : i = j <;> simp [φ, Matrix.charmatrix, hij],
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]; rfl

end BlockCompanion

/-! ### 2. Matrix analyticity and `IsBigO` under `Matrix.Norms.Elementwise` -/

section MatrixAnalyticity

open scoped Matrix.Norms.Elementwise

/-- A matrix-valued map is analytic at `x₀` if and only if each entry is analytic at `x₀`. -/
theorem analyticAt_iff {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {m n : Type*} [Fintype m] [Fintype n] {A : E → Matrix m n F} {x₀ : E} :
    AnalyticAt 𝕜 A x₀ ↔ ∀ i j, AnalyticAt 𝕜 (fun x ↦ A x i j) x₀ := by
  constructor
  · intro hA i j
    let eval : Matrix m n F →L[𝕜] F := LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; simpa using Matrix.norm_apply_le_norm M)
    exact (eval.analyticAt (A x₀)).comp hA
  · exact fun h ↦ AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ h i j

/-- Matrix multiplication preserves analyticity at a point. -/
theorem analyticAt_fun_mul {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing R] [NormedAlgebra 𝕜 R]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : E → Matrix l m R} {B : E → Matrix m n R} {x₀ : E}
    (hA : AnalyticAt 𝕜 A x₀) (hB : AnalyticAt 𝕜 B x₀) :
    AnalyticAt 𝕜 (fun x ↦ A x * B x) x₀ := by
  rw [analyticAt_iff]; intro i j; simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦
    (analyticAt_iff.mp hA i k).mul (analyticAt_iff.mp hB k j)

/-- Block-matrix construction preserves analyticity at a point. -/
theorem analyticAt_fromBlocks {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    {A₁₁ : E → Matrix m₁ n₁ F} {A₁₂ : E → Matrix m₁ n₂ F}
    {A₂₁ : E → Matrix m₂ n₁ F} {A₂₂ : E → Matrix m₂ n₂ F} {x₀ : E}
    (h₁₁ : AnalyticAt 𝕜 A₁₁ x₀) (h₁₂ : AnalyticAt 𝕜 A₁₂ x₀)
    (h₂₁ : AnalyticAt 𝕜 A₂₁ x₀) (h₂₂ : AnalyticAt 𝕜 A₂₂ x₀) :
    AnalyticAt 𝕜 (fun x ↦ fromBlocks (A₁₁ x) (A₁₂ x) (A₂₁ x) (A₂₂ x)) x₀ := by
  rw [analyticAt_iff]; rintro (i | i) (j | j)
  exacts [by simpa using analyticAt_iff.mp h₁₁ i j, by simpa using analyticAt_iff.mp h₁₂ i j,
    by simpa using analyticAt_iff.mp h₂₁ i j, by simpa using analyticAt_iff.mp h₂₂ i j]

/-- The determinant of an analytic matrix family is analytic. -/
theorem analyticAt_fun_det {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {n : Type*} [Fintype n] [DecidableEq n] {A : E → Matrix n n R} {x₀ : E}
    (hA : AnalyticAt 𝕜 A x₀) : AnalyticAt 𝕜 (fun x ↦ (A x).det) x₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    (analyticAt_const (𝕜 := 𝕜) (v := ((Equiv.Perm.sign σ : ℤ) : R))).mul
      (Finset.analyticAt_fun_prod _ fun i _ ↦ analyticAt_iff.mp hA (σ i) i)

private lemma analyticAt_prod_polynomial_coeff {𝕜 E R ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {p : ι → E → R[X]} {x₀ : E} (hp : ∀ i d, AnalyticAt 𝕜 (fun x ↦ (p i x).coeff d) x₀) :
    ∀ (s : Finset ι) (k : ℕ), AnalyticAt 𝕜 (fun x ↦ (∏ i ∈ s, p i x).coeff k) x₀ := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro k; simpa using analyticAt_const (𝕜 := 𝕜) (v := (1 : R[X]).coeff k)
  | insert a s has ih =>
    intro k; simp only [Finset.prod_insert has, Polynomial.coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun ij _ ↦ (hp a ij.1).mul (ih ij.2)

/-- Every coefficient of the characteristic polynomial of an analytic matrix family is analytic. -/
theorem analyticAt_charpoly_coeff {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {n : Type*} [Fintype n] [DecidableEq n] {A : E → Matrix n n R} {x₀ : E}
    (hA : AnalyticAt 𝕜 A x₀) (k : ℕ) :
    AnalyticAt 𝕜 (fun x ↦ (A x).charpoly.coeff k) x₀ := by
  simp only [Matrix.charpoly, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [show (fun x ↦ (∑ σ : Equiv.Perm n,
      (Equiv.Perm.sign σ : ℤ) * ∏ i : n, (A x).charmatrix (σ i) i).coeff k) =
      fun x ↦ ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : R) * (∏ i : n, (A x).charmatrix (σ i) i).coeff k from by
    ext x; rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Polynomial.lcoeff_apply]]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦
    (analyticAt_const (𝕜 := 𝕜) (v := ((Equiv.Perm.sign σ : ℤ) : R))).mul
      (analyticAt_prod_polynomial_coeff (fun i d ↦ ?_) Finset.univ k)
  by_cases hsi : σ i = i
  · simp only [hsi, Matrix.charmatrix_apply_eq, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs
    exacts [(analyticAt_const (𝕜 := 𝕜)).sub (analyticAt_iff.mp hA i i), analyticAt_const,
      (analyticAt_const (𝕜 := 𝕜) (v := (0 : R))).sub (analyticAt_iff.mp hA i i), analyticAt_const]
  · simp only [Matrix.charmatrix_apply_ne _ _ _ hsi, Polynomial.coeff_neg, Polynomial.coeff_C]
    split_ifs; exacts [(analyticAt_iff.mp hA (σ i) i).neg, analyticAt_const]

/-- The adjugate of an analytic matrix family is analytic. -/
theorem analyticAt_adjugate {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {n : Type*} [Fintype n] [DecidableEq n] {A : E → Matrix n n R} {x₀ : E}
    (hA : AnalyticAt 𝕜 A x₀) : AnalyticAt 𝕜 (fun x ↦ (A x).adjugate) x₀ := by
  rw [analyticAt_iff]; intro i j; simp only [Matrix.adjugate_apply]
  refine analyticAt_fun_det (𝕜 := 𝕜) (R := R)
    (A := fun x ↦ (A x).updateRow j (Pi.single i (1 : R))) (analyticAt_iff.mpr fun a b ↦ ?_)
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne haj]; exact analyticAt_iff.mp hA a b

/-- Inversion of an analytic matrix family is analytic wherever the matrix is invertible. -/
theorem analyticAt_nonsing_inv {𝕜 E R : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    [HasSummableGeomSeries R] {n : Type*} [Fintype n] [DecidableEq n]
    {A : E → Matrix n n R} {x₀ : E} (hA : AnalyticAt 𝕜 A x₀) (hunit : IsUnit (A x₀)) :
    AnalyticAt 𝕜 (fun x ↦ (A x)⁻¹) x₀ := by
  have hinv_at : AnalyticAt 𝕜 Ring.inverse (A x₀).det := by
    simpa only [IsUnit.unit_spec] using
      analyticAt_inverse (𝕜 := 𝕜) ((isUnit_iff_isUnit_det _).mp hunit).unit
  rw [show (fun x ↦ (A x)⁻¹) = fun x ↦ Ring.inverse (A x).det • (A x).adjugate from
    funext fun x ↦ Matrix.inv_def (A x)]
  exact (AnalyticAt.fun_comp (g := Ring.inverse) (f := fun x ↦ (A x).det) hinv_at
    (analyticAt_fun_det hA)).smul (analyticAt_adjugate hA)

/-- Under `Matrix.Norms.Elementwise`, `f =O[l] g` holds iff each entry is `=O[l] g`. -/
theorem isBigO_iff_entrywise {α E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {m n : Type*} [Fintype m] [Fintype n]
    {l : Filter α} {f : α → Matrix m n E} {g : α → F} :
    f =O[l] g ↔ ∀ i j, (fun x ↦ f x i j) =O[l] g := by
  constructor
  · intro hf i j; rcases hf.bound with ⟨c, hc⟩; refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [hc] with x hx; exact (Matrix.norm_apply_le_norm (f x)).trans hx
  · intro h; choose c hc using fun i j ↦ (h i j).bound
    let C : ℝ := ∑ p : m × n, max (c p.1 p.2) 0
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_all.mpr fun p : m × n ↦ hc p.1 p.2] with x hx
    rw [Matrix.norm_le_iff (mul_nonneg hC (norm_nonneg (g x)))]; intro i j
    have hle : c i j ≤ C := (le_max_left (c i j) 0).trans
      (Finset.single_le_sum (fun p _ ↦ le_max_right (c p.1 p.2) 0) (Finset.mem_univ (i, j)))
    exact (hx (i, j)).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg (g x)))

end MatrixAnalyticity

end Matrix

/-! ### 3. Puiseux `rpow` `IsBigO` and `HasSum` bridges along `𝓝[>] (0 : ℝ)` -/

namespace Complex

open scoped ENNReal NNReal

/-- For `ρ ≥ 1`, `t ^ (1 / ρ) → 0` in `ℂ` as `t → 0⁺`. -/
theorem tendsto_rpow_inv_nhdsGT (ρ : ℕ) [NeZero ρ] :
    Tendsto (fun t : ℝ ↦ ((t ^ ((ρ : ℝ)⁻¹) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hpos : (0 : ℝ) < (ρ : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos ρ))
  have hr : Tendsto (fun t : ℝ ↦ t ^ ((ρ : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hpos.ne'] using
      ((Real.continuous_rpow_const hpos.le).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.tendsto 0).comp hr

/-- Transferring `f =O[𝓝 0] (fun z ↦ z ^ N)` along `t ↦ t ^ (1 / ρ)` over `𝓝[>] (0 : ℝ)`. -/
theorem isBigO_rpow_inv_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {N ρ : ℕ} [NeZero ρ] (hf : f =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ z ^ N) :
    (fun t : ℝ ↦ f ((t ^ ((ρ : ℝ)⁻¹) : ℝ))) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ ((N : ℝ) / ρ) := by
  refine (hf.comp_tendsto (tendsto_rpow_inv_nhdsGT ρ)).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp only [Function.comp_def]
  rw [one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    div_eq_inv_mul, mul_comm]

/-- **Puiseux `rpow` `IsBigO` bound from vanishing derivatives at `0`**. -/
theorem analyticAt_rpow_isBigO_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {N ρ : ℕ} [NeZero ρ]
    (hf : AnalyticAt ℂ f 0) (h0 : ∀ j < N, iteratedDeriv j f 0 = 0) :
    (fun t : ℝ ↦ f ((t ^ ((ρ : ℝ)⁻¹) : ℝ))) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ ((N : ℝ) / ρ) := by
  obtain ⟨F, hFa, hF⟩ := (natCast_le_analyticOrderAt hf).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr h0)
  obtain ⟨δ, hδ, hF_bd⟩ := Metric.continuousAt_iff.mp hFa.continuousAt 1 one_pos
  refine isBigO_rpow_inv_of_isBigO_pow (Asymptotics.IsBigO.of_bound (‖F 0‖ + 1) ?_)
  filter_upwards [hF, Metric.ball_mem_nhds 0 hδ] with z hfz hz
  have hFz : ‖F z‖ ≤ ‖F 0‖ + 1 := by
    have hlt : ‖F z - F 0‖ < 1 := by simpa [dist_eq_norm] using hF_bd hz
    linarith [norm_sub_norm_le (F z) (F 0)]
  rw [hfz, sub_zero, norm_smul]
  exact (mul_le_mul_of_nonneg_left hFz (norm_nonneg (z ^ N))).trans_eq (mul_comm _ _)

/-- **Puiseux `rpow` constant-order Taylor remainder `IsBigO`**:
`f (t ^ (1 / ρ)) - f 0 = O(t ^ (1 / ρ))` as `t → 0⁺`. -/
theorem analyticAt_rpow_sub_const_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (ρ : ℕ) [NeZero ρ] (hf : AnalyticAt ℂ f 0) :
    (fun t : ℝ ↦ f ((t ^ ((ρ : ℝ)⁻¹) : ℝ)) - f 0) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ ((1 : ℝ) / ρ) := by
  obtain ⟨p, R, hp⟩ := hf; have hp0 : p.coeff 0 = f 0 := hp.coeff_zero 1
  have h1 : (fun z : ℂ ↦ f z - f 0) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 1 := by
    refine (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 1).congr'
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ by simp)
    simp [FormalMultilinearSeries.partialSum, hp0]
  simpa using isBigO_rpow_inv_of_isBigO_pow (N := 1) (ρ := ρ)
    (h1.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by simp)))

/-- **Puiseux `rpow` linear-order Taylor remainder `IsBigO`**:
`f (t ^ (1 / ρ)) - f 0 - t ^ (1 / ρ) • deriv f 0 = O(t ^ (2 / ρ))` as `t → 0⁺`. -/
theorem analyticAt_rpow_sub_linear_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (ρ : ℕ) [NeZero ρ] (hf : AnalyticAt ℂ f 0) :
    (fun t : ℝ ↦ f ((t ^ ((ρ : ℝ)⁻¹) : ℝ)) - f 0 - ((t ^ ((ρ : ℝ)⁻¹) : ℝ) : ℂ) • deriv f 0)
      =O[𝓝[>] 0] fun t : ℝ ↦ t ^ ((2 : ℝ) / ρ) := by
  obtain ⟨p, R, hp⟩ := hf; have hp0 : p.coeff 0 = f 0 := hp.coeff_zero 1
  have hp1 : p.coeff 1 = deriv f 0 := hp.hasFPowerSeriesAt.deriv.symm
  have h2 : (fun z : ℂ ↦ f z - f 0 - z • deriv f 0) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ ^ 2 := by
    refine (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 2).congr'
      (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ by simp)
    dsimp only; rw [FormalMultilinearSeries.partialSum]
    rw [Finset.sum_range_succ, Finset.sum_range_one,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_zero, one_smul, pow_one, hp0, hp1]
    simp [sub_sub]
  simpa using isBigO_rpow_inv_of_isBigO_pow (N := 2) (ρ := ρ)
    (h2.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by simp)))

private lemma hasFPowerSeriesOnBall_rpow_hasSum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 R) (ρ : ℕ) [NeZero ρ] :
    ∃ r > 0, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ ((t ^ ((n : ℝ) / ρ) : ℝ) : ℂ) • p.coeff n)
        (f ((t ^ ((ρ : ℝ)⁻¹) : ℝ))) := by
  obtain ⟨r', hr'0, hr'p⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr'pos : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr'0)
  have hρpos : (0 : ℝ) < ρ := Nat.cast_pos.mpr (NeZero.pos ρ)
  refine ⟨(r' : ℝ) ^ ρ, pow_pos hr'pos ρ, fun t ht0 htr ↦ ?_⟩
  have ht_rpow_lt : t ^ ((ρ : ℝ)⁻¹) < r' := lt_of_pow_lt_pow_left₀ ρ hr'pos.le (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, inv_mul_cancel₀ hρpos.ne', Real.rpow_one]
    exact htr)
  have hmem : ((t ^ ((ρ : ℝ)⁻¹) : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right]; refine lt_of_lt_of_le ?_ hr'p.le
    rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact ht_rpow_lt
  have hsum := hp.hasSum hmem; rw [zero_add] at hsum
  convert hsum using 1; ext n; rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]; congr 1
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, div_eq_inv_mul,
    mul_comm]

/-- **Convergent Puiseux power series**: `f (t ^ (1 / ρ)) = ∑' n, t ^ (n / ρ) • c n`. -/
theorem analyticAt_rpow_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (ρ : ℕ) [NeZero ρ] (hf : AnalyticAt ℂ f 0) :
    ∃ c : ℕ → E, ∃ r > 0, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ ((t ^ ((n : ℝ) / ρ) : ℝ) : ℂ) • c n)
        (f ((t ^ ((ρ : ℝ)⁻¹) : ℝ))) := by
  obtain ⟨p, R, hp⟩ := hf; exact ⟨p.coeff, hasFPowerSeriesOnBall_rpow_hasSum hp ρ⟩

/-- **Convergent Puiseux power series for the first-order Taylor remainder**. -/
theorem analyticAt_rpow_sub_linear_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (ρ : ℕ) [NeZero ρ] (hf : AnalyticAt ℂ f 0) :
    ∃ c : ℕ → E, ∃ r > 0, ∀ t : ℝ, 0 < t → t < r →
      HasSum (fun n : ℕ ↦ ((t ^ (((n + 2 : ℕ) : ℝ) / ρ) : ℝ) : ℂ) • c (n + 2))
        (f ((t ^ ((ρ : ℝ)⁻¹) : ℝ)) - f 0 - ((t ^ ((ρ : ℝ)⁻¹) : ℝ) : ℂ) • deriv f 0) := by
  obtain ⟨p, R, hp⟩ := hf; obtain ⟨r, hr, hsum⟩ := hasFPowerSeriesOnBall_rpow_hasSum hp ρ
  refine ⟨p.coeff, r, hr, fun t ht0 htr ↦ ?_⟩
  have hp0 : p.coeff 0 = f 0 := hp.coeff_zero 1
  have hp1 : p.coeff 1 = deriv f 0 := hp.hasFPowerSeriesAt.deriv.symm
  have hsub : f ((t ^ ((ρ : ℝ)⁻¹) : ℝ)) -
        ∑ k ∈ Finset.range 2, ((t ^ ((k : ℝ) / ρ) : ℝ) : ℂ) • p.coeff k =
      f ((t ^ ((ρ : ℝ)⁻¹) : ℝ)) - f 0 - ((t ^ ((ρ : ℝ)⁻¹) : ℝ) : ℂ) • deriv f 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [hp0, hp1, sub_sub]
  have h2 := (hasSum_nat_add_iff' 2).mpr (hsum t ht0 htr); rwa [hsub] at h2

end Complex

namespace Matrix

/-! ### 4. Bézout spectral projector and complementary invariant basis -/

section ComplementaryBasis

/-- The **Bézout spectral projector** `Polynomial.aeval M (b * q)` for `a * p + b * q = 1`. -/
@[expose] noncomputable def spectralProjectorOfIsCoprime {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix m m R) (p q : R[X]) (hcop : IsCoprime p q) : Matrix m m R :=
  Polynomial.aeval M (Classical.choose (Classical.choose_spec hcop) * q)

/-- Definitional unfolding of `Matrix.spectralProjectorOfIsCoprime`. -/
theorem spectralProjectorOfIsCoprime_def {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix m m R) (p q : R[X]) (hcop : IsCoprime p q) :
    spectralProjectorOfIsCoprime M p q hcop =
      Polynomial.aeval M (Classical.choose (Classical.choose_spec hcop) * q) := rfl

/-- `Matrix.spectralProjectorOfIsCoprime` is independent of Bézout witnesses. -/
theorem spectralProjectorOfIsCoprime_eq_of_bezout {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {M : Matrix m m R} {p q a b : R[X]} (hcop : IsCoprime p q)
    (hM : Polynomial.aeval M (p * q) = 0) (hab : a * p + b * q = 1) :
    spectralProjectorOfIsCoprime M p q hcop = Polynomial.aeval M (b * q) := by
  let a₀ := Classical.choose hcop; let b₀ := Classical.choose (Classical.choose_spec hcop)
  have hab₀ : a₀ * p + b₀ * q = 1 := Classical.choose_spec (Classical.choose_spec hcop)
  rw [spectralProjectorOfIsCoprime_def,
    show Polynomial.aeval M (b₀ * q) = Polynomial.aeval M (b₀ * q * (a * p + b * q)) by
      rw [hab, mul_one],
    show Polynomial.aeval M (b * q) = Polynomial.aeval M (b * q * (a₀ * p + b₀ * q)) by
      rw [hab₀, mul_one],
    mul_add, mul_add, map_add, map_add,
    show Polynomial.aeval M (b₀ * q * (a * p)) = 0 by
      rw [show b₀ * q * (a * p) = (b₀ * a) * (p * q) by ring, map_mul, hM, mul_zero],
    show Polynomial.aeval M (b * q * (a₀ * p)) = 0 by
      rw [show b * q * (a₀ * p) = (b * a₀) * (p * q) by ring, map_mul, hM, mul_zero],
    zero_add, zero_add, show b₀ * q * (b * q) = b * q * (b₀ * q) by ring]

/-- `Matrix.spectralProjectorOfIsCoprime` commutes with `M`. -/
theorem commute_spectralProjectorOfIsCoprime {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix m m R) (p q : R[X]) (hcop : IsCoprime p q) :
    Commute M (spectralProjectorOfIsCoprime M p q hcop) := by
  rw [spectralProjectorOfIsCoprime_def]
  simpa [Commute, SemiconjBy, map_mul, Polynomial.aeval_X] using congrArg (Polynomial.aeval M)
    (mul_comm Polynomial.X (Classical.choose (Classical.choose_spec hcop) * q))

/-- `Matrix.spectralProjectorOfIsCoprime` is idempotent when `Polynomial.aeval M (p * q) = 0`. -/
@[simp]
theorem spectralProjectorOfIsCoprime_mul_self {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {M : Matrix m m R} {p q : R[X]} (hcop : IsCoprime p q)
    (hM : Polynomial.aeval M (p * q) = 0) :
    spectralProjectorOfIsCoprime M p q hcop * spectralProjectorOfIsCoprime M p q hcop =
      spectralProjectorOfIsCoprime M p q hcop := by
  let a := Classical.choose hcop; let b := Classical.choose (Classical.choose_spec hcop)
  have hab : a * p + b * q = 1 := Classical.choose_spec (Classical.choose_spec hcop)
  rw [spectralProjectorOfIsCoprime_def, ← map_mul,
    show (b * q) * (b * q) = b * q - (a * b) * (p * q) from by
      calc (b * q) * (b * q) = b * q * (1 - a * p) := by rw [← hab]; ring
        _ = b * q - (a * b) * (p * q) := by ring,
    map_sub, map_mul (Polynomial.aeval M) (a * b) (p * q), hM, mul_zero, sub_zero]

private lemma aeval_mul_eq_mul_aeval_of_mul_eq_mul {m r R : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] [CommRing R] {M : Matrix m m R} {Ω : Matrix r r R}
    {Φ : Matrix m r R} (h : M * Φ = Φ * Ω) (g : R[X]) :
    Polynomial.aeval M g * Φ = Φ * Polynomial.aeval Ω g := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, Matrix.add_mul, Matrix.mul_add, ih₁, ih₂]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]; congr 1
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h,
        Matrix.mul_assoc]

/-- Over any commutative ring, if `M * Φ = Φ * Ω` and `Polynomial.aeval Ω p = 0`, then
`spectralProjectorOfIsCoprime M p q hcop * Φ = Φ`. -/
theorem spectralProjectorOfIsCoprime_mul_eq_self {m r R : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] [CommRing R] {M : Matrix m m R} {Ω : Matrix r r R}
    {Φ : Matrix m r R} {p q : R[X]} (hcop : IsCoprime p q)
    (hMΦ : M * Φ = Φ * Ω) (hΩ : Polynomial.aeval Ω p = 0) :
    spectralProjectorOfIsCoprime M p q hcop * Φ = Φ := by
  let a := Classical.choose hcop; let b := Classical.choose (Classical.choose_spec hcop)
  have hab : a * p + b * q = 1 := Classical.choose_spec (Classical.choose_spec hcop)
  rw [spectralProjectorOfIsCoprime_def, eq_sub_of_add_eq' hab, map_sub, map_one, map_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, aeval_mul_eq_mul_aeval_of_mul_eq_mul hMΦ,
    hΩ, Matrix.mul_zero, Matrix.mul_zero, sub_zero]

private lemma fromBlocks_zero₂₁_pow {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [CommRing R]
    (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (D : Matrix m₂ m₂ R) (k : ℕ) :
    ∃ B' : Matrix m₁ m₂ R, (fromBlocks A B 0 D) ^ k = fromBlocks (A ^ k) B' 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [fromBlocks_one]⟩
  | succ k ih => obtain ⟨B', hB'⟩ := ih; exact ⟨A ^ k * B + B' * D,
      by rw [pow_succ, hB', fromBlocks_multiply]; simp [pow_succ]⟩

private lemma aeval_fromBlocks_zero₂₁ {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [CommRing R]
    (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (D : Matrix m₂ m₂ R) (g : R[X]) :
    ∃ B' : Matrix m₁ m₂ R, Polynomial.aeval (fromBlocks A B 0 D) g =
      fromBlocks (Polynomial.aeval A g) B' 0 (Polynomial.aeval D g) := by
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁⟩ := ih₁; obtain ⟨B₂, hB₂⟩ := ih₂
    exact ⟨B₁ + B₂, by simp [map_add, hB₁, hB₂, fromBlocks_add]⟩
  | monomial n c =>
    obtain ⟨B', hB'⟩ := fromBlocks_zero₂₁_pow A B D n; refine ⟨c • B', ?_⟩
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [hB', Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, fromBlocks_smul, smul_zero]

private lemma mulVecLin_injective_of_rank_eq_card {n r K : Type*} [Finite n] [Fintype r]
    [Field K] {Φ₀ : Matrix n r K}
    (hΦ₀ : Φ₀.rank = Fintype.card r) : Function.Injective Φ₀.mulVecLin := by
  have := Fintype.ofFinite n
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ₀.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hΦ₀, Module.finrank_fintype_fun_eq_card] at hrk
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private lemma invariant_subspace_toMatrix_blocks {n r K : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] [Field K]
    (M : Matrix n n K) (Φ₀ : Matrix n r K) (Ω₀ : Matrix r r K)
    (hInj : Function.Injective Φ₀.mulVecLin) (hMΦ : M * Φ₀ = Φ₀ * Ω₀)
    {W' : Submodule K (n → K)} (hcompl : IsCompl (LinearMap.range Φ₀.mulVecLin) W') :
    let W := LinearMap.range Φ₀.mulVecLin
    let bW : Module.Basis r K W := (Pi.basisFun K r).map (LinearEquiv.ofInjective Φ₀.mulVecLin hInj)
    let b := (bW.prod (Module.finBasis K W')).map (Submodule.prodEquivOfIsCompl W W' hcompl)
    let A := LinearMap.toMatrix b b M.mulVecLin
    (∀ k : r, (b (.inl k) : n → K) = Φ₀.mulVecLin (Pi.single k 1)) ∧
      A.toBlocks₁₁ = Ω₀ ∧ A.toBlocks₂₁ = 0 ∧
      M.charpoly = Ω₀.charpoly * A.toBlocks₂₂.charpoly := by
  intro W bW b A
  have hb_inl (k : r) : (b (.inl k) : n → K) = Φ₀.mulVecLin (Pi.single k 1) := by
    simp only [b, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero,
      add_zero, bW, Pi.basisFun_apply]; rfl
  have hMj (j : r) : M.mulVecLin (b (.inl j)) = ∑ k, Ω₀ k j • b (.inl k) := by
    rw [hb_inl j, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hMΦ, Matrix.mulVecLin_mul,
      LinearMap.comp_apply,
      show Ω₀.mulVecLin (Pi.single j (1 : K)) = ∑ k, Ω₀ k j • Pi.single k 1 from by
        ext l; simp [Matrix.mulVec, dotProduct, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hb_inl k]
  have hA11 : A.toBlocks₁₁ = Ω₀ := by
    ext i j; have hc := congrArg (b.coord (.inl i)) (hMj j); rw [map_sum] at hc
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa [A, Matrix.toBlocks₁₁, LinearMap.toMatrix_apply] using hc
    · intro k _ hki; simp [hki]
    · simp
  have hA21 : A.toBlocks₂₁ = 0 := by
    ext i j; have hc := congrArg (b.coord (.inr i)) (hMj j); rw [map_sum] at hc
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at hc
    rw [Finset.sum_eq_zero fun x _ ↦ by simp] at hc
    simpa [A, Matrix.toBlocks₂₁, LinearMap.toMatrix_apply] using hc
  have hchar : M.charpoly = Ω₀.charpoly * A.toBlocks₂₂.charpoly := by
    rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix M.mulVecLin b]
    change A.charpoly = _
    rw [show A = fromBlocks Ω₀ A.toBlocks₁₂ 0 A.toBlocks₂₂ from by
      rw [← hA11, ← hA21, A.fromBlocks_toBlocks], Matrix.charpoly_fromBlocks_zero₂₁]
    simp [Matrix.toBlocks₂₂]
  exact ⟨hb_inl, hA11, hA21, hchar⟩

/-- Over any field `K`, if `Φ₀` has full column rank `Fintype.card r` and `M * Φ₀ = Φ₀ * Ω₀`,
then `Ω₀.charpoly ∣ M.charpoly` and `Fintype.card r ≤ Fintype.card n`. -/
theorem dvd_charpoly_of_mul_eq_mul_of_rank_eq_card {n r K : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] [Field K]
    {M : Matrix n n K} {Φ₀ : Matrix n r K} {Ω₀ : Matrix r r K}
    (hΦ₀ : Φ₀.rank = Fintype.card r) (hMΦ : M * Φ₀ = Φ₀ * Ω₀) :
    Ω₀.charpoly ∣ M.charpoly ∧ Fintype.card r ≤ Fintype.card n := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl (LinearMap.range Φ₀.mulVecLin)
  obtain ⟨_, _, _, hchar⟩ := invariant_subspace_toMatrix_blocks M Φ₀ Ω₀
    (mulVecLin_injective_of_rank_eq_card hΦ₀) hMΦ hcompl
  exact ⟨⟨_, hchar⟩, hΦ₀ ▸ Φ₀.rank_le_card_height⟩

/-- **Complementary invariant basis theorem**: given `M : Matrix n n K`, full-column-rank
`Φ₀ : Matrix n r K`, and `Ω₀ : Matrix r r K` with `M * Φ₀ = Φ₀ * Ω₀` and
`IsCoprime Ω₀.charpoly (M.charpoly /ₘ Ω₀.charpoly)`, constructs `Φc, Ωc, Ψ₀, Ψc` splitting
`1 = Φ₀ * Ψ₀ + Φc * Ψc` with `IsCoprime Ω₀.charpoly Ωc.charpoly`. -/
theorem exists_complementary_invariantBasis_of_isCoprime {n r K : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] [Field K]
    (M : Matrix n n K) (Φ₀ : Matrix n r K) (Ω₀ : Matrix r r K)
    (hΦ₀ : Φ₀.rank = Fintype.card r) (hMΦ : M * Φ₀ = Φ₀ * Ω₀)
    (hcop : IsCoprime Ω₀.charpoly (M.charpoly /ₘ Ω₀.charpoly)) :
    Ω₀.charpoly ∣ M.charpoly ∧
      ∃ (Φc : Matrix n (Fin (Fintype.card n - Fintype.card r)) K)
        (Ωc : Matrix (Fin (Fintype.card n - Fintype.card r))
          (Fin (Fintype.card n - Fintype.card r)) K)
        (Ψ₀ : Matrix r n K)
        (Ψc : Matrix (Fin (Fintype.card n - Fintype.card r)) n K),
        Ψ₀ * Φ₀ = 1 ∧ Ψc * Φc = 1 ∧ Ψ₀ * Φc = 0 ∧ Ψc * Φ₀ = 0 ∧
          Φ₀ * Ψ₀ + Φc * Ψc = 1 ∧ M * Φc = Φc * Ωc ∧ IsCoprime Ω₀.charpoly Ωc.charpoly := by
  classical
  obtain ⟨hdvd, _⟩ := dvd_charpoly_of_mul_eq_mul_of_rank_eq_card hΦ₀ hMΦ; refine ⟨hdvd, ?_⟩
  let Q := M.charpoly /ₘ Ω₀.charpoly
  have hMQ : M.charpoly = Ω₀.charpoly * Q := by
    have hrem := Polynomial.modByMonic_add_div M.charpoly Ω₀.charpoly
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd Ω₀.charpoly_monic).mpr hdvd, zero_add, eq_comm]
      at hrem
  let P := spectralProjectorOfIsCoprime M Ω₀.charpoly Q hcop
  have hP_idem : P * P = P :=
    spectralProjectorOfIsCoprime_mul_self hcop (by rw [← hMQ]; exact M.aeval_self_charpoly)
  have hPM : M * P = P * M := (commute_spectralProjectorOfIsCoprime M Ω₀.charpoly Q hcop).eq
  have hPΦ₀ : P * Φ₀ = Φ₀ :=
    spectralProjectorOfIsCoprime_mul_eq_self hcop hMΦ Ω₀.aeval_self_charpoly
  have hInj := mulVecLin_injective_of_rank_eq_card hΦ₀
  let W : Submodule K (n → K) := LinearMap.range Φ₀.mulVecLin
  have hW_fin : Module.finrank K W = Fintype.card r := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective Φ₀.mulVecLin hInj).symm,
      Module.finrank_fintype_fun_eq_card]
  have hrange_P : LinearMap.range P.mulVecLin = W := by
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let bW : Module.Basis r K W := (Pi.basisFun K r).map (LinearEquiv.ofInjective Φ₀.mulVecLin hInj)
    let b := (bW.prod (Module.finBasis K W')).map (Submodule.prodEquivOfIsCompl W W' hcompl)
    let A := LinearMap.toMatrix b b M.mulVecLin
    obtain ⟨hb_inl, hA11, hA21, hchar⟩ := invariant_subspace_toMatrix_blocks M Φ₀ Ω₀ hInj hMΦ hcompl
    have hQ_eq : A.toBlocks₂₂.charpoly = Q := by
      rw [hMQ] at hchar; exact (mul_left_cancel₀ Ω₀.charpoly_monic.ne_zero hchar).symm
    let b_poly := Classical.choose (Classical.choose_spec hcop)
    have hP_aeval : P.mulVecLin = Polynomial.aeval M.mulVecLin (b_poly * Q) :=
      (DFunLike.congr_fun (Polynomial.aeval_algEquiv
        (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _) M) (b_poly * Q)).symm
    have hP_mat : LinearMap.toMatrix b b P.mulVecLin = Polynomial.aeval A (b_poly * Q) := by
      have htoM : ∀ f, LinearMap.toMatrix b b f = LinearMap.toMatrixAlgEquiv b f := fun _ ↦ rfl
      rw [htoM, hP_aeval]
      simpa [A, htoM] using (DFunLike.congr_fun
        (Polynomial.aeval_algEquiv (LinearMap.toMatrixAlgEquiv b) M.mulVecLin) (b_poly * Q)).symm
    obtain ⟨B', hB'⟩ := aeval_fromBlocks_zero₂₁ Ω₀ A.toBlocks₁₂ A.toBlocks₂₂ (b_poly * Q)
    have hB'0 : Polynomial.aeval A.toBlocks₂₂ (b_poly * Q) = 0 := by
      rw [← hQ_eq, map_mul, A.toBlocks₂₂.aeval_self_charpoly, mul_zero]
    rw [show fromBlocks Ω₀ A.toBlocks₁₂ 0 A.toBlocks₂₂ = A from by
      rw [← hA11, ← hA21, A.fromBlocks_toBlocks]] at hB'
    rw [hB', hB'0] at hP_mat
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hcoord0 (i : Fin (Module.finrank K W')) : b.repr (P.mulVecLin v) (.inr i) = 0 := by
        rw [← LinearMap.toMatrix_mulVec_repr b b P.mulVecLin v, Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hP_mat]; rcases j with j | j <;> simp
      have hsum_inr : (∑ i : Fin (Module.finrank K W'),
          b.repr (P.mulVecLin v) (.inr i) • b (.inr i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcoord0 i, zero_smul]
      rw [← b.sum_repr (P.mulVecLin v), Fintype.sum_sum_type, hsum_inr, add_zero]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (by rw [hb_inl k]; exact LinearMap.mem_range_self _ _)
    · rintro _ ⟨w, rfl⟩
      exact ⟨Φ₀.mulVecLin w, by rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hPΦ₀]⟩
  let Wc : Submodule K (n → K) := LinearMap.range (1 - P).mulVecLin
  have hcompl_P : IsCompl W Wc := by
    rw [← hrange_P, isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
      have h1 := congrArg P.mulVecLin hz.symm
      rwa [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hP_idem, ← LinearMap.comp_apply,
        ← Matrix.mulVecLin_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self,
        Matrix.mulVecLin_zero, LinearMap.zero_apply] at h1
    · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x; rw [Submodule.mem_sup]
      exact ⟨P.mulVecLin x, ⟨x, rfl⟩, (1 - P).mulVecLin x, ⟨x, rfl⟩, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          add_sub_cancel]⟩
  have hWc_fin : Module.finrank K Wc = Fintype.card n - Fintype.card r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl_P
    rw [hW_fin, Module.finrank_fintype_fun_eq_card] at hsum; omega
  let d := Fintype.card n - Fintype.card r
  let bc : Module.Basis (Fin d) K Wc := (Module.finBasis K Wc).reindex (finCongr hWc_fin)
  let Φc : Matrix n (Fin d) K := Matrix.of fun i j ↦ (bc j : n → K) i
  have hWc_inv : ∀ x ∈ Wc, M.mulVecLin x ∈ Wc := by
    rintro x ⟨y, rfl⟩; exact ⟨M.mulVecLin y, by simpa only [Matrix.mulVecLin_mul,
      LinearMap.comp_apply] using (congrArg (fun Z : Matrix n n K ↦ Z.mulVecLin y) (by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hPM] :
          M * (1 - P) = (1 - P) * M)).symm⟩
  let Ωc : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix bc bc (M.mulVecLin.restrict hWc_inv)
  have hMΦc : M * Φc = Φc * Ωc := by
    ext i j
    have hcol : M.mulVecLin (bc j : n → K) = ∑ k, Ωc k j • (bc k : n → K) := by
      have h1 : (M.mulVecLin.restrict hWc_inv) (bc j) = ∑ k, Ωc k j • bc k :=
        (bc.sum_repr _).symm.trans (Finset.sum_congr rfl fun k _ ↦ by
          congr 1; simp [Ωc, LinearMap.toMatrix_apply])
      simpa using congrArg (fun v : Wc ↦ (v : n → K)) h1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (M.mulVecLin (bc j : n → K)) i = _; rw [hcol, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Φc, smul_eq_mul, mul_comm]
  let bW : Module.Basis r K W := (Pi.basisFun K r).map (LinearEquiv.ofInjective Φ₀.mulVecLin hInj)
  let bAll : Module.Basis (r ⊕ Fin d) K (n → K) :=
    (bW.prod bc).map (Submodule.prodEquivOfIsCompl W Wc hcompl_P)
  have hbAll_inl (k : r) : bAll (.inl k) = Φ₀.col k := by
    simp only [bAll, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero,
      add_zero, bW, Pi.basisFun_apply]
    change Φ₀.mulVecLin (Pi.single k 1) = Φ₀.col k; simp
  have hbAll_inr (k : Fin d) : bAll (.inr k) = Φc.col k := by
    simp only [bAll, Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero,
      zero_add]; rfl
  let eAll : (r ⊕ Fin d → K) ≃ₗ[K] (n → K) :=
    (bAll.equiv (Pi.basisFun K (r ⊕ Fin d)) (Equiv.refl _)).symm
  have hbAll_eq : (fromCols Φ₀ Φc).mulVecLin = eAll.toLinearMap := by
    ext k i
    have hcol_k : (fromCols Φ₀ Φc) *ᵥ Pi.single k 1 = bAll k := by
      rcases k with k | k
      exacts [by rw [hbAll_inl k]; ext l; simp [Matrix.mulVec, dotProduct, fromCols,
        Pi.single_apply], by rw [hbAll_inr k]; ext l; simp [Matrix.mulVec, dotProduct, fromCols,
        Pi.single_apply]]
    have hek : eAll (Pi.single k 1) = bAll k := by
      change (bAll.equiv (Pi.basisFun K (r ⊕ Fin d)) (Equiv.refl _)).symm (Pi.single k 1) = bAll k
      rw [← Pi.basisFun_apply K (r ⊕ Fin d) k, LinearEquiv.symm_apply_eq, Module.Basis.equiv_apply]
      simp [Pi.basisFun_apply]
    change (fromCols Φ₀ Φc).mulVecLin (Pi.single k 1) i = eAll (Pi.single k 1) i
    rw [Matrix.mulVecLin_apply, hcol_k, hek]
  let Ψ : Matrix (r ⊕ Fin d) n K := LinearMap.toMatrix' eAll.symm.toLinearMap
  let Ψ₀ : Matrix r n K := Matrix.of fun i j ↦ Ψ (.inl i) j
  let Ψc : Matrix (Fin d) n K := Matrix.of fun i j ↦ Ψ (.inr i) j
  have hΨ_eq : Ψ = fromRows Ψ₀ Ψc := by ext (i | i) j <;> rfl
  have hΨ_left : Ψ * fromCols Φ₀ Φc = 1 := by
    rw [← Matrix.mulVecLin_inj, Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
      LinearMap.mulVecLin_toMatrix', hbAll_eq]; ext v; simp
  have hΨ_right : fromCols Φ₀ Φc * Ψ = 1 := by
    rw [← Matrix.mulVecLin_inj, Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
      LinearMap.mulVecLin_toMatrix', hbAll_eq]; ext v; simp
  have hΨ₀Φ₀ : Ψ₀ * Φ₀ = 1 := by
    ext i j; simpa [hΨ_eq, fromRows_mul_fromCols, Matrix.one_apply] using
      congrFun (congrFun hΨ_left (.inl i)) (.inl j)
  have hΨ₀Φc : Ψ₀ * Φc = 0 := by
    ext i j; simpa [hΨ_eq, fromRows_mul_fromCols] using
      congrFun (congrFun hΨ_left (.inl i)) (.inr j)
  have hΨcΦ₀ : Ψc * Φ₀ = 0 := by
    ext i j; simpa [hΨ_eq, fromRows_mul_fromCols] using
      congrFun (congrFun hΨ_left (.inr i)) (.inl j)
  have hΨcΦc : Ψc * Φc = 1 := by
    ext i j; simpa [hΨ_eq, fromRows_mul_fromCols, Matrix.one_apply] using
      congrFun (congrFun hΨ_left (.inr i)) (.inr j)
  have hsim : Ψ * M * fromCols Φ₀ Φc = fromBlocks Ω₀ 0 0 Ωc := by
    rw [Matrix.mul_assoc, hΨ_eq, mul_fromCols, hMΦ, hMΦc, fromRows_mul_fromCols,
      ← Matrix.mul_assoc, hΨ₀Φ₀, Matrix.one_mul, ← Matrix.mul_assoc, hΨ₀Φc, Matrix.zero_mul,
      ← Matrix.mul_assoc, hΨcΦ₀, Matrix.zero_mul, ← Matrix.mul_assoc, hΨcΦc, Matrix.one_mul]
  have hcard_eq : Fintype.card (r ⊕ Fin d) = Fintype.card n := by
    simp only [Fintype.card_sum, Fintype.card_fin, d]; omega
  have hM_char : M.charpoly = Ω₀.charpoly * Ωc.charpoly := by
    have hc : (Ψ * M * fromCols Φ₀ Φc).charpoly = (fromCols Φ₀ Φc * (Ψ * M)).charpoly := by
      rw [Matrix.charpoly_mul_comm_of_le (Ψ * M) (fromCols Φ₀ Φc) hcard_eq.symm.le]; simp [hcard_eq]
    rw [hsim, show fromCols Φ₀ Φc * (Ψ * M) = M from by
      rw [← Matrix.mul_assoc, hΨ_right, Matrix.one_mul], Matrix.charpoly_fromBlocks_zero₂₁] at hc
    exact hc.symm
  have hΩc_eq : Ωc.charpoly = Q := by
    rw [hMQ] at hM_char; exact (mul_left_cancel₀ Ω₀.charpoly_monic.ne_zero hM_char).symm
  exact ⟨Φc, Ωc, Ψ₀, Ψc, hΨ₀Φ₀, hΨcΦc, hΨ₀Φc, hΨcΦ₀, by
    rwa [hΨ_eq, fromCols_mul_fromRows] at hΨ_right, hMΦc, hΩc_eq ▸ hcop⟩

end ComplementaryBasis

end Matrix
