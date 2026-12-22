module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Kronecker Products, Sums, and Differences: Homogenized Reversal and Split Formulas

Bivariate homogenized reversal polynomials (`Polynomial.homogenizeRev`) and split-spectrum
root-product factorizations for the characteristic polynomials of Kronecker products `A ⊗ₖ B`,
Kronecker sums `A.kroneckerSum B`, and Kronecker differences `A ⊗ₖ 1 - 1 ⊗ₖ B` over integral
domains, proved via upper triangularization over the algebraic closure of the fraction field.

## Main declarations

* `Polynomial.homogenizeRev`, `Polynomial.homogenizeRev_def`, `Polynomial.coeff_homogenizeRev`,
  `Polynomial.homogenizeRev_zero`, `Polynomial.natDegree_homogenizeRev_le`,
  `Polynomial.map_homogenizeRev`, `Polynomial.eval_C_homogenizeRev`,
  `Polynomial.eval_C_homogenizeRev_reflect`: bivariate homogenized reversal polynomial in `R[X][X]`
  and its evaluation and functoriality API.
* `Matrix.charpoly_kronecker_of_splits`, `Matrix.charpoly_kroneckerSum_of_splits`,
  `Matrix.charpoly_kronecker_sub_of_splits`: split root-product factorizations for Kronecker
  products, Kronecker sums, and Kronecker differences over arbitrary integral domains.

## References

* Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti,
  *Material-separating regularizer for multi-energy X-ray tomography*, arXiv:2107.03535 (2021)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Bivariate homogenized reversal polynomial -/

namespace Polynomial

section Semiring
variable {R S : Type*} [Semiring R] [Semiring S]

/-- For a degree bound `q : ℕ` and `P : R[X]`, `Polynomial.homogenizeRev q P : R[X][X]` is the
polynomial `∑ k ∈ Finset.range (q + 1), C (C (P.coeff k) * X ^ (q - k)) * X ^ k` in the outer
variable with coefficients in `R[X]`. Applied to `P = B.charpolyRev` at `q = Fintype.card n`,
evaluating the outer variable at `C α` produces `B.charpoly.scaleRoots α`. -/
noncomputable def homogenizeRev (q : ℕ) (P : R[X]) : R[X][X] :=
  ∑ k ∈ Finset.range (q + 1), C (C (P.coeff k) * X ^ (q - k)) * X ^ k

/-- Definitional expansion of `Polynomial.homogenizeRev`. -/
theorem homogenizeRev_def (q : ℕ) (P : R[X]) :
    homogenizeRev q P = ∑ k ∈ Finset.range (q + 1), C (C (P.coeff k) * X ^ (q - k)) * X ^ k := by
  rfl

/-- Coefficient formula for `Polynomial.homogenizeRev q P` in degree `k`. -/
@[simp, grind =]
theorem coeff_homogenizeRev (q : ℕ) (P : R[X]) (k : ℕ) :
    (homogenizeRev q P).coeff k =
      if k ≤ q then C (P.coeff k) * X ^ (q - k) else 0 := by
  rw [homogenizeRev_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Homogenizing the zero polynomial yields `0`. -/
@[simp, grind =] theorem homogenizeRev_zero (q : ℕ) : homogenizeRev q (0 : R[X]) = 0 := by
  ext k; simp

/-- The outer degree of `Polynomial.homogenizeRev q P` is at most `q`. -/
theorem natDegree_homogenizeRev_le (q : ℕ) (P : R[X]) :
    (homogenizeRev q P).natDegree ≤ q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_homogenizeRev, ite_eq_right (not_le_of_gt hk)]

/-- `Polynomial.homogenizeRev` commutes with coefficient ring homomorphisms. -/
theorem map_homogenizeRev (φ : R →+* S) (q : ℕ) (P : R[X]) :
    (homogenizeRev q P).map (Polynomial.mapRingHom φ) = homogenizeRev q (P.map φ) := by
  ext k
  rw [coeff_map, coeff_homogenizeRev, coeff_homogenizeRev]
  split_ifs with hk
  · simp
  · simp

end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Evaluating `homogenizeRev q P` at `C α` yields `∑ k ∈ range (q + 1), C (P.coeff k * α ^ k) *
X ^ (q - k)`. -/
theorem eval_C_homogenizeRev (q : ℕ) (P : R[X]) (α : R) :
    (homogenizeRev q P).eval (C α) =
      ∑ k ∈ Finset.range (q + 1), C (P.coeff k * α ^ k) * X ^ (q - k) := by
  rw [homogenizeRev_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, C_mul, C_pow]
  ring

/-- Evaluating `homogenizeRev q (P.reflect q)` at `C α` for `P.natDegree ≤ q` recovers
`P.scaleRoots α` when `P.natDegree = q`. -/
theorem eval_C_homogenizeRev_reflect (q : ℕ) (P : R[X]) (α : R) :
    (homogenizeRev q (P.reflect q)).eval (C α) =
      ∑ j ∈ Finset.range (q + 1), C (P.coeff j * α ^ (q - j)) * X ^ j := by
  rw [eval_C_homogenizeRev, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : q + 1 - 1 - j = q - j := Nat.succ_sub_one q ▸ rfl
  rw [hsub, coeff_reflect, revAt_le (Nat.sub_le q j), Nat.sub_sub_self hj']

end CommSemiring

end Polynomial

namespace Matrix

open Polynomial
open scoped Kronecker

/-! ### 2. Split root-product formulas for Kronecker products, sums, and differences -/

section UpperTriangularHelpers

private def colElimUnitVal {K : Type*} [Field K] {d : ℕ} (w : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦ Fin.cases (w i) (fun j' ↦ if i = j'.succ then 1 else 0) j

private def colElimUnitInv {K : Type*} [Field K] {d : ℕ} (w : Fin (d + 1) → K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (w 0)⁻¹ (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (-w i'.succ * (w 0)⁻¹) (fun j' ↦ if i' = j' then 1 else 0) j) i

private def colElimUnit {K : Type*} [Field K] {d : ℕ} {w : Fin (d + 1) → K} (hw0 : w 0 ≠ 0) :
    (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ where
  val := colElimUnitVal w
  inv := colElimUnitInv w
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [colElimUnitVal, colElimUnitInv, mul_inv_cancel₀ hw0, (Fin.succ_ne_zero _).symm]
    · simp [colElimUnitVal, colElimUnitInv, (Fin.succ_ne_zero _).symm]
    · simp only [colElimUnitVal, colElimUnitInv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Fin.succ_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply, Fin.succ_ne_zero]; ring
    · simp [colElimUnitVal, colElimUnitInv, Matrix.one_apply, Fin.succ_inj]
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [colElimUnitVal, colElimUnitInv, inv_mul_cancel₀ hw0]
    · simp [colElimUnitVal, colElimUnitInv, (Fin.succ_ne_zero _).symm]
    · simp only [colElimUnitVal, colElimUnitInv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.one_apply, Fin.succ_ne_zero, mul_assoc, inv_mul_cancel₀ hw0, mul_one]; ring
    · simp [colElimUnitVal, colElimUnitInv, Matrix.one_apply, Fin.succ_inj,
        (Fin.succ_ne_zero _).symm]

private def liftBlockFinSucc {K : Type*} [Zero K] [One K] {d : ℕ}
    (X : Matrix (Fin d) (Fin d) K) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ X i' j') j) i

private lemma liftBlockFinSucc_mul {K : Type*} [Semiring K] {d : ℕ}
    (X Y : Matrix (Fin d) (Fin d) K) :
    liftBlockFinSucc X * liftBlockFinSucc Y = liftBlockFinSucc (X * Y) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftBlockFinSucc, Matrix.mul_apply]

private lemma liftBlockFinSucc_one {K : Type*} [Zero K] [One K] {d : ℕ} :
    liftBlockFinSucc (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [liftBlockFinSucc, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

private lemma exists_upperTriangular_fin {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) K),
      ∃ P : (Matrix (Fin d) (Fin d) K)ˣ, (P.val * M * P⁻¹.val).IsUpperTriangular := by
  intro d
  induction d with
  | zero => exact fun _ ↦ ⟨1, fun i _ _ ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro M
    have hcard : Multiset.card M.charpoly.roots = d + 1 := by
      rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots, charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    have hne : M.charpoly.roots ≠ 0 := fun h0 ↦ by simp [h0] at hcard
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
    have hdet : (scalar (Fin (d + 1)) μ - M).det = 0 := by
      rw [← eval_charpoly]; exact Polynomial.isRoot_of_mem_roots hμ
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv : M *ᵥ v = μ • v := by
      have hsub : scalar (Fin (d + 1)) μ *ᵥ v = M *ᵥ v :=
        sub_eq_zero.mp (by rwa [sub_mulVec] at hv_ker)
      rw [← hsub]; ext i; simp [scalar_apply]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, v k₀ ≠ 0 := Function.ne_iff.mp hv_ne
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 k₀
    let Sval : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K).submatrix σ id
    have hσ_mul : Sval * Sval = 1 := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [Sval, Matrix.one_apply, σ]
      · exact fun b _ hb ↦ by simp [Sval, Matrix.one_apply, Ne.symm hb]
      · simp
    let B : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ :=
      ⟨Sval, Sval, hσ_mul, hσ_mul⟩ * colElimUnit (w := v ∘ σ) (by simpa [σ] using hk₀)
    let Binv : Matrix (Fin (d + 1)) (Fin (d + 1)) K := (B⁻¹ : (Matrix _ _ K)ˣ).val
    have hMBcol0 : ∀ i, (M * B.val) i 0 = μ * B.val i 0 := fun i ↦ by
      have hBi : ∀ r, B.val r 0 = v r := fun r ↦ by
        change (Sval * colElimUnitVal (v ∘ σ)) r 0 = v r
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
        · simp [Sval, colElimUnitVal, σ, Matrix.one_apply]
        · exact fun b _ hb ↦ by simp [Sval, Ne.symm hb]
        · simp
      rw [Matrix.mul_apply]; simp_rw [hBi]; simpa [mulVec, dotProduct] using congr_fun hv i
    have hBconj_col0 : ∀ i : Fin d, (Binv * M * B.val) i.succ 0 = 0 := fun i ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hMBcol0, ← mul_assoc, mul_comm _ μ, mul_assoc]
      rw [← Finset.mul_sum, ← Matrix.mul_apply, show Binv * B.val = 1 from B.inv_mul]
      simp [Fin.succ_ne_zero]
    obtain ⟨U, hU⟩ := ih ((Binv * M * B.val).submatrix Fin.succ Fin.succ)
    let Uval : Matrix (Fin d) (Fin d) K := U.val
    let Uinv : Matrix (Fin d) (Fin d) K := (U⁻¹ : (Matrix (Fin d) (Fin d) K)ˣ).val
    let Uext : (Matrix (Fin (d + 1)) (Fin (d + 1)) K)ˣ :=
      ⟨liftBlockFinSucc Uval, liftBlockFinSucc Uinv,
       by rw [liftBlockFinSucc_mul, show Uval * Uinv = 1 from U.mul_inv, liftBlockFinSucc_one],
       by rw [liftBlockFinSucc_mul, show Uinv * Uval = 1 from U.inv_mul, liftBlockFinSucc_one]⟩
    refine ⟨Uext * B⁻¹, fun i j hij ↦ ?_⟩
    rw [show (Uext * B⁻¹).val = liftBlockFinSucc Uval * Binv from rfl,
      show ((Uext * B⁻¹)⁻¹ : (Matrix _ _ K)ˣ).val = B.val * liftBlockFinSucc Uinv by
        rw [_root_.mul_inv_rev]; rfl]
    have hassoc : liftBlockFinSucc Uval * Binv * M * (B.val * liftBlockFinSucc Uinv) =
        liftBlockFinSucc Uval * (Binv * M * B.val) * liftBlockFinSucc Uinv := by
      simp [Matrix.mul_assoc]
    rw [hassoc]
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have h0 : (liftBlockFinSucc Uval * (Binv * M * B.val)) i'.succ 0 = 0 := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftBlockFinSucc, hBconj_col0]
        rw [Matrix.mul_apply, Fin.sum_univ_succ, h0]
        simp [liftBlockFinSucc]
      | succ j' =>
        have hinner : ∀ k : Fin d,
            (liftBlockFinSucc Uval * (Binv * M * B.val)) i'.succ k.succ =
              (Uval * (Binv * M * B.val).submatrix Fin.succ Fin.succ) i' k := fun k ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [liftBlockFinSucc, Matrix.mul_apply]
        have hsub :
            (liftBlockFinSucc Uval * (Binv * M * B.val) * liftBlockFinSucc Uinv) i'.succ j'.succ =
              (Uval * (Binv * M * B.val).submatrix Fin.succ Fin.succ * Uinv) i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp_rw [hinner]
          simp [liftBlockFinSucc, Matrix.mul_apply]
        rw [hsub]
        exact hU (Fin.succ_lt_succ_iff.mp hij)

private lemma charpoly_unit_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    (P.val * M * (P⁻¹ : (Matrix n n R)ˣ).val).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]

private lemma roots_of_isUpperTriangular {n K : Type*} [Fintype n] [LinearOrder n]
    [CommRing K] [IsDomain K] {T : Matrix n n K} (hT : T.IsUpperTriangular) :
    T.charpoly.roots = Finset.univ.val.map fun i ↦ T i i := by
  rw [Matrix.charpoly_of_isUpperTriangular T hT]
  have hprod : (∏ i : n, (X - C (T i i))) =
      ((Finset.univ.val.map fun i : n ↦ T i i).map fun a ↦ X - C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

private lemma isUpperTriangular_reindex_toLex_kronecker {p q : ℕ} {R : Type*} [MulZeroClass R]
    {T₁ : Matrix (Fin p) (Fin p) R} {T₂ : Matrix (Fin q) (Fin q) R}
    (h₁ : T₁.IsUpperTriangular) (h₂ : T₂.IsUpperTriangular) :
    ((T₁ ⊗ₖ T₂).reindex toLex toLex).IsUpperTriangular := by
  intro i j hij
  have hij' : j < i := hij
  change (T₁ ⊗ₖ T₂) (ofLex i) (ofLex j) = 0
  rw [kronecker_apply]
  rcases Prod.Lex.lt_iff.mp hij' with hlt | ⟨_, hlt⟩
  · have h0 : T₁ (ofLex i).1 (ofLex j).1 = 0 := h₁ hlt
    rw [h0, zero_mul]
  · have h0 : T₂ (ofLex i).2 (ofLex j).2 = 0 := h₂ hlt
    rw [h0, mul_zero]

private lemma isUpperTriangular_reindex_toLex_kroneckerSum {p q : ℕ} {R : Type*} [Semiring R]
    {T₁ : Matrix (Fin p) (Fin p) R} {T₂ : Matrix (Fin q) (Fin q) R}
    (h₁ : T₁.IsUpperTriangular) (h₂ : T₂.IsUpperTriangular) :
    ((T₁.kroneckerSum T₂).reindex toLex toLex).IsUpperTriangular := by
  intro i j hij
  rw [kroneckerSum_def]
  have hA := isUpperTriangular_reindex_toLex_kronecker h₁
    (blockTriangular_one : (1 : Matrix (Fin q) (Fin q) R).IsUpperTriangular) hij
  have hB := isUpperTriangular_reindex_toLex_kronecker
    (blockTriangular_one : (1 : Matrix (Fin p) (Fin p) R).IsUpperTriangular) h₂ hij
  change ((T₁ ⊗ₖ 1).reindex toLex toLex) i j + ((1 ⊗ₖ T₂).reindex toLex toLex) i j = 0
  rw [hA, hB, add_zero]

private lemma prod_map_product_map {α β α' β' M : Type*} [CommMonoid M]
    (s : Multiset α) (t : Multiset β) (f : α → α') (g : β → β') (h : α' × β' → M) :
    (((s.map f) ×ˢ (t.map g)).map h).prod =
      ((s ×ˢ t).map fun ab ↦ h (f ab.1, g ab.2)).prod := by
  rw [Multiset.prod_map_product_eq_prod_prod, Multiset.prod_map_product_eq_prod_prod]
  simp [Multiset.map_map]

private lemma fin_prod_lex_charpoly_eq_multiset_prod {p q : ℕ} {K : Type*} [CommRing K]
    (f : K → K → K) (d₁ : Fin p → K) (d₂ : Fin q → K) :
    (∏ ij : Fin p ×ₗ Fin q, (X - C (f (d₁ (ofLex ij).1) (d₂ (ofLex ij).2)))) =
      (((Finset.univ.val.map d₁) ×ˢ (Finset.univ.val.map d₂)).map
        fun ab : K × K ↦ X - C (f ab.1 ab.2)).prod := by
  rw [← Equiv.prod_comp toLex, Fintype.prod_prod_type, prod_map_product_map,
    Multiset.prod_map_product_eq_prod_prod]
  rfl

private lemma exists_upperTriangular_reindex_fin {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] [IsAlgClosed K] (A : Matrix m m K) :
    ∃ (T : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K)
      (P : (Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K)ˣ),
      T.IsUpperTriangular ∧ T.charpoly = A.charpoly ∧
      P.val * A.reindex (Fintype.equivFin m) (Fintype.equivFin m) *
        (P⁻¹ : (Matrix _ _ K)ˣ).val = T := by
  obtain ⟨P, hP⟩ := exists_upperTriangular_fin (Fintype.card m)
    (A.reindex (Fintype.equivFin m) (Fintype.equivFin m))
  exact ⟨_, P, hP,
    (charpoly_unit_conj P _).trans (charpoly_reindex (Fintype.equivFin m) A), rfl⟩

private lemma charpoly_kronecker_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 * pq.2)).prod := by
  obtain ⟨T₁, P, hP, hcpA, hPA⟩ := exists_upperTriangular_reindex_fin A
  obtain ⟨T₂, Q, hQ, hcpB, hQB⟩ := exists_upperTriangular_reindex_fin B
  let PQ : (Matrix (Fin (Fintype.card m) × Fin (Fintype.card n))
      (Fin (Fintype.card m) × Fin (Fintype.card n)) K)ˣ :=
    ⟨P.val ⊗ₖ Q.val, (P⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (Q⁻¹ : (Matrix _ _ K)ˣ).val,
     by rw [← mul_kronecker_mul, P.mul_inv, Q.mul_inv, one_kronecker_one],
     by rw [← mul_kronecker_mul, P.inv_mul, Q.inv_mul, one_kronecker_one]⟩
  have hconj : PQ.val * ((A ⊗ₖ B).reindex
      ((Fintype.equivFin m).prodCongr (Fintype.equivFin n))
      ((Fintype.equivFin m).prodCongr (Fintype.equivFin n))) *
      (PQ⁻¹ : (Matrix _ _ K)ˣ).val = T₁ ⊗ₖ T₂ := by
    rw [show (A ⊗ₖ B).reindex _ _ =
      A.reindex (Fintype.equivFin m) (Fintype.equivFin m) ⊗ₖ
        B.reindex (Fintype.equivFin n) (Fintype.equivFin n) from rfl]
    change (P.val ⊗ₖ Q.val) * _ *
      ((P⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (Q⁻¹ : (Matrix _ _ K)ˣ).val) = T₁ ⊗ₖ T₂
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hPA, hQB]
  rw [← charpoly_reindex ((Fintype.equivFin m).prodCongr (Fintype.equivFin n)) (A ⊗ₖ B),
    ← charpoly_unit_conj PQ, hconj, ← charpoly_reindex toLex (T₁ ⊗ₖ T₂),
    Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_reindex_toLex_kronecker hP hQ),
    ← hcpA, ← hcpB, roots_of_isUpperTriangular hP, roots_of_isUpperTriangular hQ]
  simpa [reindex_apply, kronecker_apply] using
    fin_prod_lex_charpoly_eq_multiset_prod (· * ·) (fun i ↦ T₁ i i) (fun j ↦ T₂ j j)

private lemma charpoly_kroneckerSum_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A.kroneckerSum B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 + pq.2)).prod := by
  obtain ⟨T₁, P, hP, hcpA, hPA⟩ := exists_upperTriangular_reindex_fin A
  obtain ⟨T₂, Q, hQ, hcpB, hQB⟩ := exists_upperTriangular_reindex_fin B
  let PQ : (Matrix (Fin (Fintype.card m) × Fin (Fintype.card n))
      (Fin (Fintype.card m) × Fin (Fintype.card n)) K)ˣ :=
    ⟨P.val ⊗ₖ Q.val, (P⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (Q⁻¹ : (Matrix _ _ K)ˣ).val,
     by rw [← mul_kronecker_mul, P.mul_inv, Q.mul_inv, one_kronecker_one],
     by rw [← mul_kronecker_mul, P.inv_mul, Q.inv_mul, one_kronecker_one]⟩
  have hsum_reindex : (A.kroneckerSum B).reindex
      ((Fintype.equivFin m).prodCongr (Fintype.equivFin n))
      ((Fintype.equivFin m).prodCongr (Fintype.equivFin n)) =
      (A.reindex (Fintype.equivFin m) (Fintype.equivFin m)).kroneckerSum
        (B.reindex (Fintype.equivFin n) (Fintype.equivFin n)) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerSum_apply]
  have hconj : PQ.val * ((A.reindex (Fintype.equivFin m) (Fintype.equivFin m)).kroneckerSum
      (B.reindex (Fintype.equivFin n) (Fintype.equivFin n))) *
      (PQ⁻¹ : (Matrix _ _ K)ˣ).val = T₁.kroneckerSum T₂ := by
    rw [kroneckerSum_def, kroneckerSum_def]
    change (P.val ⊗ₖ Q.val) * (_ + _) *
      ((P⁻¹ : (Matrix _ _ K)ˣ).val ⊗ₖ (Q⁻¹ : (Matrix _ _ K)ˣ).val) = T₁ ⊗ₖ 1 + 1 ⊗ₖ T₂
    rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Q.mul_inv,
      Matrix.mul_one, P.mul_inv, hPA, hQB]
  rw [← charpoly_reindex ((Fintype.equivFin m).prodCongr (Fintype.equivFin n)) (A.kroneckerSum B),
    hsum_reindex, ← charpoly_unit_conj PQ, hconj, ← charpoly_reindex toLex (T₁.kroneckerSum T₂),
    Matrix.charpoly_of_isUpperTriangular _ (isUpperTriangular_reindex_toLex_kroneckerSum hP hQ),
    ← hcpA, ← hcpB, roots_of_isUpperTriangular hP, roots_of_isUpperTriangular hQ]
  simpa [reindex_apply, kroneckerSum_apply] using
    fin_prod_lex_charpoly_eq_multiset_prod (· + ·) (fun i ↦ T₁ i i) (fun j ↦ T₂ j j)

private lemma charpoly_kronecker_sub_of_isAlgClosed {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K] [IsAlgClosed K]
    (A : Matrix m m K) (B : Matrix n n K) :
    (A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 - pq.2)).prod := by
  have hsub : A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B = A.kroneckerSum (-B) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hik : i = k <;> simp [kroneckerSum_apply, Matrix.one_apply, sub_eq_add_neg, hik]
  have hneg_roots : (-B).charpoly.roots = B.charpoly.roots.map Neg.neg := by
    have haeval : (-B : Matrix n n K) = aeval B (-X : K[X]) := by simp
    have hcp : (-B).charpoly = ((B.charpoly.roots.map Neg.neg).map fun μ ↦ X - C μ).prod := by
      rw [haeval, charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) (-X),
        Multiset.map_map]
      simp
    rw [hcp, roots_multiset_prod_X_sub_C]
  rw [hsub, charpoly_kroneckerSum_of_isAlgClosed, hneg_roots]
  have hid : A.charpoly.roots = A.charpoly.roots.map id := (Multiset.map_id' _).symm
  conv_lhs => rw [hid]
  rw [prod_map_product_map]
  simp [sub_eq_add_neg]

end UpperTriangularHelpers

section SplitsDomain

private noncomputable def domainAlgClosureHom (K : Type*) [CommRing K] [IsDomain K] :
    K →+* AlgebraicClosure (FractionRing K) :=
  (algebraMap (FractionRing K) _).comp (algebraMap K (FractionRing K))

private lemma domainAlgClosureHom_injective (K : Type*) [CommRing K] [IsDomain K] :
    Function.Injective (domainAlgClosureHom K) :=
  (algebraMap (FractionRing K) _).injective.comp (IsFractionRing.injective K (FractionRing K))

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [CommRing K] [IsDomain K]

private lemma map_roots_prod_X_sub_C {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits)
    (opK : K → K → K)
    (opL : AlgebraicClosure (FractionRing K) → AlgebraicClosure (FractionRing K) →
      AlgebraicClosure (FractionRing K))
    (hop : ∀ a b, domainAlgClosureHom K (opK a b) =
      opL (domainAlgClosureHom K a) (domainAlgClosureHom K b)) :
    ((((A.map (domainAlgClosureHom K)).charpoly.roots ×ˢ
        (B.map (domainAlgClosureHom K)).charpoly.roots).map
        fun pq ↦ X - C (opL pq.1 pq.2)).prod) =
      (((A.charpoly.roots ×ˢ B.charpoly.roots).map
        fun pq : K × K ↦ X - C (opK pq.1 pq.2)).prod).map (domainAlgClosureHom K) := by
  rw [charpoly_map, charpoly_map,
    hA.roots_map_of_injective (domainAlgClosureHom_injective K),
    hB.roots_map_of_injective (domainAlgClosureHom_injective K),
    prod_map_product_map, Polynomial.map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun pq _ ↦ by simp [hop])

/-- Over an integral domain `K`, if `A.charpoly` and `B.charpoly` split, the characteristic
polynomial of `A ⊗ₖ B` is the product of `X - C (α * β)` over all pairs `(α, β)` of roots of
`A.charpoly` and `B.charpoly` counted with algebraic multiplicity. -/
theorem charpoly_kronecker_of_splits {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A ⊗ₖ B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 * pq.2)).prod := by
  apply Polynomial.map_injective (domainAlgClosureHom K) (domainAlgClosureHom_injective K)
  have hkron : (A ⊗ₖ B).map (domainAlgClosureHom K) =
      A.map (domainAlgClosureHom K) ⊗ₖ B.map (domainAlgClosureHom K) := by ext ⟨_, _⟩ ⟨_, _⟩; simp
  rw [← charpoly_map, hkron, charpoly_kronecker_of_isAlgClosed,
    map_roots_prod_X_sub_C hA hB (· * ·) (· * ·) (map_mul _)]

/-- Over an integral domain `K`, if `A.charpoly` and `B.charpoly` split, the characteristic
polynomial of the Kronecker sum `A.kroneckerSum B = A ⊗ₖ 1 + 1 ⊗ₖ B` is the product of
`X - C (α + β)` over all pairs `(α, β)` of roots of `A.charpoly` and `B.charpoly`. -/
theorem charpoly_kroneckerSum_of_splits {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A.kroneckerSum B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 + pq.2)).prod := by
  apply Polynomial.map_injective (domainAlgClosureHom K) (domainAlgClosureHom_injective K)
  have hsum : (A.kroneckerSum B).map (domainAlgClosureHom K) =
      (A.map (domainAlgClosureHom K)).kroneckerSum (B.map (domainAlgClosureHom K)) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [kroneckerSum_apply, apply_ite (domainAlgClosureHom K)]
  rw [← charpoly_map, hsum, charpoly_kroneckerSum_of_isAlgClosed,
    map_roots_prod_X_sub_C hA hB (· + ·) (· + ·) (map_add _)]

/-- Over an integral domain `K`, if `A.charpoly` and `B.charpoly` split, the characteristic
polynomial of `A ⊗ₖ 1 - 1 ⊗ₖ B` is the product of `X - C (α - β)` over all pairs `(α, β)` of roots
of `A.charpoly` and `B.charpoly`. -/
theorem charpoly_kronecker_sub_of_splits {A : Matrix m m K} {B : Matrix n n K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B).charpoly =
      ((A.charpoly.roots ×ˢ B.charpoly.roots).map fun pq ↦ X - C (pq.1 - pq.2)).prod := by
  apply Polynomial.map_injective (domainAlgClosureHom K) (domainAlgClosureHom_injective K)
  have hsub : (A ⊗ₖ (1 : Matrix n n K) - (1 : Matrix m m K) ⊗ₖ B).map (domainAlgClosureHom K) =
      A.map (domainAlgClosureHom K) ⊗ₖ 1 - 1 ⊗ₖ B.map (domainAlgClosureHom K) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.one_apply, apply_ite (domainAlgClosureHom K)]
  rw [← charpoly_map, hsub, charpoly_kronecker_sub_of_isAlgClosed,
    map_roots_prod_X_sub_C hA hB (· - ·) (· - ·) (map_sub _)]

end SplitsDomain

end Matrix
