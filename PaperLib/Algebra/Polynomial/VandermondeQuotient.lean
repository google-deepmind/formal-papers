module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Polynomial Vandermonde Quotients and Block Elimination

This module establishes regularity of the generic Vandermonde determinant over arbitrary
commutative rings, defines the ascending-order polynomial Vandermonde quotient on top of
`TauCeti.bialternantMatrix` and `TauCeti.bialternantQuotient`, proves its uniqueness, symmetry,
base-change functoriality, degree vanishing, and specialization properties, and proves the
block-column Vandermonde row-elimination determinant identity.

## Main declarations

* `Matrix.isRegular_det_vandermonde_X`: the generic Vandermonde determinant
  `\det(X_c^r)` is a regular element (non-zero-divisor) in `B[X_0, \dots, X_{n - 1}]` for every
  commutative ring `B` and `n : ℕ`.
* `Matrix.blockVandermondeMatrix`, `Matrix.blockVandermondeMatrix_def`,
  `Matrix.blockVandermondeMatrix_apply`, `Matrix.elimVandermondeMatrix`,
  `Matrix.elimVandermondeMatrix_def`, `Matrix.elimVandermondeMatrix_apply`,
  `Matrix.det_blockVandermondeMatrix`: block-column Vandermonde matrices and the
  determinant-preserving row-elimination identity reducing an `(m + k + 1) × (m + k + 1)`
  Vandermonde-column-bordered matrix to an `(m + k) × (m + k)` matrix.
* `Polynomial.vandermondeQuot`, `Polynomial.vandermondeQuot_def`: the polynomial Vandermonde
  quotient `Q(p) \in B[X_0, \dots, X_{n - 1}]` obtained from `TauCeti.bialternantQuotient p` by
  the reversal permutation sign converting the staircase alternant to `\det(X_c^r)`.
* `Polynomial.vandermondeQuot_mul_det_vandermonde`,
  `Polynomial.eq_vandermondeQuot_of_mul_det_vandermonde_eq`: universal divisibility identity
  `Q(p) \cdot V(X) = \det(\mathrm{bialternantMatrix}\ p)` and uniqueness of `Q(p)` over any
  commutative ring `B`.
* `Polynomial.isSymmetric_vandermondeQuot`, `Polynomial.vandermondeQuot_comp_perm`: symmetry of
  `Q(p)` in the variables `X_i` and alternating sign law under permuting `p`.
* `Polynomial.map_vandermondeQuot`: compatibility of `Q(p)` with arbitrary ring homomorphisms
  `B →+* C`.
* `Polynomial.vandermondeQuot_eq_zero_of_eq_zero`,
  `Polynomial.vandermondeQuot_eq_zero_of_degree_lt`,
  `Polynomial.vandermondeQuot_eq_zero_of_natDegree_lt`: vanishing of `Q(p)` when a row vanishes or
  all entries have degree strictly less than `n - 1` (`1 ≤ n`).
* `Polynomial.eval_vandermondeQuot_comp_perm`,
  `Polynomial.eval_vandermondeQuot_mul_det_vandermonde`: specialization of `Q(p)` to `B^n`.
* `Polynomial.vandermondeQuot_int_witness_pos`,
  `Polynomial.vandermondeQuot_int_witness_pos_ne_zero`,
  `Polynomial.vandermondeQuot_int_witness_zero`: explicit integer witnesses for `n = 2`.

## References

* Hoon Hong, Jing Yang, *Subresultant of several univariate polynomials*, arXiv:2112.15370
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Regularity of the generic Vandermonde determinant -/

private theorem isRegular_of_monic_poly {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : p.Monic) : IsRegular p := by
  rw [Commute.isRegular_iff (Commute.all p)]
  intro q₁ q₂ h
  dsimp only at h
  have hsub : p * (q₁ - q₂) = 0 := by rw [mul_sub, sub_eq_zero, h]
  have hlc : (p * (q₁ - q₂)).leadingCoeff = 0 := by
    rw [hsub, Polynomial.leadingCoeff_zero]
  rw [Polynomial.leadingCoeff_monic_mul hp, Polynomial.leadingCoeff_eq_zero, sub_eq_zero] at hlc
  exact hlc

private theorem isRegular_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : IsRegular (e x)) : IsRegular x := by
  refine ⟨fun a b h ↦ e.injective (hx.left ?_), fun a b h ↦ e.injective (hx.right ?_)⟩
  · dsimp only at h ⊢
    rw [← map_mul, h, map_mul]
  · dsimp only at h ⊢
    rw [← map_mul, h, map_mul]

private theorem isRegular_X_sub_X {B : Type*} [CommRing B] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRegular (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) B) := by
  rcases n with _ | m
  · exact Fin.elim0 j
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  have hσj : σ j = 0 := Equiv.swap_apply_right 0 j
  have hσi : σ i ≠ 0 := by
    intro h0
    apply hij
    exact σ.injective (h0.trans hσj.symm)
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hσi
  let e : MvPolynomial (Fin (m + 1)) B ≃+* Polynomial (MvPolynomial (Fin m) B) :=
    (MvPolynomial.renameEquiv B σ).toRingEquiv.trans (MvPolynomial.finSuccEquiv B m).toRingEquiv
  refine isRegular_of_ringEquiv e ?_
  have he : e (MvPolynomial.X j - MvPolynomial.X i) =
      Polynomial.X + Polynomial.C (-MvPolynomial.X k) := by
    change MvPolynomial.finSuccEquiv B m
        (MvPolynomial.renameEquiv B σ (MvPolynomial.X j - MvPolynomial.X i)) = _
    rw [map_sub, MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, MvPolynomial.rename_X, hσj, ← hk, map_sub,
      MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, map_neg, sub_eq_add_neg]
  rw [he]
  exact isRegular_of_monic_poly (Polynomial.monic_X_add_C (-MvPolynomial.X k))

/-- For every commutative ring `B` and `n : ℕ`, the generic Vandermonde determinant
`\det(X_c^r)` is a regular element (non-zero-divisor) in `B[X_0, \dots, X_{n - 1}]`. -/
theorem isRegular_det_vandermonde_X {B : Type*} [CommRing B] (n : ℕ) :
    IsRegular (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_induction _ IsRegular (fun _ _ ha hb ↦ ha.mul hb) isRegular_one ?_
  intro i _
  refine Finset.prod_induction _ IsRegular (fun _ _ ha hb ↦ ha.mul hb) isRegular_one ?_
  intro j hj
  exact isRegular_X_sub_X (ne_of_lt (Finset.mem_Ioi.mp hj))

/-! ### Block-column Vandermonde elimination -/

/-- Given `U : Matrix (Fin m) (Fin (m + k)) A`, `V : Matrix (Fin (k + 1)) (Fin (m + k)) A`, and
`x : A`, `blockVandermondeMatrix U V x` is the `(m + k + 1) × (m + k + 1)` block matrix whose
first `m + k` columns consist of `U` stacked above `V` and whose final column consists of `0`
above `(1, x, \dots, x^k)^{\mathsf{T}}`. -/
@[expose] def blockVandermondeMatrix {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) : Matrix (Fin (m + k + 1)) (Fin (m + k + 1)) A :=
  Matrix.of
    (Fin.append (α := Fin (m + k + 1) → A) (m := m) (n := k + 1)
      (fun i ↦ Fin.snoc (U i) 0) (fun r ↦ Fin.snoc (V r) (x ^ (r : ℕ))))

/-- Definitional unfolding of `Matrix.blockVandermondeMatrix`. -/
theorem blockVandermondeMatrix_def {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) :
    blockVandermondeMatrix U V x =
      Matrix.of
        (Fin.append (α := Fin (m + k + 1) → A) (m := m) (n := k + 1)
          (fun i ↦ Fin.snoc (U i) 0) (fun r ↦ Fin.snoc (V r) (x ^ (r : ℕ)))) :=
  rfl

/-- Entry evaluation of `Matrix.blockVandermondeMatrix`. -/
@[simp, grind =]
theorem blockVandermondeMatrix_apply {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) (i j : Fin (m + k + 1)) :
    blockVandermondeMatrix U V x i j =
      Fin.append (α := Fin (m + k + 1) → A) (m := m) (n := k + 1)
        (fun i' ↦ Fin.snoc (U i') 0) (fun r ↦ Fin.snoc (V r) (x ^ (r : ℕ))) i j :=
  rfl

/-- Given `U : Matrix (Fin m) (Fin (m + k)) A`, `V : Matrix (Fin (k + 1)) (Fin (m + k)) A`, and
`x : A`, `elimVandermondeMatrix U V x` is the `(m + k) × (m + k)` matrix whose top `m` rows are
`U` and whose bottom `k` rows have `(r, c)` entry `x * V r.castSucc c - V r.succ c`. -/
@[expose] def elimVandermondeMatrix {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) : Matrix (Fin (m + k)) (Fin (m + k)) A :=
  Matrix.of
    (Fin.append (α := Fin (m + k) → A) (m := m) (n := k)
      (fun i ↦ U i) (fun r c ↦ x * V r.castSucc c - V r.succ c))

/-- Definitional unfolding of `Matrix.elimVandermondeMatrix`. -/
theorem elimVandermondeMatrix_def {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) :
    elimVandermondeMatrix U V x =
      Matrix.of
        (Fin.append (α := Fin (m + k) → A) (m := m) (n := k)
          (fun i ↦ U i) (fun r c ↦ x * V r.castSucc c - V r.succ c)) :=
  rfl

/-- Entry evaluation of `Matrix.elimVandermondeMatrix`. -/
@[simp, grind =]
theorem elimVandermondeMatrix_apply {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) (i j : Fin (m + k)) :
    elimVandermondeMatrix U V x i j =
      Fin.append (α := Fin (m + k) → A) (m := m) (n := k)
        (fun i' ↦ U i') (fun r c ↦ x * V r.castSucc c - V r.succ c) i j :=
  rfl

private def elimAuxMatrix {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) : Matrix (Fin (m + k + 1)) (Fin (m + k + 1)) A :=
  Matrix.of
    (Fin.append (α := Fin (m + k + 1) → A) (m := m) (n := k + 1)
      (fun i ↦ Fin.snoc (U i) 0)
      (Fin.cases (Fin.snoc (V 0) 1)
        (fun r ↦ Fin.snoc (fun c ↦ V r.succ c - x * V r.castSucc c) 0)))

private theorem det_blockVandermondeMatrix_eq_elimAux {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) :
    (blockVandermondeMatrix U V x).det = (elimAuxMatrix U V x).det := by
  let c : Fin (m + k) → A := Fin.append (m := m) (n := k) (fun _ ↦ 0) (fun _ ↦ x)
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred c ?_ ?_
  · intro j
    rcases m with _ | m'
    · rw [blockVandermondeMatrix_apply, elimAuxMatrix, Matrix.of_apply,
        show (0 : Fin (0 + (k + 1))) = Fin.natAdd 0 (0 : Fin (k + 1)) from rfl,
        Fin.append_right, Fin.append_right]
      simp
    · change blockVandermondeMatrix U V x (Fin.castAdd (k + 1) (0 : Fin (m' + 1))) j =
        elimAuxMatrix U V x (Fin.castAdd (k + 1) (0 : Fin (m' + 1))) j
      simp [elimAuxMatrix]
  · intro i j
    refine Fin.addCases (m := m) (n := k) (fun i' ↦ ?_) (fun r ↦ ?_) i
    · have hc : c (Fin.castAdd k i') = 0 := Fin.append_left _ _ i'
      rw [hc, zero_mul, add_zero]
      rcases m with _ | m'
      · exact Fin.elim0 i'
      · refine Fin.lastCases ?_ (fun i'' ↦ ?_) i'
        · have hs : (Fin.castAdd k (Fin.last m')).succ =
              Fin.natAdd (m' + 1) (0 : Fin (k + 1)) := by
            ext
            simp
          rw [hs]
          simp [elimAuxMatrix]
        · have hs : (Fin.castAdd k i''.castSucc).succ =
              Fin.castAdd (k + 1) i''.succ := by
            ext
            simp
          rw [hs]
          simp [elimAuxMatrix]
    · have hc : c (Fin.natAdd m r) = x := Fin.append_right _ _ r
      have hs : (Fin.natAdd m r).succ = Fin.natAdd m r.succ := by
        ext
        simp [Nat.add_assoc]
      have hcs : (Fin.natAdd m r).castSucc = Fin.natAdd m r.castSucc := by
        ext
        simp
      rw [hc, hs, hcs]
      refine Fin.lastCases ?_ (fun col ↦ ?_) j
      · simp [elimAuxMatrix, pow_succ']
      · simp [elimAuxMatrix, sub_add_cancel]

/-- **Block-column Vandermonde elimination**: bordering `U` and `V` on the right by `0` above
`(1, x, \dots, x^k)^{\mathsf{T}}` leaves the determinant unchanged after replacing the `k + 1` rows
of `V` with the `k` consecutive combinations `x v_r - v_{r + 1}`. -/
theorem det_blockVandermondeMatrix {A : Type*} [CommRing A] {m k : ℕ}
    (U : Matrix (Fin m) (Fin (m + k)) A) (V : Matrix (Fin (k + 1)) (Fin (m + k)) A)
    (x : A) :
    (blockVandermondeMatrix U V x).det = (elimVandermondeMatrix U V x).det := by
  rw [det_blockVandermondeMatrix_eq_elimAux]
  let i₀ : Fin (m + k + 1) := Fin.natAdd m (0 : Fin (k + 1))
  have hi₀_val : (i₀ : ℕ) = m := by simp [i₀]
  have hlast_col : ∀ idx : Fin (m + k + 1), idx ≠ i₀ →
      elimAuxMatrix U V x idx (Fin.last (m + k)) = 0 := by
    intro idx hne
    revert hne
    refine Fin.addCases (m := m) (n := k + 1) (fun i _ ↦ ?_) (fun r hne ↦ ?_) idx
    · simp [elimAuxMatrix]
    · revert hne
      refine Fin.cases ?_ (fun r' _ ↦ ?_) r
      · intro hne
        exact absurd rfl hne
      · simp [elimAuxMatrix]
  rw [Matrix.det_succ_column _ (Fin.last (m + k)),
    Finset.sum_eq_single i₀ (fun idx _ hne ↦ by rw [hlast_col idx hne, mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  have hi₀_entry : elimAuxMatrix U V x i₀ (Fin.last (m + k)) = 1 := by
    simp [i₀, elimAuxMatrix]
  rw [hi₀_entry, mul_one, hi₀_val]
  let w : Fin (m + k) → A := Fin.append (m := m) (n := k) (fun _ ↦ 1) (fun _ ↦ -1)
  have hsub : (elimAuxMatrix U V x).submatrix i₀.succAbove (Fin.last (m + k)).succAbove =
      Matrix.of (fun r c ↦ w r * elimVandermondeMatrix U V x r c) := by
    ext r c
    rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
    refine Fin.addCases (m := m) (n := k) (fun i ↦ ?_) (fun r' ↦ ?_) r
    · have hlt : (Fin.castAdd k i).castSucc < i₀ := by
        rw [Fin.lt_def, hi₀_val, Fin.val_castSucc, Fin.val_castAdd]
        exact i.isLt
      have hsa : i₀.succAbove (Fin.castAdd k i) = Fin.castAdd (k + 1) i := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        ext
        simp
      rw [hsa]
      simp [w, elimAuxMatrix]
    · have hle : i₀ ≤ (Fin.natAdd m r').castSucc := by
        rw [Fin.le_def, hi₀_val, Fin.val_castSucc, Fin.val_natAdd]
        exact Nat.le_add_right m r'
      have hsa : i₀.succAbove (Fin.natAdd m r') = Fin.natAdd m r'.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        ext
        simp [Nat.add_assoc]
      rw [hsa]
      simp [w, elimAuxMatrix]
  have hw_prod : (∏ r : Fin (m + k), w r) = (-1 : A) ^ k := by
    rw [Fin.prod_univ_add]
    simp [w]
  rw [hsub, Matrix.det_mul_column, hw_prod, ← mul_assoc, ← pow_add, Fin.val_last]
  have hexp : m + (m + k) + k = 2 * (m + k) := by omega
  rw [hexp, pow_mul, neg_one_sq, one_pow, one_mul]

end Matrix

namespace Polynomial

/-! ### Polynomial Vandermonde quotient -/

private theorem alternant_staircase_eq_sign_smul_det_vandermonde (n : ℕ) (B : Type*)
    [CommRing B] :
    TauCeti.alternant (Fin n) B (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) •
        (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det := by
  have hvand :
      (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det =
        TauCeti.alternant (Fin n) B (fun j : Fin n ↦ (j : ℕ)) := by
    rw [Matrix.det_vandermonde, TauCeti.alternant_fin_val_eq_vandermonde]
  have hcomp : (fun j : Fin n ↦ n - 1 - (j : ℕ)) =
      (fun j : Fin n ↦ (j : ℕ)) ∘ (Fin.revPerm : Equiv.Perm (Fin n)) := by
    refine _root_.funext fun j ↦ ?_
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [hvand, hcomp, TauCeti.alternant_comp_perm]

/-- Given an `n`-tuple `p : Fin n → B[X]` of univariate polynomials over a commutative ring `B`,
`vandermondeQuot p` is the symmetric polynomial `Q(p) \in B[X_0, \dots, X_{n - 1}]` obtained by
dividing `\det(p_r(X_c))` by the ascending Vandermonde determinant `\det(X_c^r)`, defined from
`TauCeti.bialternantQuotient p` via the reversal permutation sign. -/
@[expose] noncomputable def vandermondeQuot {B : Type*} [CommRing B] {n : ℕ} (p : Fin n → B[X]) :
    MvPolynomial (Fin n) B :=
  Equiv.Perm.sign (Fin.revPerm (n := n)) • TauCeti.bialternantQuotient p

/-- Definitional unfolding of `Polynomial.vandermondeQuot`. -/
theorem vandermondeQuot_def {B : Type*} [CommRing B] {n : ℕ} (p : Fin n → B[X]) :
    vandermondeQuot p =
      Equiv.Perm.sign (Fin.revPerm (n := n)) • TauCeti.bialternantQuotient p :=
  rfl

/-- **Universal Vandermonde divisibility**: multiplying `vandermondeQuot p` by the generic
Vandermonde determinant recovers the determinant of `TauCeti.bialternantMatrix p`. -/
theorem vandermondeQuot_mul_det_vandermonde {B : Type*} [CommRing B] {n : ℕ}
    (p : Fin n → B[X]) :
    vandermondeQuot p *
        (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det =
      (TauCeti.bialternantMatrix p).det := by
  rw [vandermondeQuot_def, TauCeti.det_bialternantMatrix_eq_mul_alternant,
    alternant_staircase_eq_sign_smul_det_vandermonde, smul_mul_assoc, mul_smul_comm]

/-- **Uniqueness of the Vandermonde quotient**: any multivariate polynomial whose product with the
generic Vandermonde determinant equals `\det(TauCeti.bialternantMatrix p)` equals
`vandermondeQuot p`. -/
theorem eq_vandermondeQuot_of_mul_det_vandermonde_eq {B : Type*} [CommRing B] {n : ℕ}
    {p : Fin n → B[X]} {q : MvPolynomial (Fin n) B}
    (hq : q *
        (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det =
      (TauCeti.bialternantMatrix p).det) :
    q = vandermondeQuot p :=
  (Matrix.isRegular_det_vandermonde_X (B := B) n).right
    (hq.trans (vandermondeQuot_mul_det_vandermonde p).symm)

/-- For every `p : Fin n → B[X]`, `vandermondeQuot p` is a symmetric polynomial in
`X_0, \dots, X_{n - 1}`. -/
theorem isSymmetric_vandermondeQuot {B : Type*} [CommRing B] {n : ℕ} (p : Fin n → B[X]) :
    (vandermondeQuot p).IsSymmetric := by
  rw [vandermondeQuot_def]
  intro σ
  rw [Units.smul_def, map_zsmul, TauCeti.isSymmetric_bialternantQuotient p σ, ← Units.smul_def]

/-- Permuting the polynomial tuple `p` by `σ : Equiv.Perm (Fin n)` scales `vandermondeQuot p` by
the sign of `σ`. -/
theorem vandermondeQuot_comp_perm {B : Type*} [CommRing B] {n : ℕ}
    (p : Fin n → B[X]) (σ : Equiv.Perm (Fin n)) :
    vandermondeQuot (p ∘ σ) = Equiv.Perm.sign σ • vandermondeQuot p := by
  symm
  refine eq_vandermondeQuot_of_mul_det_vandermonde_eq ?_
  have hsub :
      TauCeti.bialternantMatrix (p ∘ σ) = (TauCeti.bialternantMatrix p).submatrix σ id :=
    rfl
  rw [smul_mul_assoc, vandermondeQuot_mul_det_vandermonde, hsub, Matrix.det_permute,
    Units.smul_def, zsmul_eq_mul]

/-- Base change along a ring homomorphism `φ : B →+* C` commutes with `vandermondeQuot`. -/
theorem map_vandermondeQuot {B C : Type*} [CommRing B] [CommRing C] {n : ℕ}
    (φ : B →+* C) (p : Fin n → B[X]) :
    MvPolynomial.map φ (vandermondeQuot p) = vandermondeQuot (fun r ↦ (p r).map φ) := by
  rw [vandermondeQuot_def, vandermondeQuot_def, Units.smul_def, map_zsmul,
    TauCeti.map_bialternantQuotient, ← Units.smul_def]

/-- If `p r = 0` for some `r : Fin n`, then `vandermondeQuot p = 0`. -/
theorem vandermondeQuot_eq_zero_of_eq_zero {B : Type*} [CommRing B] {n : ℕ}
    {p : Fin n → B[X]} (r : Fin n) (hr : p r = 0) :
    vandermondeQuot p = 0 := by
  symm
  refine eq_vandermondeQuot_of_mul_det_vandermonde_eq ?_
  rw [zero_mul]
  symm
  refine Matrix.det_eq_zero_of_row_eq_zero r fun c ↦ ?_
  simp [TauCeti.bialternantMatrix_apply, hr]

/-- If `1 ≤ n` and every polynomial `p r` has degree strictly less than `n - 1` (with
`\deg 0 = -\infty`), then `vandermondeQuot p = 0`. -/
theorem vandermondeQuot_eq_zero_of_degree_lt {B : Type*} [CommRing B] {n : ℕ}
    (hn : 1 ≤ n) {p : Fin n → B[X]}
    (hdeg : ∀ r : Fin n, (p r).degree < ((n - 1 : ℕ) : WithBot ℕ)) :
    vandermondeQuot p = 0 := by
  classical
  rw [vandermondeQuot_def, TauCeti.bialternantQuotient_def]
  suffices h :
      ∑ d ∈ Fintype.piFinset (fun i : Fin n ↦ (p i).support),
        (∏ i : Fin n, (p i).coeff (d i)) • TauCeti.alternantQuotientTerm n B d = 0 by
    rw [h, smul_zero]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hex : ∃ r : Fin n, n - 1 ≤ d r
  · obtain ⟨r, hr⟩ := hex
    have hlt : (p r).degree < (d r : WithBot ℕ) :=
      lt_of_lt_of_le (hdeg r) (WithBot.coe_le_coe.mpr hr)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (Polynomial.coeff_eq_zero_of_degree_lt hlt),
      zero_smul]
  · push Not at hex
    have hnotinj : ¬ Function.Injective d := by
      intro hinj
      let f : Fin n → Fin (n - 1) := fun r ↦ ⟨d r, hex r⟩
      have hfinj : Function.Injective f := fun r₁ r₂ h ↦ hinj (congrArg Fin.val h)
      have hcard := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin] at hcard
      omega
    rw [TauCeti.alternantQuotientTerm_eq_zero_of_not_injective hnotinj, smul_zero]

/-- If `2 ≤ n` and every polynomial `p r` has `natDegree` strictly less than `n - 1`, then
`vandermondeQuot p = 0`. -/
theorem vandermondeQuot_eq_zero_of_natDegree_lt {B : Type*} [CommRing B] {n : ℕ}
    (hn : 2 ≤ n) {p : Fin n → B[X]} (hdeg : ∀ r : Fin n, (p r).natDegree < n - 1) :
    vandermondeQuot p = 0 := by
  refine vandermondeQuot_eq_zero_of_degree_lt (by omega) fun r ↦ ?_
  by_cases hr : p r = 0
  · rw [hr, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe (n - 1)
  · rw [Polynomial.degree_eq_natDegree hr]
    exact WithBot.coe_lt_coe.mpr (hdeg r)

/-- Evaluating `vandermondeQuot p` at a tuple `α : Fin n → B` is invariant under permuting the
coordinates of `α`. -/
theorem eval_vandermondeQuot_comp_perm {B : Type*} [CommRing B] {n : ℕ}
    (p : Fin n → B[X]) (α : Fin n → B) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (α ∘ σ) (vandermondeQuot p) = MvPolynomial.eval α (vandermondeQuot p) := by
  have heval : MvPolynomial.eval (α ∘ σ) (vandermondeQuot p) =
      MvPolynomial.eval α (MvPolynomial.rename σ (vandermondeQuot p)) := by
    rw [MvPolynomial.eval_rename]
  rw [heval, isSymmetric_vandermondeQuot p σ]

/-- Evaluating the universal Vandermonde divisibility identity at `α : Fin n → B` relates
`MvPolynomial.eval α (vandermondeQuot p)` and the scalar Vandermonde determinant to
`\det(p_r(α_c))`. -/
theorem eval_vandermondeQuot_mul_det_vandermonde {B : Type*} [CommRing B] {n : ℕ}
    (p : Fin n → B[X]) (α : Fin n → B) :
    MvPolynomial.eval α (vandermondeQuot p) * (Matrix.vandermonde α).det =
      (Matrix.of fun r c ↦ (p r).eval (α c)).det := by
  have hvand :
      Equiv.Perm.sign (Fin.revPerm (n := n)) • (Matrix.vandermonde α).det =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
    have h := congrArg (MvPolynomial.eval α)
      (alternant_staircase_eq_sign_smul_det_vandermonde n B)
    rw [TauCeti.alternant_staircase_eq_prod_sub, map_prod, Units.smul_def, map_zsmul,
      ← Units.smul_def] at h
    have hv :
        MvPolynomial.eval α
            (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) B)).det =
          (Matrix.vandermonde α).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp
    rw [hv] at h
    rw [← h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ by simp
  rw [vandermondeQuot_def, Units.smul_def, map_zsmul, ← Units.smul_def, smul_mul_assoc,
    ← mul_smul_comm, hvand, ← TauCeti.det_eval_bialternant_eq_mul_prod_sub]

/-! ### Integer witnesses -/

/-- Over `ℤ` for `n = 2`, the Vandermonde quotient of `(1, X^2)` equals `X_0 + X_1`. -/
theorem vandermondeQuot_int_witness_pos :
    vandermondeQuot ![1, (X : ℤ[X]) ^ 2] = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  symm
  refine eq_vandermondeQuot_of_mul_det_vandermonde_eq ?_
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.vandermonde_apply, TauCeti.bialternantMatrix_apply, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    map_one, map_pow, Polynomial.aeval_X]
  ring

/-- Over `ℤ` for `n = 2`, the Vandermonde quotient of `(1, X^2)` is nonzero. -/
theorem vandermondeQuot_int_witness_pos_ne_zero :
    vandermondeQuot ![1, (X : ℤ[X]) ^ 2] ≠ 0 := by
  rw [vandermondeQuot_int_witness_pos]
  intro h
  have h1 := congrArg (MvPolynomial.eval ![1, (0 : ℤ)]) h
  simp at h1

/-- Over `ℤ` for `n = 2`, the Vandermonde quotient of `(1, 2)` vanishes by degree vanishing. -/
theorem vandermondeQuot_int_witness_zero :
    vandermondeQuot ![1, (2 : ℤ[X])] = 0 := by
  refine vandermondeQuot_eq_zero_of_degree_lt (by norm_num) fun r ↦ ?_
  refine Fin.cases ?_ (fun r' ↦ ?_) r
  · simp
  · rw [Subsingleton.elim r' 0, Matrix.cons_val_succ, Matrix.cons_val_zero, ← Polynomial.C_ofNat]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by simp : (0 : WithBot ℕ) < 1)

end Polynomial

end
