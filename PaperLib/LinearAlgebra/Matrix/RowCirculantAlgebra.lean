/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

/-!
# Row-Circulant Matrix Subalgebras and Polynomial Quotient Isomorphisms

This module extends `PaperLib.LinearAlgebra.Matrix.CirculantSpectral` and
`PaperLib.Combinatorics.HadamardMatrix.BackCirculant` with cyclic shift-matrix powers, the
`R`-subalgebra `Matrix.rowCirculantSubalgebra`, the full `R`-algebra isomorphism
`AdjoinRoot (X^n - 1 : R[X]) ≃ₐ[R] Matrix.rowCirculantSubalgebra R n` over any commutative ring
`R`, evaluation at `1`, the all-ones idempotent-like generator `Matrix.adjoinRootSumOne`, and
exact characterization of the annihilator of `1 - X` over integral domains.

## Main declarations

1. **Shift powers & row-circulant subalgebra**:
   - `Matrix.rowCirculant_single_mul_single`, `Matrix.rowCirculant_single_one_pow`,
     `Matrix.rowCirculant_single_one_pow_card`: shift-matrix powers
     `S_n^k = rowCirculant (Pi.single k 1)` and `S_n^n = 1` (reusing
     `Matrix.rowCirculant_mul_rowCirculant` from
     `PaperLib.Combinatorics.HadamardMatrix.BackCirculant`).
   - `Matrix.rowCirculant_eq_sum_single`: linear expansion in cyclic shift matrices.
   - `Matrix.rowCirculantSubalgebra`: the `R`-subalgebra of `n × n` row-circulant matrices, with
     `Matrix.mem_rowCirculantSubalgebra_iff_isRowCirculant`.
2. **Polynomial quotient algebra isomorphism**:
   - `Matrix.adjoinRootEquivRowCirculant`: canonical `R`-algebra isomorphism
     `AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) ≃ₐ[R] Matrix.rowCirculantSubalgebra R n` sending
     `X` to `rowCirculant (Pi.single 1 1)` and `mk (circulantPoly a)` to `rowCirculant a`.
   - `Matrix.adjoinRootEvalOneHom`: `R`-algebra homomorphism evaluating at `1`.
   - `Matrix.adjoinRootSumOne`: residue class of `∑ j < n, X^j`, mapping to the all-ones matrix,
     satisfying `u * adjoinRootSumOne R n = adjoinRootEvalOneHom R n u • adjoinRootSumOne R n`,
     and generating `ker (1 - root)` over integral domains (`Matrix.one_sub_root_mul_eq_zero_iff`).
   - `Matrix.one_sub_root_sharpness_finOne_finTwo`: sharpness witness comparing `n = 1` and `n = 2`.

## References

* Viktor A. Byzov, Igor A. Pushkarev, *On an infinite sequence of strongly regular digraphs with
  parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, arXiv:2603.07707 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Matrix

/-! ### 1. Shift-matrix multiplication and row-circulant subalgebra structure -/

section RowCirculantMul

/-- Multiplying two single-entry row-circulant matrices adds their shift indices and multiplies
their coefficients. -/
theorem rowCirculant_single_mul_single {R : Type*} [Semiring R] {n : ℕ} (k l : Fin n) (a b : R) :
    rowCirculant (Pi.single k a) * rowCirculant (Pi.single l b) =
      rowCirculant (Pi.single (k + l) (a * b)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn.ne'⟩
    rw [rowCirculant_mul_rowCirculant]
    congr 1
    ext d
    rw [Finset.sum_eq_single k]
    · by_cases hd : d = k + l
      · subst hd; simp
      · have hdl : d - k ≠ l := fun h ↦ hd (by rw [← h, add_sub_cancel])
        have hkdl : d ≠ k + l := hd
        simp [hdl, hkdl]
    · intro x _ hxk
      simp [Pi.single_eq_of_ne hxk]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem

/-- Powers of the cyclic shift matrix `rowCirculant (Pi.single 1 1)` equal
`rowCirculant (Pi.single (Fin.ofNat n m) 1)`. -/
theorem rowCirculant_single_one_pow {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (m : ℕ) :
    rowCirculant (Pi.single (1 : Fin n) (1 : R)) ^ m =
      rowCirculant (Pi.single (Fin.ofNat n m) (1 : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : Fin.ofNat n m + 1 = Fin.ofNat n (m + 1) := by
      ext
      simp [Fin.val_add, Nat.add_mod_mod]
    rw [pow_succ, ih, rowCirculant_single_mul_single, one_mul, hs]

/-- The `n`-th power of the cyclic shift matrix `rowCirculant (Pi.single 1 1)` is `1`. -/
@[simp]
theorem rowCirculant_single_one_pow_card {R : Type*} [Semiring R] {n : ℕ} [NeZero n] :
    rowCirculant (Pi.single (1 : Fin n) (1 : R)) ^ n = 1 := by
  have hn : Fin.ofNat n n = 0 := Fin.ext (Nat.mod_self n)
  rw [rowCirculant_single_one_pow, hn, rowCirculant_single_one]

/-- Every row-circulant matrix is an `R`-linear combination of cyclic shift matrices. -/
theorem rowCirculant_eq_sum_single {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → R) :
    rowCirculant a = ∑ j : Fin n, a j • rowCirculant (Pi.single j (1 : R)) := by
  ext i k
  simp only [rowCirculant_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (k - i)]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (k - i)) hmem

end RowCirculantMul

section RowCirculantSubalgebra

/-- The `R`-subalgebra of `n × n` row-circulant matrices inside `Matrix (Fin n) (Fin n) R`. -/
def rowCirculantSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∃ a : Fin n → R, M = rowCirculant a}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, rowCirculant_mul_rowCirculant a b⟩
  one_mem' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Subsingleton.elim _ _⟩
    · have : NeZero n := ⟨hn.ne'⟩
      exact ⟨Pi.single 0 1, rowCirculant_single_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (rowCirculant_add a b).symm⟩
  zero_mem' := ⟨0, rowCirculant_zero.symm⟩
  algebraMap_mem' r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Subsingleton.elim _ _⟩
    · have : NeZero n := ⟨hn.ne'⟩
      refine ⟨Pi.single 0 r, ?_⟩
      ext i j
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Pi.single_apply, sub_eq_zero,
        eq_comm]

/-- Commutative ring structure on `Matrix.rowCirculantSubalgebra R n`. -/
instance instCommRingRowCirculantSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    CommRing (rowCirculantSubalgebra R n) where
  mul_comm := fun ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ ↦ Subtype.ext (rowCirculant_mul_comm a b)

/-- Every row-circulant matrix belongs to `Matrix.rowCirculantSubalgebra R n`. -/
theorem rowCirculant_mem_rowCirculantSubalgebra {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) : rowCirculant a ∈ rowCirculantSubalgebra R n :=
  ⟨a, rfl⟩

/-- Membership in `Matrix.rowCirculantSubalgebra R n` holds iff `M = rowCirculant a` for some
vector `a`. -/
@[simp, grind =]
theorem mem_rowCirculantSubalgebra_iff {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M ∈ rowCirculantSubalgebra R n ↔ ∃ a : Fin n → R, M = rowCirculant a :=
  Iff.rfl

/-- Membership in `Matrix.rowCirculantSubalgebra R n` coincides with `Matrix.IsRowCirculant`. -/
theorem mem_rowCirculantSubalgebra_iff_isRowCirculant {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M ∈ rowCirculantSubalgebra R n ↔ IsRowCirculant M :=
  Iff.rfl

/-- When `[NeZero n]`, `M` is row-circulant if and only if `M = rowCirculant (M 0)`. -/
theorem mem_rowCirculantSubalgebra_iff_row_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) R) :
    M ∈ rowCirculantSubalgebra R n ↔ M = rowCirculant (M 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    congr 1
    ext j
    simp
  · intro h
    exact ⟨M 0, h⟩

end RowCirculantSubalgebra

/-! ### 2. Quotient polynomial algebra isomorphism -/

section QuotientIso

private lemma subalgebra_coe_sum {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Subalgebra R A) (s : Finset ι) (f : ι → S) :
    (∑ i ∈ s, f i : S).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Subalgebra.coe_add, ih]

private lemma adjoinRoot_mk_modByMonic {R : Type*} [CommRing R] {P : R[X]}
    (p : R[X]) : AdjoinRoot.mk P (p %ₘ P) = AdjoinRoot.mk P p := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div p P]
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

private lemma poly_modByMonic_eq_circulantPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (p : R[X]) :
    p %ₘ (Polynomial.X ^ n - 1 : R[X]) =
      circulantPoly (fun j : Fin n ↦ (p %ₘ (Polynomial.X ^ n - 1 : R[X])).coeff (j : ℕ)) := by
  set P : R[X] := Polynomial.X ^ n - 1
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
    have hdegP : P.natDegree = n := by
      simpa [P, map_one] using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : R))
    have hlt : p %ₘ P = 0 ∨ (p %ₘ P).degree < (n : WithBot ℕ) := by
      by_cases h0 : p %ₘ P = 0
      · exact Or.inl h0
      · right
        have hdm := Polynomial.degree_modByMonic_lt p hP
        rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hdegP] at hdm
    ext k
    rw [coeff_circulantPoly]
    split_ifs with hk
    · rfl
    · rcases hlt with h0 | hdeg
      · simp [h0]
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (Nat.cast_le.mpr (Nat.le_of_not_lt hk)))

private lemma adjoinRoot_exists_circulantPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (u : AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) :
    ∃ a : Fin n → R, u = AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (circulantPoly a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
  refine ⟨fun j ↦ (p %ₘ (Polynomial.X ^ n - 1 : R[X])).coeff (j : ℕ), ?_⟩
  rw [← poly_modByMonic_eq_circulantPoly p]
  exact (adjoinRoot_mk_modByMonic p).symm

/-- Canonical `R`-algebra isomorphism between `R[X] / (X^n - 1)` and the subalgebra
`Matrix.rowCirculantSubalgebra R n` of `n × n` row-circulant matrices over a commutative ring `R`
(with `[NeZero n]`), sending `X` to `rowCirculant (Pi.single 1 1)`. -/
noncomputable def adjoinRootEquivRowCirculant (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) ≃ₐ[R] rowCirculantSubalgebra R n :=
  let P : R[X] := Polynomial.X ^ n - 1
  let S : rowCirculantSubalgebra R n :=
    ⟨rowCirculant (Pi.single (1 : Fin n) (1 : R)), rowCirculant_mem_rowCirculantSubalgebra _⟩
  let toHom : AdjoinRoot P →ₐ[R] rowCirculantSubalgebra R n :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId R (rowCirculantSubalgebra R n)) S (by
      have hpow : S ^ n = 1 := Subtype.ext rowCirculant_single_one_pow_card
      dsimp only [P]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
      rw [hpow, sub_self])
  have hto_single : ∀ (j : Fin n),
      toHom (AdjoinRoot.mk P (Polynomial.X ^ (j : ℕ))) =
        ⟨rowCirculant (Pi.single j (1 : R)), rowCirculant_mem_rowCirculantSubalgebra _⟩ := by
    intro j
    rw [map_pow, AdjoinRoot.mk_X, map_pow]
    have hroot : toHom (AdjoinRoot.root P) = S := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hroot]
    apply Subtype.ext
    have hpow := rowCirculant_single_one_pow (R := R) (n := n) (j : ℕ)
    have hof : Fin.ofNat n (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa [S, hof] using hpow
  have hto_poly : ∀ (a : Fin n → R),
      toHom (AdjoinRoot.mk P (circulantPoly a)) =
        ⟨rowCirculant a, rowCirculant_mem_rowCirculantSubalgebra a⟩ := by
    intro a
    rw [circulantPoly_def, map_sum, map_sum]
    have hterm : ∀ j : Fin n,
        toHom (AdjoinRoot.mk P (Polynomial.C (a j) * Polynomial.X ^ (j : ℕ))) =
          a j • ⟨rowCirculant (Pi.single j (1 : R)),
            rowCirculant_mem_rowCirculantSubalgebra _⟩ := by
      intro j
      rw [map_mul, AdjoinRoot.mk_C]
      change toHom (algebraMap R (AdjoinRoot P) (a j) *
        AdjoinRoot.mk P (Polynomial.X ^ (j : ℕ))) = _
      rw [← Algebra.smul_def, map_smul, hto_single j]
    simp_rw [hterm]
    apply Subtype.ext
    rw [subalgebra_coe_sum]
    exact (rowCirculant_eq_sum_single a).symm
  { toFun := toHom
    invFun := fun M ↦ AdjoinRoot.mk P (circulantPoly (M.val 0))
    left_inv := fun u ↦ by
      obtain ⟨a, rfl⟩ := adjoinRoot_exists_circulantPoly u
      change AdjoinRoot.mk P
        (circulantPoly ((toHom (AdjoinRoot.mk P (circulantPoly a))).val 0)) = _
      rw [hto_poly a]
      congr 1
      congr 1
      ext j
      simp
    right_inv := by
      rintro ⟨_, a, rfl⟩
      change toHom (AdjoinRoot.mk P (circulantPoly (rowCirculant a 0))) = _
      have ha0 : (rowCirculant a 0 : Fin n → R) = a := by ext j; simp
      rw [ha0, hto_poly a]
    map_mul' := toHom.map_mul
    map_add' := toHom.map_add
    map_smul' := map_smul toHom }

/-- `Matrix.adjoinRootEquivRowCirculant` sends the quotient generator `X` to the cyclic shift
matrix `rowCirculant (Pi.single 1 1)`. -/
@[simp]
theorem adjoinRootEquivRowCirculant_root (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (adjoinRootEquivRowCirculant R n (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]))).val =
      rowCirculant (Pi.single (1 : Fin n) (1 : R)) := by
  have h : (adjoinRootEquivRowCirculant R n (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]))).val =
      (AdjoinRoot.liftAlgHom (Polynomial.X ^ n - 1 : R[X])
        (Algebra.ofId R (rowCirculantSubalgebra R n))
        ⟨rowCirculant (Pi.single (1 : Fin n) (1 : R)), rowCirculant_mem_rowCirculantSubalgebra _⟩
        (by
          have hpow :
              (⟨rowCirculant (Pi.single (1 : Fin n) (1 : R)),
                rowCirculant_mem_rowCirculantSubalgebra _⟩ :
                rowCirculantSubalgebra R n) ^ n = 1 :=
            Subtype.ext rowCirculant_single_one_pow_card
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
          rw [hpow, sub_self])
        (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]))).val := rfl
  rw [h, AdjoinRoot.liftAlgHom_root]

/-- `Matrix.adjoinRootEquivRowCirculant` sends `AdjoinRoot.mk _ (circulantPoly a)` to
`rowCirculant a`. -/
@[simp]
theorem adjoinRootEquivRowCirculant_mk_circulantPoly (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (a : Fin n → R) :
    (adjoinRootEquivRowCirculant R n
      (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (circulantPoly a))).val = rowCirculant a := by
  rw [circulantPoly_def, map_sum, map_sum]
  have hterm : ∀ j : Fin n,
      (adjoinRootEquivRowCirculant R n
        (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X])
          (Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)))).val =
        a j • rowCirculant (Pi.single j (1 : R)) := by
    intro j
    rw [map_mul, AdjoinRoot.mk_C]
    change ((adjoinRootEquivRowCirculant R n)
      (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) (a j) *
        AdjoinRoot.mk _ (Polynomial.X ^ (j : ℕ)))).val = _
    rw [← Algebra.smul_def, map_smul, map_pow, AdjoinRoot.mk_X, map_pow, Subalgebra.coe_smul,
      Subalgebra.coe_pow, adjoinRootEquivRowCirculant_root, rowCirculant_single_one_pow]
    have hof : Fin.ofNat n (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hof]
  have hsum : (∑ j : Fin n, (adjoinRootEquivRowCirculant R n
      (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X])
        (Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)))).val) = rowCirculant a := by
    simp_rw [hterm]
    exact (rowCirculant_eq_sum_single a).symm
  rw [subalgebra_coe_sum]
  exact hsum

/-- The inverse of `Matrix.adjoinRootEquivRowCirculant` maps `rowCirculant a` to
`AdjoinRoot.mk _ (circulantPoly a)`. -/
@[simp]
theorem adjoinRootEquivRowCirculant_symm_rowCirculant (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (a : Fin n → R) :
    (adjoinRootEquivRowCirculant R n).symm
      ⟨rowCirculant a, rowCirculant_mem_rowCirculantSubalgebra a⟩ =
      AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (circulantPoly a) := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (adjoinRootEquivRowCirculant_mk_circulantPoly R n a).symm

/-- Evaluation at `1` factored through `AdjoinRoot (X^n - 1 : R[X])`. -/
noncomputable def adjoinRootEvalOneHom (R : Type*) [CommRing R] (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R R) 1 (by simp)

/-- Evaluating at `1` maps the quotient generator `X` to `1`. -/
@[simp]
theorem adjoinRootEvalOneHom_root (R : Type*) [CommRing R] (n : ℕ) :
    adjoinRootEvalOneHom R n (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) = 1 := by
  rw [adjoinRootEvalOneHom, AdjoinRoot.liftAlgHom_root]

/-- Evaluating at `1` on a polynomial quotient class `AdjoinRoot.mk _ p` gives `p.eval 1`. -/
@[simp]
theorem adjoinRootEvalOneHom_mk (R : Type*) [CommRing R] (n : ℕ) (p : R[X]) :
    adjoinRootEvalOneHom R n (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) p) = p.eval 1 := by
  rw [adjoinRootEvalOneHom, AdjoinRoot.liftAlgHom_mk]
  simp [Polynomial.eval₂_eq_eval_map]

/-- The element `∑ j < n, X^j` in `AdjoinRoot (X^n - 1 : R[X])`, corresponding to the all-ones
circulant matrix `J_n`. -/
noncomputable def adjoinRootSumOne (R : Type*) [CommRing R] (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) :=
  AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (circulantPoly (fun _ : Fin n ↦ (1 : R)))

/-- Definitional unfolding of `Matrix.adjoinRootSumOne`. -/
theorem adjoinRootSumOne_def (R : Type*) [CommRing R] (n : ℕ) :
    adjoinRootSumOne R n =
      AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (circulantPoly (fun _ : Fin n ↦ (1 : R))) :=
  rfl

/-- `Matrix.adjoinRootEquivRowCirculant` sends `adjoinRootSumOne R n` to the all-ones matrix
`J_n`. -/
@[simp]
theorem adjoinRootEquivRowCirculant_adjoinRootSumOne (R : Type*) [CommRing R] (n : ℕ)
    [NeZero n] :
    (adjoinRootEquivRowCirculant R n (adjoinRootSumOne R n)).val =
      Matrix.of (fun _ _ : Fin n ↦ (1 : R)) := by
  rw [adjoinRootSumOne_def, adjoinRootEquivRowCirculant_mk_circulantPoly, rowCirculant_const_one]

/-- Evaluating `Matrix.adjoinRootSumOne R n` at `1` yields `n`. -/
@[simp]
theorem adjoinRootEvalOneHom_adjoinRootSumOne (R : Type*) [CommRing R] (n : ℕ) :
    adjoinRootEvalOneHom R n (adjoinRootSumOne R n) = n := by
  rw [adjoinRootSumOne_def, adjoinRootEvalOneHom_mk, circulantPoly_eval_one]
  simp

/-- The all-ones quotient element `adjoinRootSumOne R n` absorbs multiplication by `X`. -/
@[simp]
theorem root_mul_adjoinRootSumOne (R : Type*) [CommRing R] (n : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]) * adjoinRootSumOne R n =
      adjoinRootSumOne R n := by
  have hsub :
      (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]) - 1) * adjoinRootSumOne R n = 0 := by
    rw [adjoinRootSumOne_def, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_sub,
      ← map_mul, X_sub_one_mul_circulantPoly_const_one, AdjoinRoot.mk_self]
  linear_combination hsub

/-- Multiplying `adjoinRootSumOne R n` by any nonnegative power `X^s` leaves it unchanged. -/
@[simp]
theorem root_pow_mul_adjoinRootSumOne (R : Type*) [CommRing R] (n s : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X]) ^ s * adjoinRootSumOne R n =
      adjoinRootSumOne R n := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, mul_assoc, root_mul_adjoinRootSumOne, ih]

/-- Multiplying any element `u` of `R[X] / (X^n - 1)` by `adjoinRootSumOne R n` scales it by
`adjoinRootEvalOneHom R n u`. -/
theorem mul_adjoinRootSumOne (R : Type*) [CommRing R] (n : ℕ)
    (u : AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) :
    u * adjoinRootSumOne R n = adjoinRootEvalOneHom R n u • adjoinRootSumOne R n := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
  rw [adjoinRootEvalOneHom_mk]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C]
    change (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) a *
      AdjoinRoot.mk _ (Polynomial.X ^ k)) * adjoinRootSumOne R n = _
    rw [← Algebra.smul_def, smul_mul_assoc, map_pow, AdjoinRoot.mk_X,
      root_pow_mul_adjoinRootSumOne, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one]

/-- The square of `adjoinRootSumOne R n` in `R[X] / (X^n - 1)` is `n • adjoinRootSumOne R n`. -/
@[simp]
theorem adjoinRootSumOne_sq (R : Type*) [CommRing R] (n : ℕ) :
    adjoinRootSumOne R n ^ 2 = (n : R) • adjoinRootSumOne R n := by
  rw [sq, mul_adjoinRootSumOne, adjoinRootEvalOneHom_adjoinRootSumOne]

/-- Over an integral domain `R` and for `0 < n`, the annihilator of `1 - X` in
`R[X] / (X^n - 1)` consists precisely of the `R`-multiples of `adjoinRootSumOne R n`. -/
theorem one_sub_root_mul_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 0 < n)
    (u : AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) :
    (1 - AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) * u = 0 ↔
      ∃ c : R, u = c • adjoinRootSumOne R n := by
  constructor
  · intro hu
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
    set P : R[X] := Polynomial.X ^ n - 1
    set q : R[X] := circulantPoly (fun _ : Fin n ↦ (1 : R))
    have hP : P.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
    have hdegP : P.natDegree = n := by
      simpa [P, map_one] using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : R))
    set r : R[X] := p %ₘ P
    have hr_mk : AdjoinRoot.mk P r = AdjoinRoot.mk P p := adjoinRoot_mk_modByMonic p
    change (1 - AdjoinRoot.root P) * AdjoinRoot.mk P p = 0 at hu
    have hu' : (1 - AdjoinRoot.root P) * AdjoinRoot.mk P r = 0 := by
      simpa [hr_mk] using hu
    have hmk0 : AdjoinRoot.mk P ((1 - Polynomial.X) * r) = 0 := by
      simpa [map_mul, map_sub, map_one, AdjoinRoot.mk_X] using hu'
    obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_zero.mp hmk0
    have hP_eq : P = -((1 - Polynomial.X) * q) := by
      calc P = (Polynomial.X - 1) * q := (X_sub_one_mul_circulantPoly_const_one n).symm
        _ = -((1 - Polynomial.X) * q) := by ring
    have h1X_ne : (1 - Polynomial.X : R[X]) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : R[X] ↦ f.eval 0) h0
      simp at h1
    have hmul : (1 - Polynomial.X) * r = (1 - Polynomial.X) * (q * (-k)) := by
      calc (1 - Polynomial.X) * r = P * k := hk
        _ = -((1 - Polynomial.X) * q) * k := by rw [hP_eq]
        _ = (1 - Polynomial.X) * (q * (-k)) := by ring
    have hqr : q ∣ r := ⟨-k, mul_left_cancel₀ h1X_ne hmul⟩
    obtain ⟨t, ht⟩ := hqr
    by_cases hr0 : r = 0
    · refine ⟨0, ?_⟩
      change AdjoinRoot.mk P p = 0 • adjoinRootSumOne R n
      rw [← hr_mk, hr0, map_zero, zero_smul]
    · have hq_deg : q.natDegree = n - 1 := by
        have h1 : q.natDegree < n := natDegree_circulantPoly_lt hn _
        have h2 : n - 1 ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by
          rw [coeff_circulantPoly, dite_eq_left (Nat.sub_lt hn Nat.one_pos)]
          exact one_ne_zero)
        omega
      have hq_monic : q.Monic := by
        change q.coeff q.natDegree = 1
        rw [hq_deg, coeff_circulantPoly, dite_eq_left (Nat.sub_lt hn Nat.one_pos)]
      have ht0 : t ≠ 0 := fun ht0 ↦ hr0 (by simp [ht, ht0])
      have hdeg_r : r.natDegree < n := by
        have hdm := Polynomial.degree_modByMonic_lt p hP
        rw [Polynomial.degree_eq_natDegree hP.ne_zero, hdegP] at hdm
        exact (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hdm
      have hdeg_qt : r.natDegree = q.natDegree + t.natDegree := by
        rw [ht]
        exact hq_monic.natDegree_mul' ht0
      have ht_deg0 : t.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp ht_deg0
      refine ⟨c, ?_⟩
      change AdjoinRoot.mk P p = c • adjoinRootSumOne R n
      rw [← hr_mk, ht, ← hc, mul_comm, map_mul, AdjoinRoot.mk_C]
      change algebraMap R (AdjoinRoot P) c * AdjoinRoot.mk P q = _
      rw [← Algebra.smul_def]
      rfl
  · rintro ⟨c, rfl⟩
    rw [mul_smul_comm, sub_mul, one_mul, root_mul_adjoinRootSumOne, sub_self, smul_zero]

/-- Sharpness witness for `Matrix.one_sub_root_mul_eq_zero_iff`: for `n = 1`, `1 - root = 0` in
`ℤ[X] / (X - 1)`, whereas for `n = 2`, `(1 - root) * root ≠ 0` in `ℤ[X] / (X^2 - 1)`. -/
theorem one_sub_root_sharpness_finOne_finTwo :
    ((1 : AdjoinRoot (Polynomial.X ^ 1 - 1 : ℤ[X])) - AdjoinRoot.root _ = 0) ∧
      ((1 : AdjoinRoot (Polynomial.X ^ 2 - 1 : ℤ[X])) - AdjoinRoot.root _) *
        AdjoinRoot.root _ ≠ 0 := by
  constructor
  · rw [← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_sub]
    have hneg : (1 - Polynomial.X : ℤ[X]) = -(Polynomial.X ^ 1 - 1) := by
      rw [pow_one]; ring
    rw [hneg, map_neg, AdjoinRoot.mk_self, neg_zero]
  · intro h
    obtain ⟨c, hc⟩ := (one_sub_root_mul_eq_zero_iff (R := ℤ) (n := 2) (by decide) _).mp h
    have hev := congrArg (adjoinRootEvalOneHom ℤ 2) hc
    simp only [adjoinRootEvalOneHom_root, map_smul, adjoinRootEvalOneHom_adjoinRootSumOne,
      smul_eq_mul] at hev
    omega

end QuotientIso

end Matrix
