module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Minor
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith

/-!
# Principal Submatrices and Principal Schur Complements

This module develops a reusable API for principal submatrices of square matrices indexed by
sets (`Matrix.principalSubmatrix`) and finite sets (`Matrix.finsetPrincipalSubmatrix`), bridges
them to `Matrix.principalMinor`, `Matrix.leadingPrincipalSubmatrix`, and characteristic
polynomial coefficients, establishes preservation of symmetry, Hermiticity, positive
(semi)definiteness, and diagonality, proves combinatorial trace-sum identities, and develops
the principal Schur complement `Matrix.principalSchurComplement` with its determinant
factorization and positive-(semi)definite characterizations.

All results are proved under standard Lean axioms.

## Main declarations

* Core definitions & algebraic API: `Matrix.principalSubmatrix`,
  `Matrix.finsetPrincipalSubmatrix`, `Matrix.principalSubmatrix_apply`,
  `Matrix.finsetPrincipalSubmatrix_apply`, `Matrix.reindex_finsetPrincipalSubmatrix_coe`,
  `Matrix.reindex_principalSubmatrix_univ`, `Matrix.reindex_finsetPrincipalSubmatrix_univ`
* Bridges to minors & leading blocks: `Matrix.det_finsetPrincipalSubmatrix_eq_principalMinor`,
  `Matrix.det_principalSubmatrix_coe_eq_principalMinor`,
  `Matrix.det_principalSubmatrix_eq_principalMinor_toFinset`,
  `Matrix.finLtEquiv`, `Matrix.finCastLEMemEquiv`,
  `Matrix.reindex_principalSubmatrix_lt_eq_leadingPrincipalSubmatrix`,
  `Matrix.det_principalSubmatrix_lt_eq_leadingPrincipalMinor`,
  `Matrix.reindex_finsetPrincipalSubmatrix_castLE_eq_leadingPrincipalSubmatrix`,
  `Matrix.det_finsetPrincipalSubmatrix_castLE_eq_leadingPrincipalMinor`
* Property preservation & minor signs: `Matrix.IsSymm.principalSubmatrix`,
  `Matrix.IsSymm.finsetPrincipalSubmatrix`, `Matrix.IsHermitian.principalSubmatrix`,
  `Matrix.IsHermitian.finsetPrincipalSubmatrix`, `Matrix.PosSemidef.principalSubmatrix`,
  `Matrix.PosSemidef.finsetPrincipalSubmatrix`, `Matrix.PosDef.principalSubmatrix`,
  `Matrix.PosDef.finsetPrincipalSubmatrix`, `Matrix.IsDiag.principalSubmatrix`,
  `Matrix.IsDiag.finsetPrincipalSubmatrix`, `Matrix.IsHermitian.principalMinor_star_eq`,
  `Matrix.IsHermitian.im_det_eq_zero`, `Matrix.IsHermitian.im_principalMinor_eq_zero`,
  `Matrix.IsHermitian.principalMinor_eq_ofReal_re`,
  `Matrix.PosSemidef.principalMinor_nonneg`, `Matrix.PosSemidef.re_principalMinor_nonneg`,
  `Matrix.PosDef.principalMinor_pos`, `Matrix.PosDef.re_principalMinor_pos`
* Trace sums & characteristic polynomial bridge: `Matrix.trace_finsetPrincipalSubmatrix`,
  `Matrix.trace_principalSubmatrix`, `Matrix.trace_finsetPrincipalSubmatrix_add_compl`,
  `Matrix.sum_trace_finsetPrincipalSubmatrix_powersetCard`,
  `Matrix.sum_trace_finsetPrincipalSubmatrix_univ`,
  `Matrix.coeff_charpoly_sub_eq_sum_det_finsetPrincipalSubmatrix`
* Principal Schur complement: `Matrix.principalSchurComplement`,
  `Matrix.det_eq_principalMinor_mul_det_principalSchurComplement`,
  `Matrix.IsHermitian.principalSchurComplement`,
  `Matrix.IsHermitian.posSemidef_iff_principalSchurComplement`,
  `Matrix.IsHermitian.posDef_iff_principalSchurComplement`,
  `Matrix.PosDef.principalSchurComplement`
* Non-degenerate concrete witness: `Matrix.witnessThreePosDef`,
  `Matrix.witnessThreePosDef_posDef`, `Matrix.witnessThreePosDef_principalMinor`,
  `Matrix.witnessThreePosDef_principalSubmatrix`, `Matrix.witnessThreePosDef_trace_add_compl`,
  `Matrix.witnessThreePosDef_det_schur`

## References

* Christopher Harshaw, Ehsan Kazemi, Moran Feldman, Amin Karbasi, *The Power of Subsampling in
  Submodular Maximization*, arXiv:2104.02772 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Core definitions and algebraic API -/

section Core

variable {n R S : Type*}

/-- The principal submatrix of `A` indexed by a subset `s : Set n`. -/
def principalSubmatrix (A : Matrix n n R) (s : Set n) : Matrix s s R :=
  A.submatrix Subtype.val Subtype.val

/-- The principal submatrix of `A` indexed by a finite subset `s : Finset n`. -/
def finsetPrincipalSubmatrix (A : Matrix n n R) (s : Finset n) : Matrix s s R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `Matrix.principalSubmatrix`. -/
theorem principalSubmatrix_def (A : Matrix n n R) (s : Set n) :
    A.principalSubmatrix s = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Definitional unfolding of `Matrix.finsetPrincipalSubmatrix`. -/
theorem finsetPrincipalSubmatrix_def (A : Matrix n n R) (s : Finset n) :
    A.finsetPrincipalSubmatrix s = A.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `Matrix.principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (A : Matrix n n R) (s : Set n) (i j : s) :
    A.principalSubmatrix s i j = A i.val j.val := by
  rfl

/-- Entrywise evaluation of `Matrix.finsetPrincipalSubmatrix`. -/
@[simp, grind =]
theorem finsetPrincipalSubmatrix_apply (A : Matrix n n R) (s : Finset n) (i j : s) :
    A.finsetPrincipalSubmatrix s i j = A i.val j.val := by
  rfl

@[simp]
theorem principalSubmatrix_zero [Zero R] (s : Set n) :
    (0 : Matrix n n R).principalSubmatrix s = 0 := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_zero [Zero R] (s : Finset n) :
    (0 : Matrix n n R).finsetPrincipalSubmatrix s = 0 := by
  rfl

@[simp]
theorem principalSubmatrix_one [DecidableEq n] [Zero R] [One R] (s : Set n) :
    (1 : Matrix n n R).principalSubmatrix s = 1 := by
  ext i j
  simp [Matrix.one_apply, Subtype.coe_inj]

@[simp]
theorem finsetPrincipalSubmatrix_one [DecidableEq n] [Zero R] [One R] (s : Finset n) :
    (1 : Matrix n n R).finsetPrincipalSubmatrix s = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp]
theorem principalSubmatrix_add [Add R] (A B : Matrix n n R) (s : Set n) :
    (A + B).principalSubmatrix s = A.principalSubmatrix s + B.principalSubmatrix s := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_add [Add R] (A B : Matrix n n R) (s : Finset n) :
    (A + B).finsetPrincipalSubmatrix s =
      A.finsetPrincipalSubmatrix s + B.finsetPrincipalSubmatrix s := by
  rfl

@[simp]
theorem principalSubmatrix_sub [Sub R] (A B : Matrix n n R) (s : Set n) :
    (A - B).principalSubmatrix s = A.principalSubmatrix s - B.principalSubmatrix s := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_sub [Sub R] (A B : Matrix n n R) (s : Finset n) :
    (A - B).finsetPrincipalSubmatrix s =
      A.finsetPrincipalSubmatrix s - B.finsetPrincipalSubmatrix s := by
  rfl

@[simp]
theorem principalSubmatrix_neg [Neg R] (A : Matrix n n R) (s : Set n) :
    (-A).principalSubmatrix s = -(A.principalSubmatrix s) := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_neg [Neg R] (A : Matrix n n R) (s : Finset n) :
    (-A).finsetPrincipalSubmatrix s = -(A.finsetPrincipalSubmatrix s) := by
  rfl

@[simp]
theorem principalSubmatrix_smul [SMul S R] (c : S) (A : Matrix n n R) (s : Set n) :
    (c • A).principalSubmatrix s = c • A.principalSubmatrix s := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_smul [SMul S R] (c : S) (A : Matrix n n R) (s : Finset n) :
    (c • A).finsetPrincipalSubmatrix s = c • A.finsetPrincipalSubmatrix s := by
  rfl

@[simp]
theorem principalSubmatrix_transpose (A : Matrix n n R) (s : Set n) :
    Aᵀ.principalSubmatrix s = (A.principalSubmatrix s)ᵀ := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_transpose (A : Matrix n n R) (s : Finset n) :
    Aᵀ.finsetPrincipalSubmatrix s = (A.finsetPrincipalSubmatrix s)ᵀ := by
  rfl

@[simp]
theorem principalSubmatrix_conjTranspose [Star R] (A : Matrix n n R) (s : Set n) :
    Aᴴ.principalSubmatrix s = (A.principalSubmatrix s)ᴴ := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_conjTranspose [Star R] (A : Matrix n n R) (s : Finset n) :
    Aᴴ.finsetPrincipalSubmatrix s = (A.finsetPrincipalSubmatrix s)ᴴ := by
  rfl

@[simp]
theorem principalSubmatrix_diagonal [DecidableEq n] [Zero R] (d : n → R) (s : Set n) :
    (diagonal d).principalSubmatrix s = diagonal (d ∘ Subtype.val) := by
  ext i j
  simp [Matrix.diagonal_apply, Subtype.coe_inj]

@[simp]
theorem finsetPrincipalSubmatrix_diagonal [DecidableEq n] [Zero R] (d : n → R) (s : Finset n) :
    (diagonal d).finsetPrincipalSubmatrix s = diagonal (d ∘ Subtype.val) := by
  ext i j
  simp [Matrix.diagonal_apply]

@[simp]
theorem principalSubmatrix_map (A : Matrix n n R) (f : R → S) (s : Set n) :
    (A.map f).principalSubmatrix s = (A.principalSubmatrix s).map f := by
  rfl

@[simp]
theorem finsetPrincipalSubmatrix_map (A : Matrix n n R) (f : R → S) (s : Finset n) :
    (A.map f).finsetPrincipalSubmatrix s = (A.finsetPrincipalSubmatrix s).map f := by
  rfl

@[simp]
theorem diag_principalSubmatrix (A : Matrix n n R) (s : Set n) :
    diag (A.principalSubmatrix s) = diag A ∘ Subtype.val := by
  rfl

@[simp]
theorem diag_finsetPrincipalSubmatrix (A : Matrix n n R) (s : Finset n) :
    diag (A.finsetPrincipalSubmatrix s) = diag A ∘ Subtype.val := by
  rfl

/-- Reindexing `finsetPrincipalSubmatrix A s` along the canonical coercion equivalence
`↥s ≃ ↥(s : Set n)` yields `principalSubmatrix A (s : Set n)`. -/
theorem reindex_finsetPrincipalSubmatrix_coe (A : Matrix n n R) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).reindex
        (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)
        (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe) =
      A.principalSubmatrix (s : Set n) := by
  ext i j
  rfl

/-- Reindexing the full-set principal submatrix along `Equiv.Set.univ` recovers `A`. -/
theorem reindex_principalSubmatrix_univ (A : Matrix n n R) :
    (A.principalSubmatrix (Set.univ : Set n)).reindex (Equiv.Set.univ n) (Equiv.Set.univ n) = A :=
  by
  ext i j
  rfl

/-- Reindexing the full-finset principal submatrix along `Equiv.subtypeUnivEquiv` recovers `A`. -/
theorem reindex_finsetPrincipalSubmatrix_univ [Fintype n] (A : Matrix n n R) :
    (A.finsetPrincipalSubmatrix (Finset.univ : Finset n)).reindex
        (Equiv.subtypeUnivEquiv Finset.mem_univ)
        (Equiv.subtypeUnivEquiv Finset.mem_univ) = A := by
  ext i j
  rfl

end Core

/-! ### 2. Bridges to `Matrix.principalMinor` and leading principal submatrices -/

section Bridges

variable {n R : Type*}

/-- The determinant of `A.finsetPrincipalSubmatrix s` is `A.principalMinor s`. -/
@[simp]
theorem det_finsetPrincipalSubmatrix_eq_principalMinor [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).det = A.principalMinor s := by
  rw [finsetPrincipalSubmatrix_def, principalMinor_def]

/-- The determinant of `A.principalSubmatrix (s : Set n)` equals `A.principalMinor s`. -/
theorem det_principalSubmatrix_coe_eq_principalMinor [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (s : Finset n) :
    (A.principalSubmatrix (s : Set n)).det = A.principalMinor s := by
  rw [← reindex_finsetPrincipalSubmatrix_coe, det_reindex_self,
    det_finsetPrincipalSubmatrix_eq_principalMinor]

/-- On a finite index type, the determinant of `A.principalSubmatrix s` equals
`A.principalMinor s.toFinset`. -/
theorem det_principalSubmatrix_eq_principalMinor_toFinset [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (s : Set n) [DecidablePred (· ∈ s)] :
    (A.principalSubmatrix s).det = A.principalMinor s.toFinset := by
  let e : ↥s.toFinset ≃ ↥s := Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset
  have h : (A.finsetPrincipalSubmatrix s.toFinset).reindex e e = A.principalSubmatrix s := by
    ext i j
    rfl
  rw [← h, det_reindex_self, det_finsetPrincipalSubmatrix_eq_principalMinor]

/-- Canonical equivalence between `{i : Fin m | i.val < p}` and `Fin p` for `p ≤ m`. -/
def finLtEquiv {m p : ℕ} (hp : p ≤ m) : ↥{i : Fin m | i.val < p} ≃ Fin p where
  toFun i := ⟨i.val.val, i.property⟩
  invFun i := ⟨Fin.castLE hp i, i.isLt⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

@[simp]
theorem finLtEquiv_apply {m p : ℕ} (hp : p ≤ m) (i : ↥{i : Fin m | i.val < p}) :
    (finLtEquiv hp i).val = i.val.val := by
  rfl

@[simp]
theorem finLtEquiv_symm_apply {m p : ℕ} (hp : p ≤ m) (i : Fin p) :
    ((finLtEquiv hp).symm i).val = Fin.castLE hp i := by
  rfl

/-- Canonical equivalence between the image finset of `Fin.castLE hp` and `Fin p`. -/
def finCastLEMemEquiv {m p : ℕ} (hp : p ≤ m) :
    ↥(Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩) ≃ Fin p where
  toFun i := ⟨i.val.val, by
    rcases Finset.mem_map.mp i.property with ⟨j, _, hj⟩
    rw [← hj]
    exact j.isLt⟩
  invFun i := ⟨Fin.castLE hp i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

@[simp]
theorem finCastLEMemEquiv_apply {m p : ℕ} (hp : p ≤ m)
    (i : ↥(Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩)) :
    (finCastLEMemEquiv hp i).val = i.val.val := by
  rfl

@[simp]
theorem finCastLEMemEquiv_symm_apply {m p : ℕ} (hp : p ≤ m) (i : Fin p) :
    ((finCastLEMemEquiv hp).symm i).val = Fin.castLE hp i := by
  rfl

/-- Reindexing `A.principalSubmatrix {i : Fin m | i.val < p}` yields
`A.leadingPrincipalSubmatrix hp`. -/
theorem reindex_principalSubmatrix_lt_eq_leadingPrincipalSubmatrix {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (A.principalSubmatrix {i : Fin m | i.val < p}).reindex (finLtEquiv hp) (finLtEquiv hp) =
      A.leadingPrincipalSubmatrix hp := by
  ext i j
  simp [leadingPrincipalSubmatrix_apply, reindex_apply]

/-- The determinant of `A.principalSubmatrix {i : Fin m | i.val < p}` equals
`A.leadingPrincipalMinor hp`. -/
theorem det_principalSubmatrix_lt_eq_leadingPrincipalMinor {m p : ℕ} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (A.principalSubmatrix {i : Fin m | i.val < p}).det = A.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def, ← reindex_principalSubmatrix_lt_eq_leadingPrincipalSubmatrix A hp,
    det_reindex_self]

/-- Reindexing the finset principal submatrix on the image of `Fin.castLE hp` yields
`A.leadingPrincipalSubmatrix hp`. -/
theorem reindex_finsetPrincipalSubmatrix_castLE_eq_leadingPrincipalSubmatrix {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (A.finsetPrincipalSubmatrix
        (Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩)).reindex
        (finCastLEMemEquiv hp) (finCastLEMemEquiv hp) =
      A.leadingPrincipalSubmatrix hp := by
  ext i j
  simp [leadingPrincipalSubmatrix_apply, reindex_apply]

/-- The determinant of the finset principal submatrix on the image of `Fin.castLE hp` equals
`A.leadingPrincipalMinor hp`. -/
theorem det_finsetPrincipalSubmatrix_castLE_eq_leadingPrincipalMinor {m p : ℕ} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hp : p ≤ m) :
    (A.finsetPrincipalSubmatrix
        (Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩)).det =
      A.leadingPrincipalMinor hp := by
  rw [det_finsetPrincipalSubmatrix_eq_principalMinor, leadingPrincipalMinor_eq_principalMinor]

end Bridges

/-! ### 3. Preservation of matrix properties and principal minor signs -/

section Preservation

variable {n R 𝕜 : Type*}

/-- Every set-indexed principal submatrix of a symmetric matrix is symmetric. -/
theorem IsSymm.principalSubmatrix {A : Matrix n n R} (hA : A.IsSymm) (s : Set n) :
    (A.principalSubmatrix s).IsSymm :=
  hA.submatrix Subtype.val

/-- Every finset-indexed principal submatrix of a symmetric matrix is symmetric. -/
theorem IsSymm.finsetPrincipalSubmatrix {A : Matrix n n R} (hA : A.IsSymm) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).IsSymm :=
  hA.submatrix Subtype.val

/-- Every set-indexed principal submatrix of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.principalSubmatrix [Star R] {A : Matrix n n R} (hA : A.IsHermitian)
    (s : Set n) : (A.principalSubmatrix s).IsHermitian :=
  hA.submatrix Subtype.val

/-- Every finset-indexed principal submatrix of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.finsetPrincipalSubmatrix [Star R] {A : Matrix n n R} (hA : A.IsHermitian)
    (s : Finset n) : (A.finsetPrincipalSubmatrix s).IsHermitian :=
  hA.submatrix Subtype.val

/-- Every set-indexed principal submatrix of a positive semidefinite matrix is
positive semidefinite. -/
theorem PosSemidef.principalSubmatrix [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosSemidef) (s : Set n) :
    (A.principalSubmatrix s).PosSemidef :=
  hA.submatrix Subtype.val

/-- Every finset-indexed principal submatrix of a positive semidefinite matrix is
positive semidefinite. -/
theorem PosSemidef.finsetPrincipalSubmatrix [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosSemidef) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).PosSemidef :=
  hA.submatrix Subtype.val

/-- Every set-indexed principal submatrix of a positive definite matrix is positive definite. -/
theorem PosDef.principalSubmatrix [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosDef) (s : Set n) :
    (A.principalSubmatrix s).PosDef :=
  hA.submatrix Subtype.val_injective

/-- Every finset-indexed principal submatrix of a positive definite matrix is positive definite. -/
theorem PosDef.finsetPrincipalSubmatrix [CommRing R] [PartialOrder R] [StarRing R]
    {A : Matrix n n R} (hA : A.PosDef) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).PosDef :=
  hA.submatrix Subtype.val_injective

/-- Every set-indexed principal submatrix of a diagonal matrix is diagonal. -/
theorem IsDiag.principalSubmatrix [Zero R] {A : Matrix n n R} (hA : A.IsDiag) (s : Set n) :
    (A.principalSubmatrix s).IsDiag :=
  hA.submatrix Subtype.val_injective

/-- Every finset-indexed principal submatrix of a diagonal matrix is diagonal. -/
theorem IsDiag.finsetPrincipalSubmatrix [Zero R] {A : Matrix n n R} (hA : A.IsDiag)
    (s : Finset n) : (A.finsetPrincipalSubmatrix s).IsDiag :=
  hA.submatrix Subtype.val_injective

/-- Every principal minor of a Hermitian matrix over a star commutative ring is self-adjoint. -/
theorem IsHermitian.principalMinor_star_eq [DecidableEq n] [CommRing R] [StarRing R]
    {A : Matrix n n R} (hA : A.IsHermitian) (s : Finset n) :
    star (A.principalMinor s) = A.principalMinor s := by
  rw [← det_finsetPrincipalSubmatrix_eq_principalMinor, ← det_conjTranspose,
    (hA.finsetPrincipalSubmatrix s).eq]

/-- The determinant of a Hermitian matrix over an `RCLike` scalar field has zero imaginary part. -/
theorem IsHermitian.im_det_eq_zero [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.im A.det = 0 := by
  refine RCLike.conj_eq_iff_im.mp ?_
  change star A.det = A.det
  rw [← det_conjTranspose, hA.eq]

/-- Every principal minor of a Hermitian matrix over an `RCLike` field has zero imaginary part. -/
theorem IsHermitian.im_principalMinor_eq_zero [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : Finset n) :
    RCLike.im (A.principalMinor s) = 0 := by
  rw [← det_finsetPrincipalSubmatrix_eq_principalMinor]
  exact (hA.finsetPrincipalSubmatrix s).im_det_eq_zero

/-- Every principal minor of a Hermitian matrix over an `RCLike` field equals the coercion of
its real part. -/
theorem IsHermitian.principalMinor_eq_ofReal_re [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : Finset n) :
    A.principalMinor s = (RCLike.re (A.principalMinor s) : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  change star (A.principalMinor s) = A.principalMinor s
  exact hA.principalMinor_star_eq s

/-- Every principal minor of a positive semidefinite matrix over an `RCLike` field is
nonnegative in the star order. -/
theorem PosSemidef.principalMinor_nonneg [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (s : Finset n) :
    0 ≤ A.principalMinor s := by
  rw [← det_finsetPrincipalSubmatrix_eq_principalMinor]
  exact (hA.finsetPrincipalSubmatrix s).det_nonneg

/-- Every principal minor of a positive semidefinite matrix over an `RCLike` field has
nonnegative real part. -/
theorem PosSemidef.re_principalMinor_nonneg [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (s : Finset n) :
    0 ≤ RCLike.re (A.principalMinor s) :=
  (RCLike.nonneg_iff.mp (hA.principalMinor_nonneg s)).1

/-- Every principal minor of a positive definite matrix over an ordered star ring is
strictly positive. -/
theorem PosDef.principalMinor_pos_of_isOrderedRing [DecidableEq n] [CommRing R] [PartialOrder R]
    [StarRing R] [Nontrivial R] [IsOrderedRing R] [PosMulReflectLT R]
    {A : Matrix n n R} (hA : A.PosDef) (s : Finset n) :
    0 < A.principalMinor s := by
  rw [← det_finsetPrincipalSubmatrix_eq_principalMinor]
  exact (hA.finsetPrincipalSubmatrix s).det_pos

/-- Every principal minor of a positive definite matrix over an `RCLike` field is strictly
positive in the star order. -/
theorem PosDef.principalMinor_pos [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (s : Finset n) :
    0 < A.principalMinor s := by
  have hB : (A.finsetPrincipalSubmatrix s).PosDef := hA.finsetPrincipalSubmatrix s
  rw [← det_finsetPrincipalSubmatrix_eq_principalMinor, hB.isHermitian.det_eq_prod_eigenvalues]
  have hprod : 0 < ∏ i : ↥s, hB.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hB.eigenvalues_pos i
  have hmap :
      (∏ i : ↥s, (hB.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : ↥s, hB.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
    simp [RCLike.algebraMap_eq_ofReal]
  rw [hmap]
  exact RCLike.pos_iff.mpr ⟨by rw [RCLike.ofReal_re]; exact hprod, RCLike.ofReal_im _⟩

/-- Every principal minor of a positive definite matrix over an `RCLike` field has strictly
positive real part. -/
theorem PosDef.re_principalMinor_pos [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (s : Finset n) :
    0 < RCLike.re (A.principalMinor s) :=
  (RCLike.pos_iff.mp (hA.principalMinor_pos s)).1

end Preservation

/-! ### 4. Trace sums and characteristic polynomial bridge -/

section TraceAndCharpoly

variable {n R : Type*}

/-- The trace of a finset-indexed principal submatrix is the sum of diagonal entries over `s`. -/
@[simp]
theorem trace_finsetPrincipalSubmatrix [AddCommMonoid R] (A : Matrix n n R) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).trace = ∑ i ∈ s, A i i := by
  rw [Matrix.trace, diag_finsetPrincipalSubmatrix]
  exact Finset.sum_coe_sort s (fun i ↦ A i i)

/-- The trace of a set-indexed principal submatrix is the sum of diagonal entries over `s`. -/
theorem trace_principalSubmatrix [AddCommMonoid R] (A : Matrix n n R) (s : Set n) [Fintype s] :
    (A.principalSubmatrix s).trace = ∑ i : s, A i.val i.val := by
  rfl

/-- The traces of complementary principal submatrices sum to the trace of `A`. -/
theorem trace_finsetPrincipalSubmatrix_add_compl [Fintype n] [DecidableEq n] [AddCommMonoid R]
    (A : Matrix n n R) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).trace + (A.finsetPrincipalSubmatrix sᶜ).trace = A.trace := by
  rw [trace_finsetPrincipalSubmatrix, trace_finsetPrincipalSubmatrix,
    Finset.sum_add_sum_compl, Matrix.trace]
  rfl

/-- Counting `k`-element subsets of a finite type that contain a fixed element `i`. -/
private theorem card_powersetCard_filter_mem [Fintype n] [DecidableEq n] (i : n) {k : ℕ}
    (hk : 1 ≤ k) :
    ((Finset.univ.powersetCard k).filter (i ∈ ·)).card =
      Nat.choose (Fintype.card n - 1) (k - 1) := by
  have hbij :
      ((Finset.univ.erase i).powersetCard (k - 1)).card =
        ((Finset.univ.powersetCard k).filter (i ∈ ·)).card := by
    refine Finset.card_bij (fun t _ ↦ insert i t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hi : i ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t⟩
      rw [Finset.card_insert_of_notMem hi, ht.2]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_powersetCard] at ht₁ ht₂
      have hi₁ : i ∉ t₁ := fun h ↦ (Finset.mem_erase.mp (ht₁.1 h)).1 rfl
      have hi₂ : i ∉ t₂ := fun h ↦ (Finset.mem_erase.mp (ht₂.1 h)).1 rfl
      have h1 := congrArg (fun u ↦ u.erase i) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      refine ⟨s.erase i, ?_, Finset.insert_erase hs.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i (Finset.subset_univ s), ?_⟩
      rw [Finset.card_erase_of_mem hs.2, hs.1.2]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- Counting all finite subsets of a finite type that contain a fixed element `i`. -/
private theorem card_univ_filter_mem [Fintype n] [DecidableEq n] (i : n) :
    ((Finset.univ : Finset (Finset n)).filter (i ∈ ·)).card = 2 ^ (Fintype.card n - 1) := by
  have hbij :
      ((Finset.univ.erase i).powerset).card =
        ((Finset.univ : Finset (Finset n)).filter (i ∈ ·)).card := by
    refine Finset.card_bij (fun t _ ↦ insert i t) ?_ ?_ ?_
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_powerset] at ht₁ ht₂
      have hi₁ : i ∉ t₁ := fun h ↦ (Finset.mem_erase.mp (ht₁ h)).1 rfl
      have hi₂ : i ∉ t₂ := fun h ↦ (Finset.mem_erase.mp (ht₂ h)).1 rfl
      have h1 := congrArg (fun u ↦ u.erase i) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨s.erase i, ?_, Finset.insert_erase hs.2⟩
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i (Finset.subset_univ s)
  rw [← hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- The sum of traces over all `k × k` principal submatrices equals
`Nat.choose (Fintype.card n - 1) (k - 1) * A.trace` whenever `1 ≤ k`. -/
theorem sum_trace_finsetPrincipalSubmatrix_powersetCard [Fintype n] [Semiring R]
    (A : Matrix n n R) {k : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.univ.powersetCard k, (A.finsetPrincipalSubmatrix s).trace =
      (Nat.choose (Fintype.card n - 1) (k - 1) : R) * A.trace := by
  classical
  simp_rw [trace_finsetPrincipalSubmatrix]
  calc
    ∑ s ∈ Finset.univ.powersetCard k, ∑ i ∈ s, A i i
        = ∑ s ∈ Finset.univ.powersetCard k, ∑ i : n, if i ∈ s then A i i else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : n, ∑ s ∈ Finset.univ.powersetCard k, if i ∈ s then A i i else 0 :=
          Finset.sum_comm
    _ = ∑ i : n, ((Finset.univ.powersetCard k).filter (i ∈ ·)).card • A i i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]
    _ = ∑ i : n, (Nat.choose (Fintype.card n - 1) (k - 1) : R) * A i i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [card_powersetCard_filter_mem i hk, nsmul_eq_mul]
    _ = (Nat.choose (Fintype.card n - 1) (k - 1) : R) * A.trace := by
          rw [← Finset.mul_sum, Matrix.trace]
          rfl

/-- The sum of traces over all principal submatrices of `A` equals
`2 ^ (Fintype.card n - 1) * A.trace`. -/
theorem sum_trace_finsetPrincipalSubmatrix_univ [Fintype n] [Semiring R]
    (A : Matrix n n R) :
    ∑ s : Finset n, (A.finsetPrincipalSubmatrix s).trace =
      (2 ^ (Fintype.card n - 1) : R) * A.trace := by
  classical
  simp_rw [trace_finsetPrincipalSubmatrix]
  calc
    ∑ s : Finset n, ∑ i ∈ s, A i i
        = ∑ s : Finset n, ∑ i : n, if i ∈ s then A i i else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : n, ∑ s : Finset n, if i ∈ s then A i i else 0 := Finset.sum_comm
    _ = ∑ i : n, ((Finset.univ : Finset (Finset n)).filter (i ∈ ·)).card • A i i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]
    _ = ∑ i : n, (2 ^ (Fintype.card n - 1) : R) * A i i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [card_univ_filter_mem i, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 ^ (Fintype.card n - 1) : R) * A.trace := by
          rw [← Finset.mul_sum, Matrix.trace]
          rfl

/-- Characteristic polynomial coefficients expressed directly as signed sums of determinants
of `k × k` principal submatrices. -/
theorem coeff_charpoly_sub_eq_sum_det_finsetPrincipalSubmatrix [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) {k : ℕ} (hk : k ≤ Fintype.card n) :
    A.charpoly.coeff (Fintype.card n - k) =
      (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k, (A.finsetPrincipalSubmatrix s).det := by
  rw [coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hk, principalMinorSum_def]
  simp_rw [det_finsetPrincipalSubmatrix_eq_principalMinor]

end TraceAndCharpoly

/-! ### 5. Principal Schur complement -/

section PrincipalSchurComplement

variable {n R 𝕜 : Type*}

/-- The Schur complement of the principal block `A.finsetPrincipalSubmatrix s` inside `A`. -/
noncomputable def principalSchurComplement [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (s : Finset n) : Matrix ↥sᶜ ↥sᶜ R :=
  A.finsetPrincipalSubmatrix sᶜ -
    A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n) *
      (A.finsetPrincipalSubmatrix s)⁻¹ *
      A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n)

/-- Definitional unfolding of `Matrix.principalSchurComplement`. -/
theorem principalSchurComplement_def [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (s : Finset n) :
    A.principalSchurComplement s =
      A.finsetPrincipalSubmatrix sᶜ -
        A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n) *
          (A.finsetPrincipalSubmatrix s)⁻¹ *
          A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n) := by
  rfl

/-- Partitioning `n` into `↥s ⊕ ↥sᶜ` for a finset `s : Finset n`. -/
private def finsetSumComplEquiv [Fintype n] [DecidableEq n] (s : Finset n) :
    ↥s ⊕ ↥sᶜ ≃ n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : i ∈ s then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.property]
    | inr i =>
      have hi : i.val ∉ s := Finset.mem_compl.mp i.property
      simp [hi]
  right_inv i := by
    by_cases h : i ∈ s <;> simp [h]

private theorem submatrix_finsetSumComplEquiv_eq_fromBlocks [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (s : Finset n) :
    A.submatrix (finsetSumComplEquiv s) (finsetSumComplEquiv s) =
      fromBlocks
        (A.finsetPrincipalSubmatrix s)
        (A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n))
        (A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n))
        (A.finsetPrincipalSubmatrix sᶜ) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Schur determinant identity for a principal submatrix with unit principal minor:
`A.det = A.principalMinor s * (A.principalSchurComplement s).det`. -/
theorem det_eq_principalMinor_mul_det_principalSchurComplement [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) (s : Finset n) (hs : IsUnit (A.principalMinor s)) :
    A.det = A.principalMinor s * (A.principalSchurComplement s).det := by
  have hs' : IsUnit (A.finsetPrincipalSubmatrix s).det := by
    rwa [det_finsetPrincipalSubmatrix_eq_principalMinor]
  have hunit : IsUnit (A.finsetPrincipalSubmatrix s) :=
    (isUnit_iff_isUnit_det _).mpr hs'
  let _ : Invertible (A.finsetPrincipalSubmatrix s) := hunit.invertible
  rw [← det_submatrix_equiv_self (finsetSumComplEquiv s) A,
    submatrix_finsetSumComplEquiv_eq_fromBlocks, det_fromBlocks₁₁,
    det_finsetPrincipalSubmatrix_eq_principalMinor, invOf_eq_nonsing_inv,
    ← principalSchurComplement_def]

/-- The principal Schur complement of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.principalSchurComplement [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) (s : Finset n) :
    (A.principalSchurComplement s).IsHermitian := by
  rw [principalSchurComplement_def]
  have hBC :
      (A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n))ᴴ =
        A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n) := by
    ext i j
    exact hA.apply i.val j.val
  have hCB :
      (A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n))ᴴ =
        A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n) := by
    ext i j
    exact hA.apply i.val j.val
  have hinv : ((A.finsetPrincipalSubmatrix s)⁻¹)ᴴ = (A.finsetPrincipalSubmatrix s)⁻¹ := by
    rw [conjTranspose_nonsing_inv, (hA.finsetPrincipalSubmatrix s).eq]
  refine (hA.finsetPrincipalSubmatrix sᶜ).sub ?_
  change (A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n) *
      (A.finsetPrincipalSubmatrix s)⁻¹ *
      A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n))ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, hBC, hCB, hinv, Matrix.mul_assoc]

/-- Schur complement criterion for positive semidefiniteness of a Hermitian matrix with
positive definite principal block `s`. -/
theorem IsHermitian.posSemidef_iff_principalSchurComplement [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : Finset n}
    (hs : (A.finsetPrincipalSubmatrix s).PosDef) :
    A.PosSemidef ↔ (A.principalSchurComplement s).PosSemidef := by
  have hBC :
      (A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n))ᴴ =
        A.submatrix (Subtype.val : ↥sᶜ → n) (Subtype.val : ↥s → n) := by
    ext i j
    exact hA.apply i.val j.val
  let _ : Invertible (A.finsetPrincipalSubmatrix s) := hs.isUnit.invertible
  rw [← posSemidef_submatrix_equiv (finsetSumComplEquiv s),
    submatrix_finsetSumComplEquiv_eq_fromBlocks, ← hBC,
    PosDef.fromBlocks₁₁ (A.submatrix (Subtype.val : ↥s → n) (Subtype.val : ↥sᶜ → n))
      (A.finsetPrincipalSubmatrix sᶜ) hs,
    principalSchurComplement_def, hBC]

/-- Schur complement criterion for positive definiteness of a Hermitian matrix with
positive definite principal block `s`. -/
theorem IsHermitian.posDef_iff_principalSchurComplement [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : Finset n}
    (hs : (A.finsetPrincipalSubmatrix s).PosDef) :
    A.PosDef ↔ (A.principalSchurComplement s).PosDef := by
  have hdet_unit : IsUnit (A.principalMinor s) := by
    rw [← det_finsetPrincipalSubmatrix_eq_principalMinor]
    exact (isUnit_iff_isUnit_det _).mp hs.isUnit
  have hunit_iff : IsUnit A ↔ IsUnit (A.principalSchurComplement s) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det,
      det_eq_principalMinor_mul_det_principalSchurComplement A s hdet_unit,
      IsUnit.mul_iff, and_iff_right hdet_unit]
  constructor
  · intro hP
    exact ((hA.posSemidef_iff_principalSchurComplement hs).mp hP.posSemidef).posDef_iff_isUnit.mpr
      (hunit_iff.mp hP.isUnit)
  · intro hS
    exact ((hA.posSemidef_iff_principalSchurComplement hs).mpr hS.posSemidef).posDef_iff_isUnit.mpr
      (hunit_iff.mpr hS.isUnit)

/-- Every principal Schur complement of a positive definite matrix is positive definite. -/
theorem PosDef.principalSchurComplement [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) (s : Finset n) :
    (A.principalSchurComplement s).PosDef :=
  (hA.isHermitian.posDef_iff_principalSchurComplement (hA.finsetPrincipalSubmatrix s)).mp hA

end PrincipalSchurComplement

/-! ### 6. Non-degenerate concrete `Fin 3` witness -/

section Witness

/-- A concrete non-diagonal `3 × 3` real symmetric positive definite matrix with entries
`4, 5, 6` on the diagonal and `1` off the diagonal. -/
def witnessThreePosDef : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (4 : ℝ) + (i : ℝ) else 1

/-- Entrywise evaluation of `Matrix.witnessThreePosDef`. -/
@[simp]
theorem witnessThreePosDef_apply (i j : Fin 3) :
    witnessThreePosDef i j = if i = j then (4 : ℝ) + (i : ℝ) else 1 := by
  rfl

/-- `Matrix.witnessThreePosDef` is symmetric (and hence Hermitian). -/
theorem witnessThreePosDef_isHermitian : witnessThreePosDef.IsHermitian := by
  rw [IsHermitian.ext_iff]
  intro i j
  by_cases h : i = j <;> simp [h, eq_comm]

/-- `Matrix.witnessThreePosDef` is positive definite. -/
theorem witnessThreePosDef_posDef : witnessThreePosDef.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos witnessThreePosDef_isHermitian fun x hx ↦ ?_
  have hsum :
      star x ⬝ᵥ witnessThreePosDef *ᵥ x =
        3 * (x 0) ^ 2 + 4 * (x 1) ^ 2 + 5 * (x 2) ^ 2 + (x 0 + x 1 + x 2) ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_three, witnessThreePosDef_apply, star_trivial]
    norm_num
    ring
  rw [hsum]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1 | h2
  · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
  · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
  · have : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1 + x 2)]

/-- The leading `2 × 2` principal minor of `Matrix.witnessThreePosDef` on `{0, 1}` equals `19`. -/
theorem witnessThreePosDef_principalMinor :
    witnessThreePosDef.principalMinor ({0, 1} : Finset (Fin 3)) = 19 := by
  have hlead :
      witnessThreePosDef.leadingPrincipalMinor (show 2 ≤ 3 by decide) =
        witnessThreePosDef.principalMinor ({0, 1} : Finset (Fin 3)) := by
    rw [leadingPrincipalMinor_eq_principalMinor]
    congr 1
  rw [← hlead, leadingPrincipalMinor_def, det_fin_two]
  simp [leadingPrincipalSubmatrix_apply, witnessThreePosDef_apply]
  norm_num

/-- Complementary principal submatrix traces of `Matrix.witnessThreePosDef` sum to `15`. -/
theorem witnessThreePosDef_trace_add_compl :
    (witnessThreePosDef.finsetPrincipalSubmatrix ({0, 1} : Finset (Fin 3))).trace +
      (witnessThreePosDef.finsetPrincipalSubmatrix ({0, 1} : Finset (Fin 3))ᶜ).trace = 15 := by
  rw [trace_finsetPrincipalSubmatrix_add_compl, Matrix.trace]
  simp [Fin.sum_univ_three, witnessThreePosDef_apply]
  norm_num

/-- Concrete verification of `Matrix.principalSubmatrix` on `Matrix.witnessThreePosDef` for
`{i : Fin 3 | i.val < 2}`: the submatrix is positive definite with determinant `19`. -/
theorem witnessThreePosDef_principalSubmatrix :
    (witnessThreePosDef.principalSubmatrix {i : Fin 3 | i.val < 2}).PosDef ∧
      (witnessThreePosDef.principalSubmatrix {i : Fin 3 | i.val < 2}).det = 19 := by
  refine ⟨witnessThreePosDef_posDef.principalSubmatrix _, ?_⟩
  rw [det_principalSubmatrix_lt_eq_leadingPrincipalMinor witnessThreePosDef (show 2 ≤ 3 by decide),
    leadingPrincipalMinor_eq_principalMinor]
  have hs :
      Finset.univ.map ⟨Fin.castLE (show 2 ≤ 3 by decide), Fin.castLE_injective _⟩ =
        ({0, 1} : Finset (Fin 3)) := by
    decide
  rw [hs]
  exact witnessThreePosDef_principalMinor

/-- Concrete verification of `det_eq_principalMinor_mul_det_principalSchurComplement` on
`Matrix.witnessThreePosDef` for `s = {0, 1}`: `det = 107`, principal minor `= 19`, and
Schur complement determinant `= 107 / 19`. -/
theorem witnessThreePosDef_det_schur :
    witnessThreePosDef.det = 107 ∧
      (witnessThreePosDef.principalSchurComplement ({0, 1} : Finset (Fin 3))).det = 107 / 19 := by
  have hdet : witnessThreePosDef.det = 107 := by
    rw [det_fin_three]
    simp [witnessThreePosDef_apply]
    norm_num
  have hminor : witnessThreePosDef.principalMinor ({0, 1} : Finset (Fin 3)) = 19 :=
    witnessThreePosDef_principalMinor
  have hunit : IsUnit (witnessThreePosDef.principalMinor ({0, 1} : Finset (Fin 3))) := by
    rw [hminor]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hschur :=
    det_eq_principalMinor_mul_det_principalSchurComplement witnessThreePosDef
      ({0, 1} : Finset (Fin 3)) hunit
  rw [hdet, hminor] at hschur
  refine ⟨hdet, ?_⟩
  linarith

end Witness

end Matrix
