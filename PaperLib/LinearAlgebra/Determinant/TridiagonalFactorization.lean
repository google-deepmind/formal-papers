module

public import PaperLib.LinearAlgebra.Determinant.TridiagonalPivot
public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Analysis.Matrix.Order

/-!
# Tridiagonal LU Factorizations, Pivot Recurrences, and Positive Definiteness

Structural representations, bidiagonal Doolittle and Crout LU factorizations, and the symmetric
positive-definiteness criterion for general `n × n` tridiagonal matrices
`Matrix.tridiagonalMatrix a b c n` (subdiagonal `a`, main diagonal `b`, superdiagonal `c`) in
terms of the recursive pivot sequence `Matrix.tridiagonalPivot a b c`:

1. **General tridiagonal representation and symmetry**: universality of `Matrix.tridiagonalMatrix`
   (`Matrix.IsTridiagonal.eq_tridiagonalMatrix`), symmetry and real-Hermitian characterizations
   (`Matrix.tridiagonalMatrix_isSymm_iff`, `Matrix.tridiagonalMatrix_isHermitian_real_iff`), and
   leading principal minor reduction (`Matrix.det_submatrix_castLE_tridiagonalMatrix`).
2. **Additional pivot identities**: transpose invariance (`Matrix.tridiagonalPivot_swap`), prefix
   congruence (`Matrix.tridiagonalPivot_congr`), and the two-term principal-minor recurrence
   (`Matrix.det_tridiagonalMatrix_succ_eq_tridiagonalPivot_mul`).
3. **Doolittle and Crout LU factorizations**: unitriangular transpose duality between
   `Matrix.IsUnitLowerTriangular` and `Matrix.IsUpperUnitriangular`, explicit bidiagonal factors
   `Matrix.tridiagonalDoolittleL`, `Matrix.tridiagonalDoolittleU`, `Matrix.tridiagonalCroutL`,
   `Matrix.tridiagonalCroutU`, exact factorizations `L_D * U_D = T_n`, `L_C * U_C = T_n`,
   `L_D * D * U_C = T_n`, symmetric `L_D * D * L_Dᵀ = T_n`, and uniqueness under nonzero pivots.
4. **Real symmetric positive-definiteness criterion**: equivalence
   `Matrix.posDef_tridiagonalMatrix_iff_forall_tridiagonalPivot_pos`
   (`T_n.PosDef ↔ ∀ i, 0 < d i`) and its symmetric-parameter form
   `Matrix.posDef_symm_tridiagonalMatrix_iff`.

## Main declarations

* `Matrix.IsTridiagonal.eq_tridiagonalMatrix`, `Matrix.tridiagonalMatrix_isSymm_iff`,
  `Matrix.tridiagonalMatrix_isHermitian_real_iff`, `Matrix.det_submatrix_castLE_tridiagonalMatrix`.
* `Matrix.tridiagonalPivot_swap`, `Matrix.tridiagonalPivot_congr`,
  `Matrix.det_tridiagonalMatrix_succ_eq_tridiagonalPivot_mul`.
* `Matrix.isUnitLowerTriangular_transpose_iff`, `Matrix.IsUnitLowerTriangular.transpose`,
  `Matrix.IsUpperUnitriangular.transpose`.
* `Matrix.tridiagonalDoolittleL`, `Matrix.tridiagonalDoolittleU`, `Matrix.tridiagonalCroutL`,
  `Matrix.tridiagonalCroutU`, `Matrix.tridiagonalDoolittleL_mul_tridiagonalDoolittleU`,
  `Matrix.tridiagonalCroutL_mul_tridiagonalCroutU`,
  `Matrix.tridiagonalDoolittleL_mul_diagonal_mul_tridiagonalCroutU`,
  `Matrix.tridiagonalDoolittleL_mul_diagonal_mul_transpose`,
  `Matrix.eq_tridiagonalDoolittle_of_mul_eq`, `Matrix.eq_tridiagonalCrout_of_mul_eq`.
* `Matrix.tridiagonalPivot_pos_of_posDef`,
  `Matrix.posDef_tridiagonalMatrix_of_tridiagonalPivot_pos`,
  `Matrix.posDef_tridiagonalMatrix_iff_forall_tridiagonalPivot_pos`,
  `Matrix.posDef_symm_tridiagonalMatrix_iff`.

## References

* Moawwad El-Mikkawy, AbdelRahman Karawia, *A Hybrid Numerical Algorithm for Evaluating n-th
  Order Tridiagonal Determinants*, arXiv:2207.11157 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. General tridiagonal representation and symmetry -/

section Representation

variable {R : Type*}

/-- Every tridiagonal matrix `T : Matrix (Fin n) (Fin n) R` coincides with
`Matrix.tridiagonalMatrix` parameterized by its subdiagonal, main diagonal, and superdiagonal
entries. -/
theorem IsTridiagonal.eq_tridiagonalMatrix [Zero R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsTridiagonal) :
    T = tridiagonalMatrix
      (fun j ↦ if h : j + 1 < n then T ⟨j + 1, h⟩ ⟨j, Nat.lt_of_succ_lt h⟩ else 0)
      (fun i ↦ if h : i < n then T ⟨i, h⟩ ⟨i, h⟩ else 0)
      (fun i ↦ if h : i + 1 < n then T ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 0) n := by
  let sub : ℕ → R := fun j ↦ if h : j + 1 < n then T ⟨j + 1, h⟩ ⟨j, Nat.lt_of_succ_lt h⟩ else 0
  let diag : ℕ → R := fun i ↦ if h : i < n then T ⟨i, h⟩ ⟨i, h⟩ else 0
  let sup : ℕ → R := fun i ↦ if h : i + 1 < n then T ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ else 0
  change T = tridiagonalMatrix sub diag sup n
  have hdiag : ∀ i : Fin n, diag i = T i i := fun i ↦ by simp [diag, i.isLt]
  have hsup : ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), sup i = T i ⟨(i : ℕ) + 1, hi⟩ :=
    fun i hi ↦ by simp [sup, hi]
  have hsub : ∀ (j : Fin n) (hj : (j : ℕ) + 1 < n), sub j = T ⟨(j : ℕ) + 1, hj⟩ j :=
    fun j hj ↦ by simp [sub, hj]
  ext i j
  rw [tridiagonalMatrix_apply]
  split_ifs with h1 h2 h3
  · rw [hdiag i, show j = i from Fin.ext h1.symm]
  · rw [hsup i (by omega)]
    exact congrArg (T i) (Fin.ext h2.symm)
  · rw [hsub j (by omega)]
    exact congrArg (fun r ↦ T r j) (Fin.ext h3)
  · exact isTridiagonal_iff.mp hT i j (by omega)

/-- A tridiagonal matrix `tridiagonalMatrix a b c n` is symmetric if and only if its subdiagonal
`a` and superdiagonal `c` agree on all valid off-diagonal indices `i + 1 < n`. -/
theorem tridiagonalMatrix_isSymm_iff [Zero R] (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).IsSymm ↔ ∀ i, i + 1 < n → a i = c i := by
  constructor
  · intro hsym i hi
    have hij := congrFun (congrFun hsym ⟨i, Nat.lt_of_succ_lt hi⟩) ⟨i + 1, hi⟩
    rw [transpose_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply] at hij
    dsimp only at hij
    split_ifs at hij <;> first | exact hij | omega
  · intro h
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    rw [transpose_apply, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; omega)
      | (exact congrArg b (by omega))
      | (refine h i ?_; omega)
      | (refine (h j ?_).symm; omega)

/-- Over `ℝ`, `tridiagonalMatrix a b c n` is Hermitian if and only if `a i = c i` for all
`i + 1 < n`. -/
theorem tridiagonalMatrix_isHermitian_real_iff (a b c : ℕ → ℝ) (n : ℕ) :
    (tridiagonalMatrix a b c n).IsHermitian ↔ ∀ i, i + 1 < n → a i = c i := by
  rw [isHermitian_iff_isSymm, tridiagonalMatrix_isSymm_iff]

/-- The leading `k × k` principal minor of `tridiagonalMatrix a b c n` (`k ≤ n`) equals
`(tridiagonalMatrix a b c k).det`. -/
theorem det_submatrix_castLE_tridiagonalMatrix [CommRing R] (a b c : ℕ → R) {k n : ℕ}
    (hk : k ≤ n) :
    ((tridiagonalMatrix a b c n).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (tridiagonalMatrix a b c k).det := by
  rw [submatrix_castLE_tridiagonalMatrix]

end Representation

/-! ### 2. Additional tridiagonal pivot identities -/

section PivotAPI

variable {K : Type*} [Field K]

/-- Exchanging subdiagonal and superdiagonal leaves `tridiagonalPivot` invariant. -/
theorem tridiagonalPivot_swap (a b c : ℕ → K) (k : ℕ) :
    tridiagonalPivot c b a k = tridiagonalPivot a b c k := by
  induction k with
  | zero => simp [tridiagonalPivot_zero]
  | succ k ih =>
    rw [tridiagonalPivot_succ, tridiagonalPivot_succ, ih]
    ring

/-- `tridiagonalPivot a b c k` depends only on `a j, c j` for `j < k` and `b j` for `j ≤ k`. -/
theorem tridiagonalPivot_congr {a a' b b' c c' : ℕ → K} {k : ℕ}
    (ha : ∀ j < k, a j = a' j) (hb : ∀ j ≤ k, b j = b' j) (hc : ∀ j < k, c j = c' j) :
    tridiagonalPivot a b c k = tridiagonalPivot a' b' c' k := by
  induction k with
  | zero => exact hb 0 le_rfl
  | succ k ih =>
    rw [tridiagonalPivot_succ, tridiagonalPivot_succ, hb (k + 1) le_rfl,
      ha k (Nat.lt_succ_self k), hc k (Nat.lt_succ_self k),
      ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hb j (Nat.le_succ_of_le hj)) (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj))]

/-- **Two-term principal-minor recurrence**: if the first `i` pivots `tridiagonalPivot a b c r`
(`r < i`) are nonzero, then `(tridiagonalMatrix a b c (i + 1)).det` equals
`tridiagonalPivot a b c i * (tridiagonalMatrix a b c i).det`. -/
theorem det_tridiagonalMatrix_succ_eq_tridiagonalPivot_mul (a b c : ℕ → K) {i : ℕ}
    (hp : ∀ r < i, tridiagonalPivot a b c r ≠ 0) :
    (tridiagonalMatrix a b c (i + 1)).det =
      tridiagonalPivot a b c i * (tridiagonalMatrix a b c i).det := by
  rw [det_tridiagonalMatrix_eq_prod_tridiagonalPivot a b c (fun r hr ↦ hp r (by omega)),
    det_tridiagonalMatrix_eq_prod_tridiagonalPivot a b c (fun r hr ↦ hp r (by omega)),
    Fin.prod_univ_castSucc, mul_comm]
  simp

end PivotAPI

/-! ### 3. Unitriangular transpose duality and Doolittle / Crout LU factorizations -/

section UnitriangularBridge

variable {m R : Type*}

/-- Transposition swaps upper-unitriangular (`IsUpperUnitriangular`) and unit lower-triangular
(`IsUnitLowerTriangular`) matrices. -/
theorem isUnitLowerTriangular_transpose_iff [LT m] [Zero R] [One R] {U : Matrix m m R} :
    Uᵀ.IsUnitLowerTriangular ↔ U.IsUpperUnitriangular := by
  rw [isUnitLowerTriangular_def, isUpperUnitriangular_def]
  exact ⟨fun h ↦ ⟨fun _ _ hij ↦ h.1 (OrderDual.toDual_lt_toDual.mpr hij), h.2⟩,
    fun h ↦ ⟨fun _ _ hij ↦ h.1 (OrderDual.toDual_lt_toDual.mp hij), h.2⟩⟩

/-- Transposing a unit lower-triangular matrix yields an upper-unitriangular matrix. -/
theorem IsUnitLowerTriangular.transpose [LT m] [Zero R] [One R] {L : Matrix m m R}
    (hL : L.IsUnitLowerTriangular) : Lᵀ.IsUpperUnitriangular := by
  rw [← isUnitLowerTriangular_transpose_iff, transpose_transpose]; exact hL

/-- Transposing an upper-unitriangular matrix yields a unit lower-triangular matrix. -/
theorem IsUpperUnitriangular.transpose [LT m] [Zero R] [One R] {U : Matrix m m R}
    (hU : U.IsUpperUnitriangular) : Uᵀ.IsUnitLowerTriangular :=
  isUnitLowerTriangular_transpose_iff.mpr hU

end UnitriangularBridge

section DoolittleCrout

variable {K : Type*} [Field K]

/-- Unit lower bidiagonal factor `L_D` in Doolittle's LU factorization of
`tridiagonalMatrix a b c n`, with unit diagonal and subdiagonal entries
`a j / tridiagonalPivot a b c j` at `(j + 1, j)`. -/
@[expose]
def tridiagonalDoolittleL (a b c : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j : Fin n ↦
    if (i : ℕ) = j then 1
    else if (i : ℕ) = (j : ℕ) + 1 then a j / tridiagonalPivot a b c j
    else 0

/-- Definitional equation for `Matrix.tridiagonalDoolittleL`. -/
theorem tridiagonalDoolittleL_def (a b c : ℕ → K) (n : ℕ) :
    tridiagonalDoolittleL a b c n = of fun i j : Fin n ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then a j / tridiagonalPivot a b c j
      else 0 := rfl

/-- Entrywise evaluation of `Matrix.tridiagonalDoolittleL`. -/
@[simp, grind =]
theorem tridiagonalDoolittleL_apply (a b c : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridiagonalDoolittleL a b c n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then a j / tridiagonalPivot a b c j
      else 0 := rfl

/-- Upper bidiagonal factor `U_D` in Doolittle's LU factorization of
`tridiagonalMatrix a b c n`, with diagonal `tridiagonalPivot a b c i` and superdiagonal `c i`
at `(i, i + 1)`. -/
@[expose]
def tridiagonalDoolittleU (a b c : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j : Fin n ↦
    if (i : ℕ) = j then tridiagonalPivot a b c i
    else if (i : ℕ) + 1 = j then c i
    else 0

/-- Definitional equation for `Matrix.tridiagonalDoolittleU`. -/
theorem tridiagonalDoolittleU_def (a b c : ℕ → K) (n : ℕ) :
    tridiagonalDoolittleU a b c n = of fun i j : Fin n ↦
      if (i : ℕ) = j then tridiagonalPivot a b c i
      else if (i : ℕ) + 1 = j then c i
      else 0 := rfl

/-- Entrywise evaluation of `Matrix.tridiagonalDoolittleU`. -/
@[simp, grind =]
theorem tridiagonalDoolittleU_apply (a b c : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridiagonalDoolittleU a b c n i j =
      if (i : ℕ) = j then tridiagonalPivot a b c i
      else if (i : ℕ) + 1 = j then c i
      else 0 := rfl

/-- Lower bidiagonal factor `L_C` in Crout's LU factorization of `tridiagonalMatrix a b c n`,
with diagonal `tridiagonalPivot a b c i` and subdiagonal `a j` at `(j + 1, j)`. -/
@[expose]
def tridiagonalCroutL (a b c : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j : Fin n ↦
    if (i : ℕ) = j then tridiagonalPivot a b c i
    else if (i : ℕ) = (j : ℕ) + 1 then a j
    else 0

/-- Definitional equation for `Matrix.tridiagonalCroutL`. -/
theorem tridiagonalCroutL_def (a b c : ℕ → K) (n : ℕ) :
    tridiagonalCroutL a b c n = of fun i j : Fin n ↦
      if (i : ℕ) = j then tridiagonalPivot a b c i
      else if (i : ℕ) = (j : ℕ) + 1 then a j
      else 0 := rfl

/-- Entrywise evaluation of `Matrix.tridiagonalCroutL`. -/
@[simp, grind =]
theorem tridiagonalCroutL_apply (a b c : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridiagonalCroutL a b c n i j =
      if (i : ℕ) = j then tridiagonalPivot a b c i
      else if (i : ℕ) = (j : ℕ) + 1 then a j
      else 0 := rfl

/-- Unit upper bidiagonal factor `U_C` in Crout's LU factorization of `tridiagonalMatrix a b c n`,
with unit diagonal and superdiagonal `c i / tridiagonalPivot a b c i` at `(i, i + 1)`. -/
@[expose]
def tridiagonalCroutU (a b c : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j : Fin n ↦
    if (i : ℕ) = j then 1
    else if (i : ℕ) + 1 = j then c i / tridiagonalPivot a b c i
    else 0

/-- Definitional equation for `Matrix.tridiagonalCroutU`. -/
theorem tridiagonalCroutU_def (a b c : ℕ → K) (n : ℕ) :
    tridiagonalCroutU a b c n = of fun i j : Fin n ↦
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then c i / tridiagonalPivot a b c i
      else 0 := rfl

/-- Entrywise evaluation of `Matrix.tridiagonalCroutU`. -/
@[simp, grind =]
theorem tridiagonalCroutU_apply (a b c : ℕ → K) {n : ℕ} (i j : Fin n) :
    tridiagonalCroutU a b c n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then c i / tridiagonalPivot a b c i
      else 0 := rfl

/-- `tridiagonalDoolittleL a b c n` is unit lower triangular. -/
@[simp]
theorem isUnitLowerTriangular_tridiagonalDoolittleL (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalDoolittleL a b c n).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  have hij' : (i : ℕ) < j := hij
  rw [tridiagonalDoolittleL_apply]; split_ifs <;> first | rfl | omega

/-- `tridiagonalDoolittleU a b c n` is upper triangular. -/
@[simp]
theorem isUpperTriangular_tridiagonalDoolittleU (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalDoolittleU a b c n).IsUpperTriangular := by
  intro i j hij
  have hij' : (j : ℕ) < i := hij
  rw [tridiagonalDoolittleU_apply]; split_ifs <;> first | rfl | omega

/-- `tridiagonalCroutL a b c n` is lower triangular. -/
@[simp]
theorem isLowerTriangular_tridiagonalCroutL (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalCroutL a b c n).IsLowerTriangular := by
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  rw [tridiagonalCroutL_apply]; split_ifs <;> first | rfl | omega

/-- `tridiagonalCroutU a b c n` is upper unitriangular. -/
@[simp]
theorem isUpperUnitriangular_tridiagonalCroutU (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalCroutU a b c n).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  have hij' : (j : ℕ) < i := hij
  rw [tridiagonalCroutU_apply]; split_ifs <;> first | rfl | omega

/-- Determinant of the Doolittle upper factor equals the product of pivots. -/
theorem det_tridiagonalDoolittleU (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalDoolittleU a b c n).det = ∏ i : Fin n, tridiagonalPivot a b c i := by
  rw [det_of_isUpperTriangular (isUpperTriangular_tridiagonalDoolittleU a b c n)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Determinant of the Crout lower factor equals the product of pivots. -/
theorem det_tridiagonalCroutL (a b c : ℕ → K) (n : ℕ) :
    (tridiagonalCroutL a b c n).det = ∏ i : Fin n, tridiagonalPivot a b c i := by
  rw [det_of_isLowerTriangular _ (isLowerTriangular_tridiagonalCroutL a b c n)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Doolittle upper factor `U_D` equals `diagonal p * U_C` whenever all leading pivots
`tridiagonalPivot a b c i` (`i + 1 < n`) are nonzero. -/
theorem tridiagonalDoolittleU_eq_diagonal_mul_tridiagonalCroutU {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalDoolittleU a b c n =
      diagonal (fun i : Fin n ↦ tridiagonalPivot a b c i) * tridiagonalCroutU a b c n := by
  ext i j
  rw [diagonal_mul, tridiagonalDoolittleU_apply, tridiagonalCroutU_apply]
  split_ifs with h1 h2
  · have hij : i = j := Fin.ext h1; subst hij; simp
  · rw [mul_div_cancel₀ _ (hp i (by omega))]
  · simp

/-- Crout lower factor `L_C` equals `L_D * diagonal p` whenever all leading pivots
`tridiagonalPivot a b c j` (`j + 1 < n`) are nonzero. -/
theorem tridiagonalCroutL_eq_tridiagonalDoolittleL_mul_diagonal {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalCroutL a b c n =
      tridiagonalDoolittleL a b c n * diagonal (fun i : Fin n ↦ tridiagonalPivot a b c i) := by
  ext i j
  rw [mul_diagonal, tridiagonalCroutL_apply, tridiagonalDoolittleL_apply]
  split_ifs with h1 h2
  · have hij : i = j := Fin.ext h1; subst hij; simp
  · rw [div_mul_cancel₀ _ (hp j (by omega))]
  · simp

/-- When `tridiagonalMatrix a b c n` is symmetric (`a i = c i` for `i + 1 < n`), the transpose of
the Doolittle unit lower factor equals the Crout upper unitriangular factor. -/
theorem tridiagonalDoolittleL_transpose_eq_tridiagonalCroutU {a b c : ℕ → K} {n : ℕ}
    (hsym : ∀ i, i + 1 < n → a i = c i) :
    (tridiagonalDoolittleL a b c n)ᵀ = tridiagonalCroutU a b c n := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [transpose_apply, tridiagonalDoolittleL_apply, tridiagonalCroutU_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | rw [hsym _ (by omega)]

/-- **Doolittle LU factorization of a tridiagonal matrix**: whenever all leading pivots
`tridiagonalPivot a b c i` (`i + 1 < n`) are nonzero,
`tridiagonalDoolittleL a b c n * tridiagonalDoolittleU a b c n = tridiagonalMatrix a b c n`. -/
theorem tridiagonalDoolittleL_mul_tridiagonalDoolittleU {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalDoolittleL a b c n * tridiagonalDoolittleU a b c n = tridiagonalMatrix a b c n := by
  ext i j
  rw [Matrix.mul_apply, tridiagonalMatrix_apply]
  split_ifs with h1 h2 h3
  · have hij : i = j := Fin.ext h1
    subst hij
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [Finset.sum_eq_single i]
      · simp [hi0, tridiagonalPivot_zero]
      · intro k _ hki
        have hkne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
        have hksucc : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [tridiagonalDoolittleL_apply, hkne, hksucc]
      · exact fun hm ↦ absurd (Finset.mem_univ i) hm
    · let prev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hne : prev ≠ i := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [prev]; omega))
      have hsplit :
          (∑ k : Fin n, tridiagonalDoolittleL a b c n i k * tridiagonalDoolittleU a b c n k i) =
          tridiagonalDoolittleL a b c n i prev * tridiagonalDoolittleU a b c n prev i +
            tridiagonalDoolittleL a b c n i i * tridiagonalDoolittleU a b c n i i := by
        rw [← Finset.sum_subset (s₁ := {prev, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hki : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk.2 (Fin.ext h.symm)
          have hkp : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk.1 (Fin.ext (by dsimp [prev]; omega))
          simp [tridiagonalDoolittleL_apply, hki, hkp]
      have hprev_succ : (prev : ℕ) + 1 = (i : ℕ) := by dsimp [prev]; omega
      have hine_prev : (i : ℕ) ≠ (prev : ℕ) := by dsimp [prev]; omega
      have hprev_ne : (prev : ℕ) ≠ (i : ℕ) := by dsimp [prev]; omega
      have hpprev : tridiagonalPivot a b c prev ≠ 0 :=
        hp prev (by rw [hprev_succ]; exact i.isLt)
      rw [hsplit]
      simp only [tridiagonalDoolittleL_apply, tridiagonalDoolittleU_apply, hine_prev, hprev_ne,
        ↓reduceIte, hprev_succ]
      rw [show tridiagonalPivot a b c i = tridiagonalPivot a b c (prev + 1) from
        congrArg _ hprev_succ.symm, tridiagonalPivot_succ]
      field_simp [hpprev]
      rw [show b (prev + 1) = b i from congrArg _ hprev_succ]
      ring
  · rw [Finset.sum_eq_single i]
    · simp [h2, (by omega : (i : ℕ) ≠ j)]
    · intro k _ hki
      have hkne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
      by_cases hks : (i : ℕ) = (k : ℕ) + 1
      · have hkj1 : (k : ℕ) ≠ j := by omega
        have hkj2 : (k : ℕ) + 1 ≠ j := by omega
        simp [tridiagonalDoolittleU_apply, hkj1, hkj2]
      · simp [tridiagonalDoolittleL_apply, hkne, hks]
    · exact fun hm ↦ absurd (Finset.mem_univ i) hm
  · rw [Finset.sum_eq_single j]
    · simp [h3, div_mul_cancel₀ _ (hp j (by omega))]
    · intro k _ hkj
      have hkne : (k : ℕ) ≠ j := fun h ↦ hkj (Fin.ext h)
      by_cases hik : (i : ℕ) = (k : ℕ)
      · have hkj2 : (k : ℕ) + 1 ≠ j := by omega
        simp [tridiagonalDoolittleU_apply, hkne, hkj2]
      · by_cases hik1 : (i : ℕ) = (k : ℕ) + 1
        · exact absurd (Fin.ext (by omega : (k : ℕ) = j)) hkj
        · simp [tridiagonalDoolittleL_apply, hik, hik1]
    · exact fun hm ↦ absurd (Finset.mem_univ j) hm
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [tridiagonalDoolittleL_apply, tridiagonalDoolittleU_apply]
    split_ifs <;> first | (exfalso; omega) | simp

/-- **LDU factorization of a tridiagonal matrix**: whenever all leading pivots
`tridiagonalPivot a b c i` (`i + 1 < n`) are nonzero,
`L_D * diagonal p * U_C = tridiagonalMatrix a b c n`. -/
theorem tridiagonalDoolittleL_mul_diagonal_mul_tridiagonalCroutU {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalDoolittleL a b c n * diagonal (fun i : Fin n ↦ tridiagonalPivot a b c i) *
        tridiagonalCroutU a b c n = tridiagonalMatrix a b c n := by
  rw [Matrix.mul_assoc, ← tridiagonalDoolittleU_eq_diagonal_mul_tridiagonalCroutU hp,
    tridiagonalDoolittleL_mul_tridiagonalDoolittleU hp]

/-- **Crout LU factorization of a tridiagonal matrix**: whenever all leading pivots
`tridiagonalPivot a b c i` (`i + 1 < n`) are nonzero,
`tridiagonalCroutL a b c n * tridiagonalCroutU a b c n = tridiagonalMatrix a b c n`. -/
theorem tridiagonalCroutL_mul_tridiagonalCroutU {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalCroutL a b c n * tridiagonalCroutU a b c n = tridiagonalMatrix a b c n := by
  rw [tridiagonalCroutL_eq_tridiagonalDoolittleL_mul_diagonal hp,
    tridiagonalDoolittleL_mul_diagonal_mul_tridiagonalCroutU hp]

/-- Symmetric `L * D * Lᵀ` factorization of a symmetric tridiagonal matrix with nonzero leading
pivots. -/
theorem tridiagonalDoolittleL_mul_diagonal_mul_transpose {a b c : ℕ → K} {n : ℕ}
    (hsym : ∀ i, i + 1 < n → a i = c i) (hp : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0) :
    tridiagonalDoolittleL a b c n * diagonal (fun i : Fin n ↦ tridiagonalPivot a b c i) *
        (tridiagonalDoolittleL a b c n)ᵀ = tridiagonalMatrix a b c n := by
  rw [tridiagonalDoolittleL_transpose_eq_tridiagonalCroutU hsym,
    tridiagonalDoolittleL_mul_diagonal_mul_tridiagonalCroutU hp]

private lemma eq_one_of_isUnitLowerTriangular_of_isUpperTriangular {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hL : M.IsUnitLowerTriangular) (hU : M.IsUpperTriangular) :
    M = 1 := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hL.apply_of_lt hij, one_apply_ne hij.ne]
  · rw [hL.apply_diag i, one_apply_eq]
  · rw [hU hji, one_apply_ne hji.ne']

private lemma eq_one_of_isLowerTriangular_of_isUpperUnitriangular {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hL : M.IsLowerTriangular) (hU : M.IsUpperUnitriangular) :
    M = 1 := by
  rw [← transpose_inj, transpose_one]
  exact eq_one_of_isUnitLowerTriangular_of_isUpperTriangular hU.transpose hL.transpose

/-- Uniqueness of Doolittle LU factorization when all pivots `tridiagonalPivot a b c i`
(`i : Fin n`) are nonzero. -/
theorem eq_tridiagonalDoolittle_of_mul_eq {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i : Fin n, tridiagonalPivot a b c i ≠ 0) {L U : Matrix (Fin n) (Fin n) K}
    (hL : L.IsUnitLowerTriangular) (hU : U.IsUpperTriangular)
    (hLU : L * U = tridiagonalMatrix a b c n) :
    L = tridiagonalDoolittleL a b c n ∧ U = tridiagonalDoolittleU a b c n := by
  have hp' : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0 :=
    fun i hi ↦ hp ⟨i, Nat.lt_of_succ_lt hi⟩
  have hLD := isUnitLowerTriangular_tridiagonalDoolittleL a b c n
  have hUD := isUpperTriangular_tridiagonalDoolittleU a b c n
  have hUDet : IsUnit (tridiagonalDoolittleU a b c n).det := by
    rw [det_tridiagonalDoolittleU]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i)
  have hDetEq : L.det * U.det =
      (tridiagonalDoolittleL a b c n).det * (tridiagonalDoolittleU a b c n).det := by
    rw [← det_mul, ← det_mul, hLU, tridiagonalDoolittleL_mul_tridiagonalDoolittleU hp']
  rw [hL.det_eq_one, hLD.det_eq_one, one_mul, one_mul] at hDetEq
  have hUUnit : IsUnit U.det := hDetEq ▸ hUDet
  have hUInv : (U⁻¹).IsUpperTriangular := by
    let _ : Invertible U := U.invertibleOfIsUnitDet hUUnit
    exact blockTriangular_inv_of_blockTriangular hU
  have hEq : (tridiagonalDoolittleL a b c n)⁻¹ * L = tridiagonalDoolittleU a b c n * U⁻¹ := by
    calc (tridiagonalDoolittleL a b c n)⁻¹ * L
        = (tridiagonalDoolittleL a b c n)⁻¹ * (L * (U * U⁻¹)) := by
          rw [mul_nonsing_inv U hUUnit, Matrix.mul_one]
      _ = (tridiagonalDoolittleL a b c n)⁻¹ * (L * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (tridiagonalDoolittleL a b c n)⁻¹ *
          (tridiagonalDoolittleL a b c n * tridiagonalDoolittleU a b c n) * U⁻¹ := by
          rw [hLU, tridiagonalDoolittleL_mul_tridiagonalDoolittleU hp']
      _ = tridiagonalDoolittleU a b c n * U⁻¹ := by
          rw [← Matrix.mul_assoc _ _ (tridiagonalDoolittleU a b c n), hLD.inv_mul, Matrix.one_mul]
  have hOne := eq_one_of_isUnitLowerTriangular_of_isUpperTriangular
    (hLD.inv.mul hL) (hEq ▸ hUD.mul hUInv)
  refine ⟨?_, ?_⟩
  · calc L = tridiagonalDoolittleL a b c n * ((tridiagonalDoolittleL a b c n)⁻¹ * L) := by
          rw [← Matrix.mul_assoc, hLD.mul_inv, Matrix.one_mul]
      _ = tridiagonalDoolittleL a b c n := by rw [hOne, Matrix.mul_one]
  · calc U = (tridiagonalDoolittleU a b c n * U⁻¹) * U := by
          rw [hEq.symm.trans hOne, Matrix.one_mul]
      _ = tridiagonalDoolittleU a b c n := by
          rw [Matrix.mul_assoc, nonsing_inv_mul U hUUnit, Matrix.mul_one]

/-- Uniqueness of Crout LU factorization when all pivots `tridiagonalPivot a b c i` (`i : Fin n`)
are nonzero. -/
theorem eq_tridiagonalCrout_of_mul_eq {a b c : ℕ → K} {n : ℕ}
    (hp : ∀ i : Fin n, tridiagonalPivot a b c i ≠ 0) {L U : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperUnitriangular)
    (hLU : L * U = tridiagonalMatrix a b c n) :
    L = tridiagonalCroutL a b c n ∧ U = tridiagonalCroutU a b c n := by
  have hp' : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0 :=
    fun i hi ↦ hp ⟨i, Nat.lt_of_succ_lt hi⟩
  have hLC := isLowerTriangular_tridiagonalCroutL a b c n
  have hUC := isUpperUnitriangular_tridiagonalCroutU a b c n
  have hLCDet : IsUnit (tridiagonalCroutL a b c n).det := by
    rw [det_tridiagonalCroutL]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hp i)
  have hUUnit : IsUnit U.det := hU.det_eq_one ▸ isUnit_one
  have hLCInv : (tridiagonalCroutL a b c n)⁻¹.IsLowerTriangular := by
    let _ : Invertible (tridiagonalCroutL a b c n) :=
      (tridiagonalCroutL a b c n).invertibleOfIsUnitDet hLCDet
    exact blockTriangular_inv_of_blockTriangular hLC
  have hEq : (tridiagonalCroutL a b c n)⁻¹ * L = tridiagonalCroutU a b c n * U⁻¹ := by
    calc (tridiagonalCroutL a b c n)⁻¹ * L
        = (tridiagonalCroutL a b c n)⁻¹ * (L * (U * U⁻¹)) := by
          rw [mul_nonsing_inv U hUUnit, Matrix.mul_one]
      _ = (tridiagonalCroutL a b c n)⁻¹ * (L * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (tridiagonalCroutL a b c n)⁻¹ *
          (tridiagonalCroutL a b c n * tridiagonalCroutU a b c n) * U⁻¹ := by
          rw [hLU, tridiagonalCroutL_mul_tridiagonalCroutU hp']
      _ = tridiagonalCroutU a b c n * U⁻¹ := by
          rw [← Matrix.mul_assoc _ _ (tridiagonalCroutU a b c n),
            nonsing_inv_mul _ hLCDet, Matrix.one_mul]
  have hOne := eq_one_of_isLowerTriangular_of_isUpperUnitriangular
    (hLCInv.mul hL) (hEq ▸ hUC.mul hU.inv)
  refine ⟨?_, ?_⟩
  · calc L = tridiagonalCroutL a b c n * ((tridiagonalCroutL a b c n)⁻¹ * L) := by
          rw [← Matrix.mul_assoc, mul_nonsing_inv _ hLCDet, Matrix.one_mul]
      _ = tridiagonalCroutL a b c n := by rw [hOne, Matrix.mul_one]
  · calc U = (tridiagonalCroutU a b c n * U⁻¹) * U := by rw [hEq.symm.trans hOne, Matrix.one_mul]
      _ = tridiagonalCroutU a b c n := by
          rw [Matrix.mul_assoc, nonsing_inv_mul U hUUnit, Matrix.mul_one]

end DoolittleCrout

/-! ### 4. Real symmetric positive-definiteness criterion -/

section PosDefCriterion

/-- Forward direction of the symmetric tridiagonal positive-definiteness criterion: if
`tridiagonalMatrix a b c n` over `ℝ` is positive definite, then every pivot
`tridiagonalPivot a b c i` (`i : Fin n`) is strictly positive. -/
theorem tridiagonalPivot_pos_of_posDef {n : ℕ} {a b c : ℕ → ℝ}
    (hpd : (tridiagonalMatrix a b c n).PosDef) :
    ∀ i : Fin n, 0 < tridiagonalPivot a b c i := by
  have hminor : ∀ k ≤ n, 0 < (tridiagonalMatrix a b c k).det := fun k hk ↦ by
    rw [← det_submatrix_castLE_tridiagonalMatrix a b c hk]
    exact (hpd.submatrix (Fin.castLE_injective hk)).det_pos
  suffices hrec : ∀ k ≤ n, ∀ i < k, 0 < tridiagonalPivot a b c i from
    fun i ↦ hrec n le_rfl i i.isLt
  intro k hk
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hprev : ∀ i < k, 0 < tridiagonalPivot a b c i := ih (Nat.le_of_succ_le hk)
    have hdetk : 0 < (tridiagonalMatrix a b c k).det := hminor k (Nat.le_of_succ_le hk)
    have hdetk1 : 0 < (tridiagonalMatrix a b c (k + 1)).det := hminor (k + 1) hk
    rw [det_tridiagonalMatrix_succ_eq_tridiagonalPivot_mul a b c (fun r hr ↦ (hprev r hr).ne')]
      at hdetk1
    have hpk : 0 < tridiagonalPivot a b c k := pos_of_mul_pos_left hdetk1 hdetk.le
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact hprev i hi'
    · exact hpk

/-- Backward direction of the symmetric tridiagonal positive-definiteness criterion: if
`tridiagonalMatrix a b c n` over `ℝ` is symmetric and `0 < tridiagonalPivot a b c i` for all
`i : Fin n`, then `tridiagonalMatrix a b c n` is positive definite. -/
theorem posDef_tridiagonalMatrix_of_tridiagonalPivot_pos {n : ℕ} {a b c : ℕ → ℝ}
    (hsym : (tridiagonalMatrix a b c n).IsSymm)
    (hp : ∀ i : Fin n, 0 < tridiagonalPivot a b c i) :
    (tridiagonalMatrix a b c n).PosDef := by
  have hp' : ∀ i, i + 1 < n → tridiagonalPivot a b c i ≠ 0 :=
    fun i hi ↦ (hp ⟨i, Nat.lt_of_succ_lt hi⟩).ne'
  have hsym' : ∀ i, i + 1 < n → a i = c i := (tridiagonalMatrix_isSymm_iff a b c n).mp hsym
  have hfact := tridiagonalDoolittleL_mul_diagonal_mul_transpose hsym' hp'
  have hD : (diagonal (fun i : Fin n ↦ tridiagonalPivot a b c i)).PosDef := PosDef.diagonal hp
  have hLUnit : IsUnit (tridiagonalDoolittleL a b c n) :=
    (isUnitLowerTriangular_tridiagonalDoolittleL a b c n).isUnit
  have hLinj : Function.Injective (tridiagonalDoolittleL a b c n).vecMul :=
    vecMul_injective_iff_isUnit.mpr hLUnit
  rw [← hfact, ← conjTranspose_eq_transpose_of_trivial]
  exact hD.mul_mul_conjTranspose_same hLinj

/-- **Symmetric tridiagonal positive-definiteness criterion**: a real symmetric tridiagonal matrix
`tridiagonalMatrix a b c n` is positive definite if and only if all pivots
`tridiagonalPivot a b c i` (`i : Fin n`) are strictly positive. -/
theorem posDef_tridiagonalMatrix_iff_forall_tridiagonalPivot_pos {n : ℕ} {a b c : ℕ → ℝ}
    (hsym : (tridiagonalMatrix a b c n).IsSymm) :
    (tridiagonalMatrix a b c n).PosDef ↔ ∀ i : Fin n, 0 < tridiagonalPivot a b c i :=
  ⟨tridiagonalPivot_pos_of_posDef, posDef_tridiagonalMatrix_of_tridiagonalPivot_pos hsym⟩

/-- Explicit symmetric-parameter form `tridiagonalMatrix a b a n` of the positive-definiteness
criterion. -/
theorem posDef_symm_tridiagonalMatrix_iff (a b : ℕ → ℝ) (n : ℕ) :
    (tridiagonalMatrix a b a n).PosDef ↔ ∀ i : Fin n, 0 < tridiagonalPivot a b a i :=
  posDef_tridiagonalMatrix_iff_forall_tridiagonalPivot_pos
    ((tridiagonalMatrix_isSymm_iff a b a n).mpr fun _ _ ↦ rfl)

end PosDefCriterion

end Matrix
