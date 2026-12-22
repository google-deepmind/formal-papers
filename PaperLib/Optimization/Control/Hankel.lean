module

public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Signal Shifts, Trajectory Stacking, Block Hankel Matrices, and Persistency of Excitation

This module develops finite-horizon signal shifting, trajectory stacking and concatenation, block
Hankel matrices with past/future row partitioning, and persistency of excitation over arbitrary
commutative rings and fields:

1. **Signal shift, stacking, and trajectory concatenation**: `PaperLib.Matrix.signalShift`,
   `PaperLib.Matrix.iterate_signalShift_const`, `PaperLib.Matrix.stackTraj`,
   `PaperLib.Matrix.stackTrajLinearEquiv`, and `PaperLib.Matrix.appendTraj` with block evaluation
   identities.
2. **Block Hankel matrices, block rows, range subspaces, and past/future partitioning**:
   `PaperLib.Matrix.blockHankel`, `PaperLib.Matrix.hankelMatrix`,
   `PaperLib.Matrix.hankelMatrixFlat`, `PaperLib.Matrix.hankelRow`, `PaperLib.Matrix.hankelPast`,
   `PaperLib.Matrix.hankelFuture`, `PaperLib.Matrix.hankelRange`,
   `PaperLib.Matrix.vecMul_hankelMatrix_apply`, and the partitioned matrix–vector product
   equivalence `PaperLib.Matrix.hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff`.
3. **Persistency of excitation**: `PaperLib.Matrix.IsPersistentlyExciting` with rank, range,
   surjectivity, and left-nullspace characterizations
   (`PaperLib.Matrix.isPersistentlyExciting_iff_rank_eq`,
   `PaperLib.Matrix.isPersistentlyExciting_iff_hankelRange_eq_top`,
   `PaperLib.Matrix.isPersistentlyExciting_iff_surjective_mulVecLin`,
   `PaperLib.Matrix.isPersistentlyExciting_iff_injective_vecMul`,
   `PaperLib.Matrix.isPersistentlyExciting_iff_forall_vecMul_eq_zero`), downward order monotonicity
   (`PaperLib.Matrix.IsPersistentlyExciting.mono`), necessary sample-length bounds
   (`PaperLib.Matrix.IsPersistentlyExciting.length_bound`,
   `PaperLib.Matrix.IsPersistentlyExciting.sub_one_le_length`), and non-persistency of constant
   and `T`-shifted signals (`PaperLib.Matrix.not_isPersistentlyExciting_const`,
   `PaperLib.Matrix.not_isPersistentlyExciting_iterate_signalShift_const`).

## Main declarations

- `PaperLib.Matrix.signalShift`, `PaperLib.Matrix.iterate_signalShift_const`,
  `PaperLib.Matrix.stackTraj`, `PaperLib.Matrix.stackTrajLinearEquiv`,
  `PaperLib.Matrix.appendTraj`.
- `PaperLib.Matrix.blockHankel`, `PaperLib.Matrix.hankelMatrix`,
  `PaperLib.Matrix.hankelMatrixFlat`, `PaperLib.Matrix.rank_hankelMatrixFlat`,
  `PaperLib.Matrix.hankelRow`, `PaperLib.Matrix.hankelPast`, `PaperLib.Matrix.hankelFuture`,
  `PaperLib.Matrix.hankelRange`, `PaperLib.Matrix.mem_hankelRange_iff`,
  `PaperLib.Matrix.finrank_hankelRange`, `PaperLib.Matrix.vecMul_hankelMatrix_apply`,
  `PaperLib.Matrix.hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff`.
- `PaperLib.Matrix.surjective_mulVec_iff_injective_vecMul`,
  `PaperLib.Matrix.surjective_mulVec_iff_forall_vecMul_eq_zero`,
  `PaperLib.Matrix.IsPersistentlyExciting`,
  `PaperLib.Matrix.isPersistentlyExciting_iff_rank_eq`,
  `PaperLib.Matrix.isPersistentlyExciting_iff_hankelRange_eq_top`,
  `PaperLib.Matrix.isPersistentlyExciting_iff_surjective_mulVecLin`,
  `PaperLib.Matrix.isPersistentlyExciting_iff_injective_vecMul`,
  `PaperLib.Matrix.isPersistentlyExciting_iff_forall_vecMul_eq_zero`,
  `PaperLib.Matrix.IsPersistentlyExciting.mono`,
  `PaperLib.Matrix.IsPersistentlyExciting.length_bound`,
  `PaperLib.Matrix.IsPersistentlyExciting.sub_one_le_length`,
  `PaperLib.Matrix.not_isPersistentlyExciting_const`,
  `PaperLib.Matrix.not_isPersistentlyExciting_iterate_signalShift_const`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Signal shift, stacking, and trajectory concatenation -/

section SignalOperations

/-- One-step forward shift of a signal `x : Fin T → α`, dropping `x 0` and appending `u`. -/
def signalShift {α : Type*} {T : ℕ} (x : Fin T → α) (u : α) : Fin T → α :=
  fun k ↦ if h : (k : ℕ) + 1 < T then x ⟨(k : ℕ) + 1, h⟩ else u

/-- Definitional unfolding of `PaperLib.Matrix.signalShift`. -/
theorem signalShift_def {α : Type*} {T : ℕ} (x : Fin T → α) (u : α) :
    signalShift x u =
      fun k : Fin T ↦ if h : (k : ℕ) + 1 < T then x ⟨(k : ℕ) + 1, h⟩ else u := by
  rfl

/-- Evaluation of `PaperLib.Matrix.signalShift` at any index strictly before the final position. -/
@[simp, grind =]
theorem signalShift_apply_lt {α : Type*} {T : ℕ} (x : Fin T → α) (u : α)
    {k : Fin T} (hk : (k : ℕ) + 1 < T) :
    signalShift x u k = x ⟨(k : ℕ) + 1, hk⟩ := by
  simp [signalShift, hk]

/-- Evaluation of `PaperLib.Matrix.signalShift` at the final index `Fin.last T`. -/
@[simp, grind =]
theorem signalShift_apply_last {α : Type*} {T : ℕ} (x : Fin (T + 1) → α) (u : α) :
    signalShift x u (Fin.last T) = u := by
  simp [signalShift]

/-- Evaluation of `PaperLib.Matrix.signalShift` at `Fin.castSucc i` for `Fin (T + 1)`. -/
@[grind =]
theorem signalShift_apply_castSucc {α : Type*} {T : ℕ} (x : Fin (T + 1) → α) (u : α)
    (i : Fin T) : signalShift x u i.castSucc = x i.succ := by
  simp only [signalShift, Fin.val_castSucc, Nat.add_lt_add_iff_right, i.isLt, ↓reduceDIte]
  rfl

private lemma iterate_signalShift_const_apply {α : Type*} {T : ℕ} (x : Fin T → α) (c : α)
    (k : ℕ) (i : Fin T) :
    (fun s ↦ signalShift s c)^[k] x i =
      if h : (i : ℕ) + k < T then x ⟨(i : ℕ) + k, h⟩ else c := by
  induction k generalizing i with
  | zero => simp [i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h1 : (i : ℕ) + 1 < T
    · rw [signalShift_apply_lt _ _ h1, ih]
      by_cases h2 : (i : ℕ) + 1 + k < T
      · have h3 : (i : ℕ) + (k + 1) < T := by omega
        simp only [h2, ↓reduceDIte, h3]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · simp [h2, show ¬ (i : ℕ) + (k + 1) < T by omega]
    · simp [signalShift, h1, show ¬ (i : ℕ) + (k + 1) < T by omega]

/-- Shifting a length-`T` signal `T` times by a constant `c` yields the constant signal `c`. -/
theorem iterate_signalShift_const {α : Type*} {T : ℕ} (x : Fin T → α) (c : α) :
    (fun s ↦ signalShift s c)^[T] x = fun _ ↦ c := by
  ext i; rw [iterate_signalShift_const_apply]; simp [show ¬ (i : ℕ) + T < T by omega]

/-- Stack a sequence of vector-valued samples `x : Fin T → α → R` into
`(Fin T × α) → R`. -/
def stackTraj {T : ℕ} {α R : Type*} (x : Fin T → α → R) : (Fin T × α) → R :=
  fun p ↦ x p.1 p.2

/-- Definitional unfolding of `PaperLib.Matrix.stackTraj`. -/
theorem stackTraj_def {T : ℕ} {α R : Type*} (x : Fin T → α → R) :
    stackTraj x = fun p ↦ x p.1 p.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.stackTraj`. -/
@[simp, grind =]
theorem stackTraj_apply {T : ℕ} {α R : Type*} (x : Fin T → α → R) (p : Fin T × α) :
    stackTraj x p = x p.1 p.2 := by rfl

/-- `PaperLib.Matrix.stackTraj` is injective on trajectory sequences. -/
theorem stackTraj_injective {T : ℕ} {α R : Type*} :
    Function.Injective (stackTraj (T := T) (α := α) (R := R)) :=
  fun _ _ h ↦ funext fun k ↦ funext fun a ↦ congrFun h (k, a)

/-- Two trajectory sequences have equal `PaperLib.Matrix.stackTraj` iff they agree pointwise. -/
theorem stackTraj_eq_iff {T : ℕ} {α R : Type*} {x y : Fin T → α → R} :
    stackTraj x = stackTraj y ↔ x = y := stackTraj_injective.eq_iff

/-- `R`-linear equivalence identifying `Fin T → α → R` with stacked vectors
`(Fin T × α) → R`. -/
def stackTrajLinearEquiv (R : Type*) [Semiring R] (T : ℕ) (α : Type*) :
    (Fin T → α → R) ≃ₗ[R] ((Fin T × α) → R) where
  toFun := stackTraj
  invFun y k a := y (k, a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `PaperLib.Matrix.stackTrajLinearEquiv`. -/
@[simp]
theorem stackTrajLinearEquiv_apply (R : Type*) [Semiring R] (T : ℕ) (α : Type*)
    (x : Fin T → α → R) : stackTrajLinearEquiv R T α x = stackTraj x := by rfl

/-- Inverse evaluation of `PaperLib.Matrix.stackTrajLinearEquiv`. -/
@[simp]
theorem stackTrajLinearEquiv_symm_apply (R : Type*) [Semiring R] (T : ℕ) (α : Type*)
    (y : (Fin T × α) → R) (k : Fin T) (a : α) :
    (stackTrajLinearEquiv R T α).symm y k a = y (k, a) := by rfl

/-- Concatenate a length-`T₁` signal `x₁` and a length-`T₂` signal `x₂` via `Fin.append`. -/
def appendTraj {T₁ T₂ : ℕ} {α : Type*} (x₁ : Fin T₁ → α) (x₂ : Fin T₂ → α) :
    Fin (T₁ + T₂) → α := Fin.append x₁ x₂

/-- Definitional unfolding of `PaperLib.Matrix.appendTraj`. -/
theorem appendTraj_def {T₁ T₂ : ℕ} {α : Type*} (x₁ : Fin T₁ → α)
    (x₂ : Fin T₂ → α) :
    appendTraj x₁ x₂ = Fin.append x₁ x₂ := by rfl

/-- Evaluation of `PaperLib.Matrix.appendTraj` on the initial prefix `Fin.castAdd T₂ i`. -/
@[simp, grind =]
theorem appendTraj_castAdd {T₁ T₂ : ℕ} {α : Type*} (x₁ : Fin T₁ → α)
    (x₂ : Fin T₂ → α) (i : Fin T₁) :
    appendTraj x₁ x₂ (Fin.castAdd T₂ i) = x₁ i := Fin.append_left x₁ x₂ i

/-- Evaluation of `PaperLib.Matrix.appendTraj` on the suffix `Fin.natAdd T₁ j`. -/
@[simp, grind =]
theorem appendTraj_natAdd {T₁ T₂ : ℕ} {α : Type*} (x₁ : Fin T₁ → α)
    (x₂ : Fin T₂ → α) (j : Fin T₂) :
    appendTraj x₁ x₂ (Fin.natAdd T₁ j) = x₂ j := Fin.append_right x₁ x₂ j

/-- Stacked evaluation of `PaperLib.Matrix.appendTraj` on the prefix block `Fin.castAdd T₂ i`. -/
theorem stackTraj_appendTraj_castAdd {T₁ T₂ : ℕ} {α R : Type*}
    (x₁ : Fin T₁ → α → R) (x₂ : Fin T₂ → α → R) (i : Fin T₁) (a : α) :
    stackTraj (appendTraj x₁ x₂) (Fin.castAdd T₂ i, a) = x₁ i a := by simp

/-- Stacked evaluation of `PaperLib.Matrix.appendTraj` on the suffix block `Fin.natAdd T₁ j`. -/
theorem stackTraj_appendTraj_natAdd {T₁ T₂ : ℕ} {α R : Type*}
    (x₁ : Fin T₁ → α → R) (x₂ : Fin T₂ → α → R) (j : Fin T₂) (a : α) :
    stackTraj (appendTraj x₁ x₂) (Fin.natAdd T₁ j, a) = x₂ j a := by simp

end SignalOperations

/-! ### Block Hankel matrices and persistency of excitation -/

section BlockHankel

/-- Block Hankel matrix of order `L` associated with `x : Fin T → Matrix n m R`. -/
def blockHankel (L : ℕ) {T : ℕ} {n m R : Type*} (hL : L ≤ T)
    (x : Fin T → _root_.Matrix n m R) :
    _root_.Matrix (Fin L × n) (Fin (T - L + 1) × m) R :=
  _root_.Matrix.of fun (p : Fin L × n) (q : Fin (T - L + 1) × m) ↦
    x ⟨(p.1 : ℕ) + (q.1 : ℕ), by omega⟩ p.2 q.2

/-- Definitional unfolding of `PaperLib.Matrix.blockHankel`. -/
theorem blockHankel_def (L : ℕ) {T : ℕ} {n m R : Type*} (hL : L ≤ T)
    (x : Fin T → _root_.Matrix n m R) :
    blockHankel L hL x = _root_.Matrix.of fun (p : Fin L × n) (q : Fin (T - L + 1) × m) ↦
      x ⟨(p.1 : ℕ) + (q.1 : ℕ), by omega⟩ p.2 q.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockHankel`. -/
@[simp, grind =]
theorem blockHankel_apply (L : ℕ) {T : ℕ} {n m R : Type*} (hL : L ≤ T)
    (x : Fin T → _root_.Matrix n m R) (p : Fin L × n) (q : Fin (T - L + 1) × m) :
    blockHankel L hL x p q = x ⟨(p.1 : ℕ) + (q.1 : ℕ), by omega⟩ p.2 q.2 := by rfl

/-- Block Hankel matrix of order `L` associated with a vector-valued signal
`u : Fin T → m → R`. -/
@[expose] def hankelMatrix (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) :
    _root_.Matrix (Fin L × m) (Fin (T - L + 1)) R :=
  _root_.Matrix.of fun (p : Fin L × m) (j : Fin (T - L + 1)) ↦
    u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2

/-- Definitional unfolding of `PaperLib.Matrix.hankelMatrix`. -/
theorem hankelMatrix_def (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R) :
    hankelMatrix L hL u = _root_.Matrix.of fun (p : Fin L × m) (j : Fin (T - L + 1)) ↦
      u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R)
    (p : Fin L × m) (j : Fin (T - L + 1)) :
    hankelMatrix L hL u p j = u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Column `j` of `PaperLib.Matrix.hankelMatrix L hL u` is the stacked length-`L` window starting
at `j`. -/
theorem hankelMatrix_col (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R)
    (j : Fin (T - L + 1)) :
    (hankelMatrix L hL u).col j =
      stackTraj fun i : Fin L ↦ u ⟨(i : ℕ) + (j : ℕ), by omega⟩ := by
  rfl

/-- Entrywise bridge identifying `PaperLib.Matrix.blockHankel` of replicated columns with
`PaperLib.Matrix.hankelMatrix`. -/
theorem blockHankel_replicateCol_apply (L : ℕ) {T : ℕ} {m k R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) (p : Fin L × m) (q : Fin (T - L + 1) × k) :
    blockHankel L hL (fun t ↦ replicateCol k (u t)) p q = hankelMatrix L hL u p q.1 := by rfl

/-- Submatrix bridge identifying `PaperLib.Matrix.hankelMatrix` with a single-column-replicated
`PaperLib.Matrix.blockHankel`. -/
theorem hankelMatrix_eq_submatrix_blockHankel (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T)
    (u : Fin T → m → R) :
    hankelMatrix L hL u =
      (blockHankel L hL (fun t ↦ replicateCol (Fin 1) (u t))).submatrix id
        (fun j ↦ (j, 0)) := by
  rfl

/-- Flattened order-`L` block Hankel matrix indexed by `Fin (L * q)` rows in stacked time-block
order via `finProdFinEquiv`. -/
def hankelMatrixFlat (L : ℕ) {T q : ℕ} {R : Type*} (hL : L ≤ T)
    (u : Fin T → Fin q → R) : _root_.Matrix (Fin (L * q)) (Fin (T - L + 1)) R :=
  (hankelMatrix L hL u).submatrix finProdFinEquiv.symm id

/-- Definitional unfolding of `PaperLib.Matrix.hankelMatrixFlat`. -/
theorem hankelMatrixFlat_def (L : ℕ) {T q : ℕ} {R : Type*} (hL : L ≤ T)
    (u : Fin T → Fin q → R) :
    hankelMatrixFlat L hL u = (hankelMatrix L hL u).submatrix finProdFinEquiv.symm id := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankelMatrixFlat`. -/
@[simp, grind =]
theorem hankelMatrixFlat_apply (L : ℕ) {T q : ℕ} {R : Type*} (hL : L ≤ T)
    (u : Fin T → Fin q → R) (p : Fin (L * q)) (j : Fin (T - L + 1)) :
    hankelMatrixFlat L hL u p j =
      u ⟨(finProdFinEquiv.symm p).1.val + j.val, by omega⟩ (finProdFinEquiv.symm p).2 := by rfl

/-- Over a field, `PaperLib.Matrix.hankelMatrixFlat` has the same rank as
`PaperLib.Matrix.hankelMatrix`. -/
@[simp]
theorem rank_hankelMatrixFlat {K : Type*} [Field K] (L : ℕ) {T q : ℕ} (hL : L ≤ T)
    (u : Fin T → Fin q → K) :
    (hankelMatrixFlat L hL u).rank = (hankelMatrix L hL u).rank :=
  _root_.Matrix.rank_submatrix (hankelMatrix L hL u) finProdFinEquiv.symm (Equiv.refl _)

/-- The `k`-th block row of `PaperLib.Matrix.hankelMatrix L hL u`. -/
def hankelRow (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R) (k : Fin L) :
    _root_.Matrix m (Fin (T - L + 1)) R :=
  (hankelMatrix L hL u).submatrix (fun i ↦ (k, i)) id

/-- Definitional unfolding of `PaperLib.Matrix.hankelRow`. -/
theorem hankelRow_def (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R)
    (k : Fin L) :
    hankelRow L hL u k = (hankelMatrix L hL u).submatrix (fun i ↦ (k, i)) id := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankelRow`. -/
@[simp, grind =]
theorem hankelRow_apply (L : ℕ) {T : ℕ} {m R : Type*} (hL : L ≤ T) (u : Fin T → m → R)
    (k : Fin L) (i : m) (j : Fin (T - L + 1)) :
    hankelRow L hL u k i j = u ⟨(k : ℕ) + (j : ℕ), by omega⟩ i := by rfl

/-- Left multiplication of `PaperLib.Matrix.hankelMatrix` by a block-indexed row vector
decomposes into block-wise dot products with `u`. -/
theorem vecMul_hankelMatrix_apply {R m : Type*} [CommSemiring R] [Fintype m] (L : ℕ) {T : ℕ}
    (hL : L ≤ T) (u : Fin T → m → R) (η : Fin L × m → R) (j : Fin (T - L + 1)) :
    (η ᵥ* hankelMatrix L hL u) j =
      ∑ k : Fin L, Function.curry η k ⬝ᵥ u ⟨(k : ℕ) + (j : ℕ), by omega⟩ := by
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, hankelMatrix_apply,
    Function.curry_apply]

/-- The Hankel trajectory subspace of `Fin L → m → R` spanned by the `T - L + 1` length-`L`
windows of `u`. -/
def hankelRange {R m : Type*} [CommSemiring R] (L : ℕ) {T : ℕ} (hL : L ≤ T)
    (u : Fin T → m → R) : Submodule R (Fin L → m → R) :=
  (LinearMap.range (hankelMatrix L hL u).mulVecLin).map
    (stackTrajLinearEquiv R L m).symm.toLinearMap

/-- Definitional unfolding of `PaperLib.Matrix.hankelRange`. -/
theorem hankelRange_def {R m : Type*} [CommSemiring R] (L : ℕ) {T : ℕ} (hL : L ≤ T)
    (u : Fin T → m → R) :
    hankelRange L hL u =
      (LinearMap.range (hankelMatrix L hL u).mulVecLin).map
        (stackTrajLinearEquiv R L m).symm.toLinearMap := by rfl

/-- Characterization of `PaperLib.Matrix.hankelRange` as column-weight linear combinations of
length-`L` windows of `u`. -/
theorem mem_hankelRange_iff {R m : Type*} [CommSemiring R] {L T : ℕ} {hL : L ≤ T}
    {u : Fin T → m → R} {w : Fin L → m → R} :
    w ∈ hankelRange L hL u ↔
      ∃ g : Fin (T - L + 1) → R,
        ∑ j : Fin (T - L + 1),
          g j • (fun i : Fin L ↦ u ⟨(i : ℕ) + (j : ℕ), by omega⟩) = w := by
  rw [hankelRange_def, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by ext i a; simp [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(hankelMatrix L hL u).mulVecLin g, ⟨g, rfl⟩, by
      ext i a; simp [_root_.Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩

/-- Over a field, the dimension of `PaperLib.Matrix.hankelRange L hL u` equals
`(hankelMatrix L hL u).rank`. -/
@[simp]
theorem finrank_hankelRange {K m : Type*} [Field K] (L : ℕ) {T : ℕ}
    (hL : L ≤ T) (u : Fin T → m → K) :
    Module.finrank K (hankelRange L hL u) = (hankelMatrix L hL u).rank :=
  (LinearEquiv.finrank_map_eq (stackTrajLinearEquiv K L m).symm _).trans
    (_root_.Matrix.finrank_range_mulVecLin (hankelMatrix L hL u))

/-- Past block rows (first `T_ini` time blocks) of the order-`(T_ini + N)` Hankel matrix. -/
def hankelPast (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) : _root_.Matrix (Fin T_ini × m) (Fin (T - (T_ini + N) + 1)) R :=
  _root_.Matrix.of fun (p : Fin T_ini × m) (j : Fin (T - (T_ini + N) + 1)) ↦
    u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2

/-- Definitional unfolding of `PaperLib.Matrix.hankelPast`. -/
theorem hankelPast_def (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) :
    hankelPast T_ini N h u =
      _root_.Matrix.of fun (p : Fin T_ini × m) (j : Fin (T - (T_ini + N) + 1)) ↦
        u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankelPast`. -/
@[simp, grind =]
theorem hankelPast_apply (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) (p : Fin T_ini × m) (j : Fin (T - (T_ini + N) + 1)) :
    hankelPast T_ini N h u p j = u ⟨(p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Future block rows (last `N` time blocks shifted by `T_ini`) of the order-`(T_ini + N)`
Hankel matrix. -/
def hankelFuture (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) : _root_.Matrix (Fin N × m) (Fin (T - (T_ini + N) + 1)) R :=
  _root_.Matrix.of fun (p : Fin N × m) (j : Fin (T - (T_ini + N) + 1)) ↦
    u ⟨T_ini + (p.1 : ℕ) + (j : ℕ), by omega⟩ p.2

/-- Definitional unfolding of `PaperLib.Matrix.hankelFuture`. -/
theorem hankelFuture_def (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) :
    hankelFuture T_ini N h u =
      _root_.Matrix.of fun (p : Fin N × m) (j : Fin (T - (T_ini + N) + 1)) ↦
        u ⟨T_ini + (p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.hankelFuture`. -/
@[simp, grind =]
theorem hankelFuture_apply (T_ini N : ℕ) {T : ℕ} {m R : Type*} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) (p : Fin N × m) (j : Fin (T - (T_ini + N) + 1)) :
    hankelFuture T_ini N h u p j = u ⟨T_ini + (p.1 : ℕ) + (j : ℕ), by omega⟩ p.2 := by rfl

/-- Past block evaluation of `(hankelMatrix (T_ini + N) h u) *ᵥ g`. -/
theorem hankelMatrix_add_mulVec_castAdd {R m : Type*} [CommSemiring R] {T_ini N T : ℕ}
    (h : T_ini + N ≤ T) (u : Fin T → m → R) (g : Fin (T - (T_ini + N) + 1) → R)
    (i : Fin T_ini) (a : m) :
    (hankelMatrix (T_ini + N) h u *ᵥ g) (Fin.castAdd N i, a) =
      (hankelPast T_ini N h u *ᵥ g) (i, a) := by
  simp [_root_.Matrix.mulVec, dotProduct]

/-- Future block evaluation of `(hankelMatrix (T_ini + N) h u) *ᵥ g`. -/
theorem hankelMatrix_add_mulVec_natAdd {R m : Type*} [CommSemiring R] {T_ini N T : ℕ}
    (h : T_ini + N ≤ T) (u : Fin T → m → R) (g : Fin (T - (T_ini + N) + 1) → R)
    (i : Fin N) (a : m) :
    (hankelMatrix (T_ini + N) h u *ᵥ g) (Fin.natAdd T_ini i, a) =
      (hankelFuture T_ini N h u *ᵥ g) (i, a) := by
  simp [_root_.Matrix.mulVec, dotProduct]

/-- Exact past/future row-partition characterization for multiplying `hankelMatrix (T_ini + N)` by
`g`. -/
theorem hankelMatrix_mulVec_eq_stackTraj_appendTraj_iff
    {R m : Type*} [CommSemiring R] {T_ini N T : ℕ} (h : T_ini + N ≤ T)
    (u : Fin T → m → R) (g : Fin (T - (T_ini + N) + 1) → R)
    (u_ini : Fin T_ini → m → R) (u_f : Fin N → m → R) :
    hankelMatrix (T_ini + N) h u *ᵥ g = stackTraj (appendTraj u_ini u_f) ↔
      hankelPast T_ini N h u *ᵥ g = stackTraj u_ini ∧
        hankelFuture T_ini N h u *ᵥ g = stackTraj u_f := by
  constructor
  · intro heq
    refine ⟨funext fun (i, a) ↦ ?_, funext fun (j, a) ↦ ?_⟩
    · simpa [hankelMatrix_add_mulVec_castAdd] using congrFun heq (Fin.castAdd N i, a)
    · simpa [hankelMatrix_add_mulVec_natAdd] using congrFun heq (Fin.natAdd T_ini j, a)
  · rintro ⟨hpast, hfut⟩
    ext ⟨k, a⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [hankelMatrix_add_mulVec_castAdd, hpast]; simp
    · rw [hankelMatrix_add_mulVec_natAdd, hfut]; simp

end BlockHankel

section PersistencyOfExcitation

/-- Over a field `K`, the column-space multiplication map `M.mulVec` is surjective if and only if
the row-space multiplication map `M.vecMul` is injective. -/
theorem surjective_mulVec_iff_injective_vecMul {K r c : Type*} [Field K] [Fintype r] [Fintype c]
    (M : _root_.Matrix r c K) :
    Function.Surjective M.mulVec ↔ Function.Injective M.vecMul := by
  change Function.Surjective M.mulVecLin ↔ Function.Injective M.vecMul
  rw [← M.rank_eq_card_iff_vecMul_injective, ← M.finrank_range_mulVecLin, ← LinearMap.range_eq_top]
  exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card],
    fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fintype_fun_eq_card])⟩

/-- Over a field `K`, `M.mulVec` is surjective if and only if `M` has trivial left nullspace. -/
theorem surjective_mulVec_iff_forall_vecMul_eq_zero {K r c : Type*} [Field K] [Fintype r]
    [Fintype c] (M : _root_.Matrix r c K) :
    Function.Surjective M.mulVec ↔ ∀ η : r → K, η ᵥ* M = 0 → η = 0 := by
  rw [surjective_mulVec_iff_injective_vecMul]
  exact injective_iff_map_eq_zero M.vecMulLinear

/-- A signal `u : Fin T → m → K` is persistently exciting of order `L` over a field `K` if
`L ≤ T` and its order-`L` Hankel matrix has full row rank `L * Fintype.card m`. -/
def IsPersistentlyExciting {K m : Type*} [Field K] [Fintype m] (L : ℕ) {T : ℕ}
    (u : Fin T → m → K) : Prop :=
  ∃ hL : L ≤ T, (hankelMatrix L hL u).rank = L * Fintype.card m

/-- Definitional proposition for `PaperLib.Matrix.IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {K m : Type*} [Field K] [Fintype m] (L : ℕ) {T : ℕ}
    (u : Fin T → m → K) :
    IsPersistentlyExciting L u =
      ∃ hL : L ≤ T, (hankelMatrix L hL u).rank = L * Fintype.card m := by rfl

/-- Rank characterization of `PaperLib.Matrix.IsPersistentlyExciting`. -/
@[grind =]
theorem isPersistentlyExciting_iff {K m : Type*} [Field K] [Fintype m] (L : ℕ) {T : ℕ}
    (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔
      ∃ hL : L ≤ T, (hankelMatrix L hL u).rank = L * Fintype.card m :=
  Iff.rfl

/-- When `hL : L ≤ T` is given, `PaperLib.Matrix.IsPersistentlyExciting L u` holds iff
`(hankelMatrix L hL u).rank = L * Fintype.card m`. -/
theorem isPersistentlyExciting_iff_rank_eq {K m : Type*} [Field K] [Fintype m] {L T : ℕ}
    (hL : L ≤ T) (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔ (hankelMatrix L hL u).rank = L * Fintype.card m :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hL, h⟩⟩

/-- Persistency of excitation of order `L` implies `L ≤ T`. -/
theorem IsPersistentlyExciting.le {K m : Type*} [Field K] [Fintype m] {L T : ℕ}
    {u : Fin T → m → K} (h : IsPersistentlyExciting L u) : L ≤ T := h.1

/-- Persistency of excitation of order `L` holds iff `L ≤ T` and `(hankelMatrix L hL u).mulVecLin`
is surjective. -/
theorem isPersistentlyExciting_iff_surjective_mulVecLin {K m : Type*} [Field K] [Fintype m]
    (L : ℕ) {T : ℕ} (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔
      ∃ hL : L ≤ T, Function.Surjective (hankelMatrix L hL u).mulVecLin := by
  refine exists_congr fun hL ↦ ?_
  rw [← (hankelMatrix L hL u).finrank_range_mulVecLin, ← LinearMap.range_eq_top]
  constructor
  · intro hrank
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  · intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

/-- Persistency of excitation of order `L` holds iff `L ≤ T` and `(hankelMatrix L hL u).vecMul` is
injective. -/
theorem isPersistentlyExciting_iff_injective_vecMul {K m : Type*} [Field K] [Fintype m]
    (L : ℕ) {T : ℕ} (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔
      ∃ hL : L ≤ T, Function.Injective (hankelMatrix L hL u).vecMul := by
  refine exists_congr fun hL ↦ ?_
  rw [show L * Fintype.card m = Fintype.card (Fin L × m) by simp,
    _root_.Matrix.rank_eq_card_iff_vecMul_injective]

/-- Persistency of excitation of order `L` holds iff `L ≤ T` and `hankelMatrix L hL u` has
trivial left nullspace. -/
theorem isPersistentlyExciting_iff_forall_vecMul_eq_zero {K m : Type*} [Field K] [Fintype m]
    (L : ℕ) {T : ℕ} (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔
      ∃ hL : L ≤ T, ∀ η : Fin L × m → K, η ᵥ* hankelMatrix L hL u = 0 → η = 0 := by
  rw [isPersistentlyExciting_iff_injective_vecMul]
  exact exists_congr fun hL ↦ injective_iff_map_eq_zero (hankelMatrix L hL u).vecMulLinear

/-- When `hL : L ≤ T` is given, `u` is persistently exciting of order `L` iff
`hankelRange L hL u = ⊤`. -/
theorem isPersistentlyExciting_iff_hankelRange_eq_top {K m : Type*} [Field K] [Fintype m]
    {L T : ℕ} (hL : L ≤ T) (u : Fin T → m → K) :
    IsPersistentlyExciting L u ↔ hankelRange L hL u = ⊤ := by
  have htop : Module.finrank K (Fin L → m → K) = L * Fintype.card m := by
    simp [Module.finrank_pi_fintype]
  rw [isPersistentlyExciting_iff_rank_eq hL, ← finrank_hankelRange]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans htop.symm),
    fun h ↦ by rw [h, finrank_top, htop]⟩

/-- Persistency of excitation is downward monotone in the excitation order `L`. -/
theorem IsPersistentlyExciting.mono {K m : Type*} [Field K] [Fintype m] {L₁ L₂ T : ℕ}
    {u : Fin T → m → K} (hle : L₁ ≤ L₂) (h : IsPersistentlyExciting L₂ u) :
    IsPersistentlyExciting L₁ u := by
  rw [isPersistentlyExciting_iff_surjective_mulVecLin] at h ⊢
  obtain ⟨hL₂, hsurj⟩ := h
  have hL₁ : L₁ ≤ T := hle.trans hL₂
  refine ⟨hL₁, fun y ↦ ?_⟩
  let y' : (Fin L₂ × m) → K :=
    fun p ↦ if hp : (p.1 : ℕ) < L₁ then y (⟨p.1, hp⟩, p.2) else 0
  obtain ⟨g', hg'⟩ := hsurj y'
  let g : Fin (T - L₁ + 1) → K :=
    fun j ↦ if hj : (j : ℕ) < T - L₂ + 1 then g' ⟨j, hj⟩ else 0
  refine ⟨g, ?_⟩
  ext ⟨i, a⟩
  let e : Fin (T - L₂ + 1) ↪ Fin (T - L₁ + 1) := Fin.castLEEmb (by omega)
  have hsum : (hankelMatrix L₁ hL₁ u *ᵥ g) (i, a) =
      ∑ j : Fin (T - L₂ + 1), hankelMatrix L₁ hL₁ u (i, a) (e j) * g (e j) := by
    rw [_root_.Matrix.mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
    · intro j _ hjmem
      have hjge : ¬ (j : ℕ) < T - L₂ + 1 := fun hjlt ↦
        hjmem (Finset.mem_map.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, rfl⟩)
      have hg0 : g j = 0 := by dsimp [g]; rw [dite_eq_right_of_eq_false (eq_false hjge)]
      rw [hg0, mul_zero]
  have heq : (hankelMatrix L₁ hL₁ u *ᵥ g) (i, a) =
      (hankelMatrix L₂ hL₂ u *ᵥ g') (Fin.castLE hle i, a) := by
    rw [hsum, _root_.Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : g (e j) = g' j := by dsimp [g, e]; simp [j.isLt]
    rw [hgj]
    simp [e, Fin.val_castLE]
  rw [mulVecLin_apply] at hg' ⊢
  rw [heq, hg']
  simp [y', i.isLt]

/-- Necessary sample-length bound: `(Fintype.card m + 1) * L ≤ T + 1`. -/
theorem IsPersistentlyExciting.length_bound {K m : Type*} [Field K] [Fintype m] {L T : ℕ}
    {u : Fin T → m → K} (h : IsPersistentlyExciting L u) :
    (Fintype.card m + 1) * L ≤ T + 1 := by
  obtain ⟨hL, hrank⟩ := h
  have hwidth := (hankelMatrix L hL u).rank_le_card_width
  rw [Fintype.card_fin, hrank] at hwidth
  have hmul : (Fintype.card m + 1) * L = L * Fintype.card m + L := by ring
  omega

/-- Subtracted sample-length bound for `1 ≤ L`: `(Fintype.card m + 1) * L - 1 ≤ T`. -/
theorem IsPersistentlyExciting.sub_one_le_length {K m : Type*} [Field K] [Fintype m] {L T : ℕ}
    {u : Fin T → m → K} (h : IsPersistentlyExciting L u) (hL1 : 1 ≤ L) :
    (Fintype.card m + 1) * L - 1 ≤ T := by
  have hb := h.length_bound
  have hpos : 1 ≤ (Fintype.card m + 1) * L := Nat.mul_pos (Nat.succ_pos _) hL1
  omega

/-- A constant signal fails persistency of excitation of any order `L` with
`2 ≤ L * Fintype.card m`. -/
theorem not_isPersistentlyExciting_const {K m : Type*} [Field K] [Fintype m] {L T : ℕ}
    (hL : 2 ≤ L * Fintype.card m) (c : m → K) :
    ¬ IsPersistentlyExciting L (fun _ : Fin T ↦ c) := by
  rintro ⟨hle, hrank⟩
  let v : (Fin L × m) → K := stackTraj fun _ : Fin L ↦ c
  have hrange : LinearMap.range (hankelMatrix L hle (fun _ : Fin T ↦ c)).mulVecLin ≤
      Submodule.span K ({v} : Set ((Fin L × m) → K)) := by
    rintro _ ⟨g, rfl⟩
    have hmul :
        (hankelMatrix L hle (fun _ : Fin T ↦ c)) *ᵥ g =
          (∑ j : Fin (T - L + 1), g j) • v := by
      ext ⟨i, a⟩
      simp [_root_.Matrix.mulVec, dotProduct, v, Finset.mul_sum, mul_comm]
    rw [mulVecLin_apply, hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hfin : (hankelMatrix L hle (fun _ : Fin T ↦ c)).rank ≤ 1 := by
    rw [← _root_.Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hrange).trans (by
      simpa using (finrank_span_le_card ({v} : Set ((Fin L × m) → K))).trans (by simp))
  omega

/-- After `T` shifts by a constant `c`, any signal fails persistency of excitation whenever
`2 ≤ L * Fintype.card m`. -/
theorem not_isPersistentlyExciting_iterate_signalShift_const {K m : Type*} [Field K] [Fintype m]
    {L T : ℕ} (hL : 2 ≤ L * Fintype.card m) (x : Fin T → m → K) (c : m → K) :
    ¬ IsPersistentlyExciting L ((fun s ↦ signalShift s c)^[T] x) := by
  rw [iterate_signalShift_const]; exact not_isPersistentlyExciting_const hL c

end PersistencyOfExcitation

/-! ### Concrete separation witness over `ℚ` -/

section Witnesses

/-- Concrete scalar `ℚ`-signal of length `3` that is persistently exciting of order `2` and
constant signal failing persistency of excitation of order `2`. -/
private theorem exists_persistentlyExciting_fin_three_rat_witness :
    ∃ (u : Fin 3 → Fin 1 → ℚ),
      IsPersistentlyExciting 2 u ∧
        ¬ IsPersistentlyExciting 2 (fun _ : Fin 3 ↦ (1 : Fin 1 → ℚ)) := by
  let u : Fin 3 → Fin 1 → ℚ := fun t _ ↦ if t = 1 then 1 else 0
  have hpe : IsPersistentlyExciting 2 u := by
    rw [isPersistentlyExciting_iff_surjective_mulVecLin]
    refine ⟨by omega, fun y ↦ ⟨fun j ↦ if j = 0 then y (1, 0) else y (0, 0), ?_⟩⟩
    ext ⟨i, a⟩; fin_cases a; fin_cases i <;> simp [u, _root_.Matrix.mulVec, dotProduct]
  exact ⟨u, hpe, not_isPersistentlyExciting_const (by decide) _⟩

end Witnesses

end PaperLib.Matrix
