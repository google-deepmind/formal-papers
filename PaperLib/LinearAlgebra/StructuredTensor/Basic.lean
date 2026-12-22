module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Cubic Tensors, Mode Products, Contractions, and Fréchet Calculus

Reusable Layer 3 foundation for order-`m`, dimension-`n` cubic tensors
`CubicTensor m n R := (Fin m → Fin n) → R` over an arbitrary scalar type `R`.

## Main declarations

* `CubicTensor`: order-`m`, dimension-`n` cubic tensor type `(Fin m → Fin n) → R`.
* `CubicTensor.countModeIdx`, `CubicTensor.diagonal`, `CubicTensor.identity`,
  `CubicTensor.IsDiagonal`, `CubicTensor.IsSymmetric`, `CubicTensor.toMatrix`,
  `CubicTensor.ofMatrix`: structural definitions, predicates, and order-2 matrix equivalence.
* `CubicTensor.modeMatrixProd`, `CubicTensor.modeVecProd`, `CubicTensor.multiVecProd`,
  `CubicTensor.allModeMatrixProd`, `CubicTensor.foldl_modeMatrixProd_eq_allModeMatrixProd`:
  mode products, fold identity, symmetry preservation, unit, and associativity laws.
* `CubicTensor.homogForm`, `CubicTensor.vecContract`, `CubicTensor.matContract`: contractions
  `A x^m`, `A x^{m-1}`, `A x^{m-2}`, contraction chain, order-2 specializations, diagonal
  formulas, `allModeMatrixProd` change of variables, homogeneity, zero vanishing, symmetry /
  Hermitianness, and linearity in `A`.
* `CubicTensor.continuous_homogForm`, `CubicTensor.continuous_vecContract`,
  `CubicTensor.continuous_matContract`, `CubicTensor.contDiff_homogForm`,
  `CubicTensor.contDiff_vecContract`, `CubicTensor.differentiable_homogForm`,
  `CubicTensor.differentiable_vecContract`, `CubicTensor.homogFormFDeriv`,
  `CubicTensor.vecContractFDeriv`, `CubicTensor.IsSymmetric.hasFDerivAt_homogForm`,
  `CubicTensor.IsSymmetric.hasFDerivAt_vecContract`: smoothness and exact Fréchet calculus over `ℝ`.
* `CubicTensor.nonSymmWitness`, `CubicTensor.symmNonDiagWitness`: `Fin 2` positive and negative
  witnesses for `IsDiagonal` and `IsSymmetric`.

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix

/-- An order-`m`, dimension-`n` cubic tensor with entries in `R`, modeled canonically as
`(Fin m → Fin n) → R`. -/
abbrev CubicTensor (m n : ℕ) (R : Type*) := (Fin m → Fin n) → R

namespace CubicTensor

/-! ### Private combinatorial helpers -/

private def permIdxEquiv {m n : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) :=
  ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

private lemma card_erase_two {m : ℕ} (hm : 2 ≤ m) :
    ((Finset.univ.erase (⟨0, Nat.zero_lt_two.trans_le hm⟩ : Fin m)).erase ⟨1, hm⟩).card =
      m - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero,
    Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]; omega

private lemma exists_ne_of_ne_const {m n : ℕ} {idx : Fin m → Fin n} {i : Fin n} {k₀ : Fin m}
    (hne : idx ≠ fun _ ↦ i) (hk₀ : idx k₀ = i) : ∃ k : Fin m, idx k ≠ idx k₀ := by
  by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).trans hk₀)

private lemma sum_prod_compl_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    (s : Finset (Fin m)) (g : Fin m → Fin n) (f : Fin m → Fin n → R) :
    (∑ idx : Fin m → Fin n, if ∀ k ∈ s, idx k = g k then ∏ k ∈ sᶜ, f k (idx k) else 0) =
    ∏ k ∈ sᶜ, ∑ l : Fin n, f k l := by
  let h : Fin m → Fin n → R := fun k l ↦ if k ∈ s then (if l = g k then 1 else 0) else f k l
  have hlhs : ∏ k : Fin m, ∑ l : Fin n, h k l = ∏ k ∈ sᶜ, ∑ l : Fin n, f k l := by
    rw [← Finset.prod_mul_prod_compl s, Finset.prod_eq_one fun k hk ↦ by simp [h, hk], one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.mem_compl.mp hk]
  rw [← hlhs, show (∏ k : Fin m, ∑ l : Fin n, h k l) = ∑ idx : Fin m → Fin n, ∏ k, h k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum h]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs with hc
  · symm; rw [← Finset.prod_mul_prod_compl s,
      Finset.prod_eq_one fun k hk ↦ by simp [h, hk, hc k hk], one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, Finset.mem_compl.mp hk]
  · push Not at hc; rcases hc with ⟨k, hks, hk⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h, hks, hk])).symm

private lemma swap_mem_erase {m : ℕ} {s : Finset (Fin m)} {a b l : Fin m}
    (hb : b ∈ s) (hl : l ∈ s.erase b) : Equiv.swap a b l ∈ s.erase a := by
  rcases Finset.mem_erase.mp hl with ⟨hlb, hls⟩
  refine Finset.mem_erase.mpr ⟨fun e ↦ hlb ((Equiv.swap a b).injective
    (e.trans (Equiv.swap_apply_right a b).symm)), ?_⟩
  by_cases hla : l = a
  · subst hla; simpa using hb
  · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]; exact hls

private lemma prod_erase_swap {m : ℕ} {R : Type*} [CommMonoid R]
    (s : Finset (Fin m)) (a b : Fin m) (ha : a ∈ s) (hb : b ∈ s) (f : Fin m → R) :
    ∏ l ∈ s.erase b, f (Equiv.swap a b l) = ∏ l ∈ s.erase a, f l :=
  Finset.prod_bij (fun l _ ↦ Equiv.swap a b l) (fun _ hl ↦ swap_mem_erase hb hl)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun l hl ↦ ⟨Equiv.swap a b l, by
      simpa [Equiv.swap_comm] using swap_mem_erase (a := b) (b := a) ha hl,
      Equiv.swap_apply_self a b l⟩) (fun _ _ ↦ rfl)

/-! ### Section 1: Structural definitions and basic predicates -/

section BasicDefs
variable {m n : ℕ} {R : Type*}

/-- Multiplicity of `i : Fin n` among the entries of a multi-index `idx : Fin m → Fin n`. -/
def countModeIdx (idx : Fin m → Fin n) (i : Fin n) : ℕ :=
  ∑ k : Fin m, if idx k = i then 1 else 0

theorem countModeIdx_def (idx : Fin m → Fin n) (i : Fin n) :
    countModeIdx idx i = ∑ k : Fin m, if idx k = i then 1 else 0 := rfl

/-- `countModeIdx` is invariant under permuting the modes of `idx`. -/
@[simp, grind =] theorem countModeIdx_comp_perm (π : Equiv.Perm (Fin m))
    (idx : Fin m → Fin n) (i : Fin n) : countModeIdx (idx ∘ π) i = countModeIdx idx i := by
  simp only [countModeIdx, Function.comp_apply]
  exact Equiv.sum_comp π (fun k ↦ if idx k = i then 1 else 0)

@[simp] theorem countModeIdx_const (i j : Fin n) :
    countModeIdx (fun _ : Fin m ↦ i) j = if i = j then m else 0 := by simp [countModeIdx]

/-- A cubic tensor is symmetric if its entries are invariant under every mode permutation. -/
def IsSymmetric (A : CubicTensor m n R) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n), A (idx ∘ π) = A idx

theorem isSymmetric_def (A : CubicTensor m n R) :
    A.IsSymmetric = (∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n), A (idx ∘ π) = A idx) := rfl

@[simp, grind =] theorem isSymmetric_iff (A : CubicTensor m n R) :
    A.IsSymmetric ↔ ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n), A (idx ∘ π) = A idx :=
  Iff.rfl

theorem isSymmetric_zero [Zero R] : (0 : CubicTensor m n R).IsSymmetric := fun _ _ ↦ rfl

theorem isSymmetric_add [Add R] {A B : CubicTensor m n R} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) : (A + B).IsSymmetric :=
  fun π idx ↦ congrArg₂ (· + ·) (hA π idx) (hB π idx)

theorem isSymmetric_smul {S : Type*} [SMul S R] (c : S) {A : CubicTensor m n R}
    (hA : A.IsSymmetric) : (c • A).IsSymmetric := fun π idx ↦ congrArg (c • ·) (hA π idx)

theorem isSymmetric_neg [Neg R] {A : CubicTensor m n R} (hA : A.IsSymmetric) :
    (-A).IsSymmetric := fun π idx ↦ congrArg (-·) (hA π idx)

theorem isSymmetric_sub [Sub R] {A B : CubicTensor m n R} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) : (A - B).IsSymmetric :=
  fun π idx ↦ congrArg₂ (· - ·) (hA π idx) (hB π idx)

/-- View an order-2 cubic tensor `A : CubicTensor 2 n R` as an `n × n` matrix. -/
def toMatrix (A : CubicTensor 2 n R) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ A ![i, j]

theorem toMatrix_def (A : CubicTensor 2 n R) : A.toMatrix = Matrix.of fun i j ↦ A ![i, j] := rfl

@[simp, grind =] theorem toMatrix_apply (A : CubicTensor 2 n R) (i j : Fin n) :
    A.toMatrix i j = A ![i, j] := rfl

/-- View an `n × n` matrix `M` as an order-2 cubic tensor `CubicTensor 2 n R`. -/
def ofMatrix (M : Matrix (Fin n) (Fin n) R) : CubicTensor 2 n R := fun idx ↦ M (idx 0) (idx 1)

theorem ofMatrix_def (M : Matrix (Fin n) (Fin n) R) :
    ofMatrix M = fun idx ↦ M (idx 0) (idx 1) := rfl

@[simp, grind =] theorem ofMatrix_apply (M : Matrix (Fin n) (Fin n) R) (idx : Fin 2 → Fin n) :
    ofMatrix M idx = M (idx 0) (idx 1) := rfl

@[simp, grind =] theorem toMatrix_ofMatrix (M : Matrix (Fin n) (Fin n) R) :
    (ofMatrix M).toMatrix = M := by ext i j; rfl

@[simp, grind =] theorem ofMatrix_toMatrix (A : CubicTensor 2 n R) : ofMatrix A.toMatrix = A := by
  funext idx; simpa only [ofMatrix_apply, toMatrix_apply] using
    congrArg A (funext fun k ↦ by fin_cases k <;> rfl)

/-- An `n × n` matrix is symmetric as an order-2 cubic tensor iff it is a symmetric matrix. -/
theorem isSymmetric_ofMatrix_iff (M : Matrix (Fin n) (Fin n) R) :
    (ofMatrix M).IsSymmetric ↔ M.IsSymm := by
  constructor
  · intro h; ext i j
    simpa [ofMatrix_apply, Matrix.transpose_apply] using h (Equiv.swap (0 : Fin 2) 1) ![i, j]
  · intro h π idx; simp only [ofMatrix_apply, Function.comp_apply]
    have h0 := (π 0).isLt; have h1 := (π 1).isLt
    have hne : (π 0).val ≠ (π 1).val := fun e ↦ absurd (π.injective (Fin.ext e)) (by decide)
    rcases (by omega : (π 0).val = 0 ∨ (π 0).val = 1) with hv | hv
    · rw [show π 0 = 0 from Fin.ext hv, show π 1 = 1 from Fin.ext (by omega)]
    · rw [show π 0 = 1 from Fin.ext hv, show π 1 = 0 from Fin.ext (by omega)]
      exact Matrix.IsSymm.apply h (idx 0) (idx 1)

/-- The matrix representation of a symmetric order-2 cubic tensor is symmetric. -/
theorem IsSymmetric.isSymm_toMatrix {A : CubicTensor 2 n R} (hA : A.IsSymmetric) :
    A.toMatrix.IsSymm := by rw [← isSymmetric_ofMatrix_iff, ofMatrix_toMatrix]; exact hA

end BasicDefs

section BasicZero
variable {m n : ℕ} {R : Type*} [Zero R]

/-- Diagonal order-`m`, dimension-`n` cubic tensor with diagonal entries `d` (zero if `m = 0`). -/
def diagonal (d : Fin n → R) : CubicTensor m n R :=
  fun idx ↦ if h : 0 < m then
    if ∀ k : Fin m, idx k = idx ⟨0, h⟩ then d (idx ⟨0, h⟩) else 0 else 0

theorem diagonal_def (d : Fin n → R) : diagonal (m := m) d = fun idx ↦ if h : 0 < m then
    if ∀ k : Fin m, idx k = idx ⟨0, h⟩ then d (idx ⟨0, h⟩) else 0 else 0 := rfl

@[simp, grind =] theorem diagonal_apply (d : Fin n → R) (idx : Fin m → Fin n) :
    diagonal (m := m) d idx = if h : 0 < m then
      if ∀ k : Fin m, idx k = idx ⟨0, h⟩ then d (idx ⟨0, h⟩) else 0 else 0 := rfl

/-- Evaluation of `diagonal d` on a constant multi-index when `0 < m`. -/
theorem diagonal_apply_const (hm : 0 < m) (d : Fin n → R) (i : Fin n) :
    diagonal (m := m) d (fun _ ↦ i) = d i := by simp [hm]

/-- `diagonal d` vanishes whenever two coordinates of `idx` differ. -/
theorem diagonal_apply_of_ne (d : Fin n → R) {idx : Fin m → Fin n} {j k : Fin m}
    (hjk : idx j ≠ idx k) : diagonal (m := m) d idx = 0 := by
  by_cases hm : 0 < m
  · simp only [diagonal_apply, hm, ↓reduceDIte, ite_eq_right_iff]
    exact fun hall ↦ absurd ((hall j).trans (hall k).symm) hjk
  · simp only [diagonal_apply, hm, ↓reduceDIte]

/-- A cubic tensor is diagonal if it vanishes on every multi-index having two distinct entries. -/
def IsDiagonal (A : CubicTensor m n R) : Prop :=
  ∀ idx : Fin m → Fin n, (∃ j k : Fin m, idx j ≠ idx k) → A idx = 0

theorem isDiagonal_def (A : CubicTensor m n R) :
    A.IsDiagonal = (∀ idx : Fin m → Fin n, (∃ j k : Fin m, idx j ≠ idx k) → A idx = 0) := rfl

@[simp, grind =] theorem isDiagonal_iff (A : CubicTensor m n R) :
    A.IsDiagonal ↔ ∀ (idx : Fin m → Fin n) (j k : Fin m), idx j ≠ idx k → A idx = 0 := by
  simp only [IsDiagonal, forall_exists_index]

/-- Every tensor `diagonal d` is diagonal. -/
theorem isDiagonal_diagonal (d : Fin n → R) : (diagonal (m := m) d).IsDiagonal :=
  (isDiagonal_iff _).mpr fun _ _ _ hjk ↦ diagonal_apply_of_ne d hjk

/-- Every diagonal cubic tensor is symmetric. -/
theorem IsDiagonal.isSymmetric {A : CubicTensor m n R} (hA : A.IsDiagonal) : A.IsSymmetric := by
  intro π idx; by_cases hc : ∃ j k : Fin m, idx j ≠ idx k
  · rcases hc with ⟨j, k, hjk⟩
    rw [hA idx ⟨j, k, hjk⟩, hA (idx ∘ π) ⟨π.symm j, π.symm k, by simpa using hjk⟩]
  · push Not at hc; rw [show idx ∘ π = idx from funext fun k ↦ hc (π k) k]

end BasicZero

section BasicIdentity
variable {R : Type*} [Zero R] [One R]

/-- The order-`m`, dimension-`n` identity cubic tensor with diagonal entries `1`. -/
def identity (m n : ℕ) : CubicTensor m n R := diagonal (fun _ : Fin n ↦ (1 : R))

theorem identity_def (m n : ℕ) :
    (identity m n : CubicTensor m n R) = diagonal (fun _ : Fin n ↦ (1 : R)) := rfl

@[simp, grind =] theorem identity_apply {m n : ℕ} (idx : Fin m → Fin n) :
    (identity m n : CubicTensor m n R) idx = if h : 0 < m then
      if ∀ k : Fin m, idx k = idx ⟨0, h⟩ then 1 else 0 else 0 := rfl

/-- Evaluation of `identity m n` on a constant multi-index when `0 < m`. -/
theorem identity_apply_const {m n : ℕ} (hm : 0 < m) (i : Fin n) :
    (identity m n : CubicTensor m n R) (fun _ ↦ i) = 1 := diagonal_apply_const hm _ i

/-- `identity m n` vanishes whenever two coordinates of `idx` differ. -/
theorem identity_apply_of_ne {m n : ℕ} {idx : Fin m → Fin n} {j k : Fin m} (hjk : idx j ≠ idx k) :
    (identity m n : CubicTensor m n R) idx = 0 := diagonal_apply_of_ne _ hjk

/-- The identity cubic tensor `identity m n` is diagonal. -/
theorem isDiagonal_identity (m n : ℕ) :
    (identity m n : CubicTensor m n R).IsDiagonal := isDiagonal_diagonal _

end BasicIdentity

/-! ### Section 2: Mode products -/

section ModeProdSemiring
variable {m n : ℕ} {R : Type*} [Semiring R]

/-- Mode-`k` matrix product `A ×_k B` replacing mode `k` by contraction against rows of `B`. -/
def modeMatrixProd (A : CubicTensor m n R) (k : Fin m)
    (B : Matrix (Fin n) (Fin n) R) : CubicTensor m n R :=
  fun idx ↦ ∑ j : Fin n, A (Function.update idx k j) * B (idx k) j

theorem modeMatrixProd_def (A : CubicTensor m n R) (k : Fin m) (B : Matrix (Fin n) (Fin n) R) :
    A.modeMatrixProd k B = fun idx ↦ ∑ j : Fin n, A (Function.update idx k j) * B (idx k) j := rfl

@[simp, grind =] theorem modeMatrixProd_apply (A : CubicTensor m n R) (k : Fin m)
    (B : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    (A.modeMatrixProd k B) idx = ∑ j : Fin n, A (Function.update idx k j) * B (idx k) j := rfl

@[simp, grind =] theorem modeMatrixProd_one (A : CubicTensor m n R) (k : Fin m) :
    A.modeMatrixProd k 1 = A := by funext idx; simp [Matrix.one_apply, Function.update_eq_self]

/-- Mode-`k` vector product contracting an order-`(m + 1)` tensor with `x : Fin n → R`. -/
def modeVecProd (A : CubicTensor (m + 1) n R) (k : Fin (m + 1)) (x : Fin n → R) :
    CubicTensor m n R := fun idx ↦ ∑ j : Fin n, A (k.insertNth j idx) * x j

theorem modeVecProd_def (A : CubicTensor (m + 1) n R) (k : Fin (m + 1)) (x : Fin n → R) :
    A.modeVecProd k x = fun idx ↦ ∑ j : Fin n, A (k.insertNth j idx) * x j := rfl

@[simp, grind =] theorem modeVecProd_apply (A : CubicTensor (m + 1) n R) (k : Fin (m + 1))
    (x : Fin n → R) (idx : Fin m → Fin n) :
    (A.modeVecProd k x) idx = ∑ j : Fin n, A (k.insertNth j idx) * x j := rfl

end ModeProdSemiring

section ModeProdCommSemiring
variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- Full multilinear contraction `A ×_0 x_0 ×_1 ⋯ ×_{m-1} x_{m-1}` against `m` vectors `xs`. -/
def multiVecProd (A : CubicTensor m n R) (xs : Fin m → Fin n → R) : R :=
  ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, xs k (idx k)

theorem multiVecProd_def (A : CubicTensor m n R) (xs : Fin m → Fin n → R) :
    A.multiVecProd xs = ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, xs k (idx k) := rfl

@[simp, grind =] theorem multiVecProd_zero_left (xs : Fin m → Fin n → R) :
    (0 : CubicTensor m n R).multiVecProd xs = 0 := by simp [multiVecProd]

/-- Simultaneous all-mode matrix product `A ×_0 B ×_1 ⋯ ×_{m-1} B`. -/
def allModeMatrixProd (A : CubicTensor m n R) (B : Matrix (Fin n) (Fin n) R) :
    CubicTensor m n R := fun idx ↦ ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, B (idx k) (jdx k)

theorem allModeMatrixProd_def (A : CubicTensor m n R) (B : Matrix (Fin n) (Fin n) R) :
    A.allModeMatrixProd B =
      fun idx ↦ ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, B (idx k) (jdx k) := rfl

@[simp, grind =] theorem allModeMatrixProd_apply (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    (A.allModeMatrixProd B) idx = ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, B (idx k) (jdx k) :=
  rfl

private lemma foldl_modeMatrixProd_eq (A : CubicTensor m n R) (B : Matrix (Fin n) (Fin n) R) :
    ∀ (l : List (Fin m)), l.Nodup → l.foldl (fun T k ↦ T.modeMatrixProd k B) A = fun idx ↦
      ∑ jdx : Fin m → Fin n, if ∀ k : Fin m, k ∉ l → jdx k = idx k then
        A jdx * ∏ k ∈ l.toFinset, B (idx k) (jdx k) else 0 := by
  intro l; induction l using List.reverseRecOn with
  | nil =>
    intro _; funext idx
    simp [show ∀ jdx : Fin m → Fin n, (∀ k, jdx k = idx k) ↔ jdx = idx from
      fun _ ↦ ⟨funext, fun h k ↦ congrFun h k⟩]
  | append_singleton l a ih =>
    intro hnd
    have h := List.nodup_append.mp hnd
    have hna : a ∉ l := fun ha ↦ h.2.2 a ha a (List.mem_singleton_self a) rfl
    funext idx; rw [List.foldl_concat, modeMatrixProd_apply, ih h.1]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    split_ifs with hcond
    · have huniq (j : Fin n) :
          (∀ k, k ∉ l → jdx k = Function.update idx a j k) ↔ j = jdx a :=
        ⟨fun h' ↦ by simpa using (h' a hna).symm, fun hj k hkl ↦ by
          by_cases hka : k = a
          · subst hka; simp [hj]
          · rw [Function.update_of_ne hka]; exact hcond k (by simp [hkl, hka])⟩
      rw [Finset.sum_eq_single (jdx a)]
      · have htrue := (huniq (jdx a)).mpr rfl
        split_ifs
        have hprod : ∏ k ∈ l.toFinset, B (Function.update idx a (jdx a) k) (jdx k) =
            ∏ k ∈ l.toFinset, B (idx k) (jdx k) := Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (show k ≠ a from fun e ↦ hna (e ▸ List.mem_toFinset.mp hk))]
        rw [hprod, show (l ++ [a]).toFinset = insert a l.toFinset by ext k; simp,
          Finset.prod_insert (show a ∉ l.toFinset by simpa using hna),
          mul_assoc, mul_comm (B (idx a) (jdx a))]
      · intro j _ hjne; simp [mt (huniq j).mp hjne]
      · exact fun h' ↦ absurd (Finset.mem_univ _) h'
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hf : ¬ (∀ k, k ∉ l → jdx k = Function.update idx a j k) := fun h' ↦ hcond fun k hk ↦ by
        have ⟨hkl, hka⟩ : k ∉ l ∧ k ≠ a := by simpa using hk
        simpa [Function.update_of_ne hka] using h' k hkl
      simp only [hf, ↓reduceIte, zero_mul]

/-- Folding `modeMatrixProd` over all modes `List.finRange m` yields `allModeMatrixProd`. -/
theorem foldl_modeMatrixProd_eq_allModeMatrixProd (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) :
    (List.finRange m).foldl (fun T k ↦ T.modeMatrixProd k B) A = A.allModeMatrixProd B := by
  rw [foldl_modeMatrixProd_eq A B (List.finRange m) (List.nodup_finRange m)]
  funext idx; rw [allModeMatrixProd_apply]
  simp [show (List.finRange m).toFinset = Finset.univ by ext k; simp]

/-- `allModeMatrixProd` preserves tensor symmetry. -/
theorem IsSymmetric.allModeMatrixProd {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (B : Matrix (Fin n) (Fin n) R) : (A.allModeMatrixProd B).IsSymmetric := by
  intro π idx; simp only [allModeMatrixProd_apply, Function.comp_apply]
  rw [← Equiv.sum_comp (permIdxEquiv π)]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  simp only [permIdxEquiv, Equiv.coe_fn_mk, Function.comp_apply, hA π jdx]
  congr 1; exact Equiv.prod_comp π (fun k ↦ B (idx k) (jdx k))

@[simp, grind =] theorem allModeMatrixProd_one (A : CubicTensor m n R) :
    A.allModeMatrixProd 1 = A := by
  funext idx; rw [allModeMatrixProd_apply, Finset.sum_eq_single idx]
  · simp
  · intro jdx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Associativity of `allModeMatrixProd` with respect to matrix multiplication. -/
theorem allModeMatrixProd_allModeMatrixProd (A : CubicTensor m n R)
    (B C : Matrix (Fin n) (Fin n) R) :
    (A.allModeMatrixProd B).allModeMatrixProd C = A.allModeMatrixProd (C * B) := by
  funext idx; simp only [allModeMatrixProd_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  rw [show ∏ k, (C * B) (idx k) (jdx k) =
      ∑ ldx : Fin m → Fin n, ∏ k, (C (idx k) (ldx k) * B (ldx k) (jdx k)) by
    simp only [Matrix.mul_apply]; simpa [Fintype.piFinset_univ] using
      Fintype.prod_sum fun (k : Fin m) (l : Fin n) ↦ C (idx k) l * B l (jdx k)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

end ModeProdCommSemiring

/-! ### Section 3: Homogeneous form and symmetric contractions -/

section ContractionsCommSemiring
variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- The degree-`m` homogeneous polynomial `A x^m = ∑ idx, A idx * ∏ k, x (idx k)`. -/
def homogForm (A : CubicTensor m n R) (x : Fin n → R) : R :=
  ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, x (idx k)

theorem homogForm_def (A : CubicTensor m n R) (x : Fin n → R) :
    A.homogForm x = ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, x (idx k) := rfl

/-- `homogForm` coincides with `multiVecProd` evaluated on the constant tuple `fun _ ↦ x`. -/
theorem homogForm_eq_multiVecProd (A : CubicTensor m n R) (x : Fin n → R) :
    A.homogForm x = A.multiVecProd (fun _ ↦ x) := rfl

/-- The `(m - 1)`-fold vector contraction `A x^{m-1}` (zero when `m = 0`). -/
def vecContract (A : CubicTensor m n R) (x : Fin n → R) : Fin n → R :=
  fun i ↦ if h : 0 < m then ∑ idx : Fin m → Fin n,
    if idx ⟨0, h⟩ = i then A idx * ∏ k ∈ Finset.univ.erase ⟨0, h⟩, x (idx k) else 0 else 0

theorem vecContract_def (A : CubicTensor m n R) (x : Fin n → R) :
    A.vecContract x = fun i ↦ if h : 0 < m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, h⟩ = i then A idx * ∏ k ∈ Finset.univ.erase ⟨0, h⟩, x (idx k) else 0 else 0 := rfl

@[simp, grind =] theorem vecContract_apply (A : CubicTensor m n R) (x : Fin n → R) (i : Fin n) :
    A.vecContract x i = if h : 0 < m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, h⟩ = i then A idx * ∏ k ∈ Finset.univ.erase ⟨0, h⟩, x (idx k) else 0 else 0 := rfl

/-- Explicit entry formula for `vecContract` when `0 < m`. -/
theorem vecContract_apply_of_pos (hm : 0 < m) (A : CubicTensor m n R) (x : Fin n → R)
    (i : Fin n) : A.vecContract x i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, hm⟩ = i then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0 := by
  simp only [vecContract_apply, hm, ↓reduceDIte]

/-- The `(m - 2)`-fold matrix contraction `A x^{m-2}` (zero when `m < 2`). -/
def matContract (A : CubicTensor m n R) (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : 2 ≤ m then ∑ idx : Fin m → Fin n,
    if idx ⟨0, Nat.zero_lt_two.trans_le h⟩ = i ∧ idx ⟨1, h⟩ = j then
      A idx * ∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le h⟩).erase ⟨1, h⟩, x (idx k)
    else 0 else 0

theorem matContract_def (A : CubicTensor m n R) (x : Fin n → R) :
    A.matContract x = Matrix.of fun i j ↦ if h : 2 ≤ m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, Nat.zero_lt_two.trans_le h⟩ = i ∧ idx ⟨1, h⟩ = j then
        A idx * ∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le h⟩).erase ⟨1, h⟩, x (idx k)
      else 0 else 0 := rfl

@[simp, grind =] theorem matContract_apply (A : CubicTensor m n R) (x : Fin n → R) (i j : Fin n) :
    A.matContract x i j = if h : 2 ≤ m then ∑ idx : Fin m → Fin n,
      if idx ⟨0, Nat.zero_lt_two.trans_le h⟩ = i ∧ idx ⟨1, h⟩ = j then
        A idx * ∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le h⟩).erase ⟨1, h⟩, x (idx k)
      else 0 else 0 := rfl

/-- Explicit entry formula for `matContract` when `2 ≤ m`. -/
theorem matContract_apply_of_two_le (hm : 2 ≤ m) (A : CubicTensor m n R) (x : Fin n → R)
    (i j : Fin n) : A.matContract x i j = ∑ idx : Fin m → Fin n,
      if idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i ∧ idx ⟨1, hm⟩ = j then
        A idx * ∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le hm⟩).erase ⟨1, hm⟩, x (idx k)
      else 0 := by simp only [matContract_apply, hm, ↓reduceDIte]

private lemma vecContract_dot_eq (hm : 0 < m) (A : CubicTensor m n R) (x v : Fin n → R) :
    A.vecContract x ⬝ᵥ v = ∑ idx : Fin m → Fin n,
      A idx * (∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)) * v (idx ⟨0, hm⟩) := by
  simp only [dotProduct, vecContract_apply_of_pos hm]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (idx ⟨0, hm⟩)]; simp only [Finset.mem_univ, ↓reduceIte]

private lemma matContract_mulVec_eq (hm : 2 ≤ m) (A : CubicTensor m n R) (x v : Fin n → R)
    (i : Fin n) : (A.matContract x *ᵥ v) i = ∑ idx : Fin m → Fin n,
      if idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i then
        A idx * (∏ k ∈ (Finset.univ.erase ⟨0, Nat.zero_lt_two.trans_le hm⟩).erase ⟨1, hm⟩,
          x (idx k)) * v (idx ⟨1, hm⟩) else 0 := by
  simp only [Matrix.mulVec, dotProduct, matContract_apply_of_two_le hm]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  by_cases hi : idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i
  · simp only [hi, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (idx ⟨1, hm⟩)]; simp only [Finset.mem_univ, ↓reduceIte]
  · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

@[simp, grind =] theorem homogForm_zero_left (x : Fin n → R) :
    (0 : CubicTensor m n R).homogForm x = 0 := by simp [homogForm]

@[simp, grind =] theorem vecContract_zero_left (x : Fin n → R) :
    (0 : CubicTensor m n R).vecContract x = 0 := by
  funext i; by_cases hm : 0 < m <;> simp [vecContract_apply, hm]

@[simp, grind =] theorem matContract_zero_left (x : Fin n → R) :
    (0 : CubicTensor m n R).matContract x = 0 := by
  ext i j; by_cases hm : 2 ≤ m <;> simp [matContract_apply, hm]

@[simp] theorem homogForm_add (A B : CubicTensor m n R) (x : Fin n → R) :
    (A + B).homogForm x = A.homogForm x + B.homogForm x := by
  simp only [homogForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem vecContract_add (A B : CubicTensor m n R) (x : Fin n → R) :
    (A + B).vecContract x = A.vecContract x + B.vecContract x := by
  funext i; by_cases hm : 0 < m
  · simp only [Pi.add_apply, vecContract_apply_of_pos hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_mul]
  · simp [vecContract_apply, hm]

@[simp] theorem matContract_add (A B : CubicTensor m n R) (x : Fin n → R) :
    (A + B).matContract x = A.matContract x + B.matContract x := by
  ext i j; by_cases hm : 2 ≤ m
  · simp only [Matrix.add_apply, matContract_apply_of_two_le hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_mul]
  · simp [matContract_apply, hm]

@[simp] theorem homogForm_smul_left (c : R) (A : CubicTensor m n R) (x : Fin n → R) :
    (c • A).homogForm x = c * A.homogForm x := by
  simp only [homogForm, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem vecContract_smul_left (c : R) (A : CubicTensor m n R) (x : Fin n → R) :
    (c • A).vecContract x = c • A.vecContract x := by
  funext i; by_cases hm : 0 < m
  · simp only [Pi.smul_apply, smul_eq_mul, vecContract_apply_of_pos hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_assoc]
  · simp [vecContract_apply, hm]

@[simp] theorem matContract_smul_left (c : R) (A : CubicTensor m n R) (x : Fin n → R) :
    (c • A).matContract x = c • A.matContract x := by
  ext i j; by_cases hm : 2 ≤ m
  · simp only [Matrix.smul_apply, smul_eq_mul, matContract_apply_of_two_le hm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_assoc]
  · simp [matContract_apply, hm]

/-- Contraction chain: `x ⬝ᵥ A.vecContract x = A.homogForm x` for `0 < m`. -/
theorem dotProduct_vecContract (hm : 0 < m) (A : CubicTensor m n R) (x : Fin n → R) :
    x ⬝ᵥ A.vecContract x = A.homogForm x := by
  rw [dotProduct_comm, vecContract_dot_eq hm, homogForm_def]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [mul_assoc, mul_comm _ (x (idx ⟨0, hm⟩)),
    Finset.mul_prod_erase Finset.univ (fun k ↦ x (idx k)) (Finset.mem_univ _)]

/-- Contraction chain: `(A.matContract x) *ᵥ x = A.vecContract x` for `2 ≤ m`. -/
theorem mulVec_matContract (hm : 2 ≤ m) (A : CubicTensor m n R) (x : Fin n → R) :
    (A.matContract x) *ᵥ x = A.vecContract x := by
  have h0 := Nat.zero_lt_two.trans_le hm
  have hk01 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, h0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  funext i; rw [matContract_mulVec_eq hm, vecContract_apply_of_pos h0]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_; split_ifs
  · rw [mul_assoc, mul_comm _ (x (idx ⟨1, hm⟩)), Finset.mul_prod_erase (Finset.univ.erase ⟨0, h0⟩)
      (fun k ↦ x (idx k)) (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ _⟩)]
  · rfl

/-- For order `m = 2`, `matContract` is identically `toMatrix`. -/
theorem matContract_two_eq_toMatrix (A : CubicTensor 2 n R) (x : Fin n → R) :
    A.matContract x = A.toMatrix := by
  ext i j
  rw [matContract_apply_of_two_le (le_refl 2), toMatrix_apply, Finset.sum_eq_single ![i, j]]
  · simp [show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide]
  · intro idx _ hne
    have hf : ¬ (idx 0 = i ∧ idx 1 = j) :=
      fun h ↦ hne (funext fun k ↦ by fin_cases k <;> simp [h])
    simp only [Fin.zero_eta, Fin.mk_one, hf, ↓reduceIte]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For order `m = 2`, `vecContract` agrees with matrix-vector multiplication by `toMatrix`. -/
theorem vecContract_two_eq_mulVec (A : CubicTensor 2 n R) (x : Fin n → R) :
    A.vecContract x = A.toMatrix *ᵥ x := by
  rw [← mulVec_matContract (le_refl 2), matContract_two_eq_toMatrix]

/-- Vector contraction of a diagonal cubic tensor when `0 < m`. -/
theorem vecContract_diagonal (hm : 0 < m) (d : Fin n → R) (x : Fin n → R) (i : Fin n) :
    (diagonal (m := m) d).vecContract x i = d i * x i ^ (m - 1) := by
  rw [vecContract_apply_of_pos hm, Finset.sum_eq_single (fun _ : Fin m ↦ i)]
  · simp only [↓reduceIte, diagonal_apply_const hm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · intro idx _ hne; split_ifs with h0
    · obtain ⟨_, hk⟩ := exists_ne_of_ne_const hne h0; rw [diagonal_apply_of_ne d hk, zero_mul]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Homogeneous form of a diagonal cubic tensor when `0 < m`. -/
theorem homogForm_diagonal (hm : 0 < m) (d : Fin n → R) (x : Fin n → R) :
    (diagonal (m := m) d).homogForm x = ∑ i : Fin n, d i * x i ^ m := by
  rw [← dotProduct_vecContract hm]; simp only [dotProduct, vecContract_diagonal hm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]

/-- Matrix contraction of a diagonal cubic tensor when `2 ≤ m`. -/
theorem matContract_diagonal (hm : 2 ≤ m) (d : Fin n → R) (x : Fin n → R) :
    (diagonal (m := m) d).matContract x = Matrix.diagonal (fun i ↦ d i * x i ^ (m - 2)) := by
  have h0 := Nat.zero_lt_two.trans_le hm
  ext i j; rw [matContract_apply_of_two_le hm, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single (fun _ : Fin m ↦ i)]
    · simp only [and_self, ↓reduceIte, diagonal_apply_const h0, Finset.prod_const,
        card_erase_two hm]
    · intro idx _ hne; split_ifs with hc
      · obtain ⟨_, hk⟩ := exists_ne_of_ne_const hne hc.1; rw [diagonal_apply_of_ne d hk, zero_mul]
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun idx _ ↦ ?_; split_ifs with hc
    · rw [diagonal_apply_of_ne d (show idx ⟨0, h0⟩ ≠ idx ⟨1, hm⟩ by rw [hc.1, hc.2]; exact hij),
        zero_mul]
    · rfl

/-- Change of variables for `homogForm` under `allModeMatrixProd`. -/
theorem homogForm_allModeMatrixProd (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (A.allModeMatrixProd B).homogForm x = A.homogForm (Bᵀ *ᵥ x) := by
  simp only [homogForm, allModeMatrixProd_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  rw [show ∏ k, (Bᵀ *ᵥ x) (jdx k) = ∑ idx : Fin m → Fin n, ∏ k, (B (idx k) (jdx k) * x (idx k)) by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; simpa [Fintype.piFinset_univ]
      using Fintype.prod_sum fun (k : Fin m) (i : Fin n) ↦ B i (jdx k) * x i]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm

/-- Change of variables for `vecContract` under `allModeMatrixProd` when `0 < m`. -/
theorem vecContract_allModeMatrixProd (hm : 0 < m) (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (A.allModeMatrixProd B).vecContract x = B *ᵥ A.vecContract (Bᵀ *ᵥ x) := by
  funext i; rw [vecContract_apply_of_pos hm, Matrix.mulVec, dotProduct_comm, vecContract_dot_eq hm]
  have hsplit (idx : Fin m → Fin n) : (if idx ⟨0, hm⟩ = i then (A.allModeMatrixProd B) idx *
      ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0) =
      ∑ jdx : Fin m → Fin n, (A jdx * B i (jdx ⟨0, hm⟩)) * if idx ⟨0, hm⟩ = i then
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, (B (idx k) (jdx k) * x (idx k)) else 0 := by
    by_cases hi : idx ⟨0, hm⟩ = i
    · simp only [hi, ↓reduceIte, allModeMatrixProd_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun jdx _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ B (idx k) (jdx k)) (Finset.mem_univ _),
        hi, Finset.prod_mul_distrib]; ring
    · simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hsplit]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsum := sum_prod_compl_eq ({⟨0, hm⟩} : Finset (Fin m)) (fun _ ↦ i)
    (fun k l ↦ B l (jdx k) * x l)
  rw [show ({⟨0, hm⟩} : Finset (Fin m))ᶜ = Finset.univ.erase ⟨0, hm⟩ by ext k; simp] at hsum
  simp only [Finset.mem_singleton, forall_eq] at hsum; rw [hsum, mul_right_comm]; rfl

/-- Change of variables for `matContract` under `allModeMatrixProd` when `2 ≤ m`. -/
theorem matContract_allModeMatrixProd (hm : 2 ≤ m) (A : CubicTensor m n R)
    (B : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (A.allModeMatrixProd B).matContract x = B * A.matContract (Bᵀ *ᵥ x) * Bᵀ := by
  have h0 := Nat.zero_lt_two.trans_le hm
  have hk01 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, h0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  ext i j; rw [matContract_apply_of_two_le hm]
  set t := (Finset.univ.erase (⟨0, h0⟩ : Fin m)).erase ⟨1, hm⟩
  have hsplit (idx : Fin m → Fin n) :
      (if idx ⟨0, h0⟩ = i ∧ idx ⟨1, hm⟩ = j then (A.allModeMatrixProd B) idx *
        ∏ k ∈ t, x (idx k) else 0) =
      ∑ jdx : Fin m → Fin n, (A jdx * B i (jdx ⟨0, h0⟩) * B j (jdx ⟨1, hm⟩)) *
        if idx ⟨0, h0⟩ = i ∧ idx ⟨1, hm⟩ = j then ∏ k ∈ t, (B (idx k) (jdx k) * x (idx k))
        else 0 := by
    by_cases hij : idx ⟨0, h0⟩ = i ∧ idx ⟨1, hm⟩ = j
    · simp only [hij.1, hij.2, and_self, ↓reduceIte, allModeMatrixProd_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun jdx _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ B (idx k) (jdx k)) (Finset.mem_univ _),
        ← Finset.mul_prod_erase (Finset.univ.erase ⟨0, h0⟩) (fun k ↦ B (idx k) (jdx k))
          (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ _⟩),
        hij.1, hij.2, Finset.prod_mul_distrib]; ring
    · simp only [hij, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hsplit]; rw [Finset.sum_comm, Matrix.mul_assoc, Matrix.mul_apply]
  change _ = ∑ p : Fin n, B i p * (A.matContract (Bᵀ *ᵥ x) *ᵥ B j) p
  simp_rw [matContract_mulVec_eq hm, Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_; rw [← Finset.mul_sum]
  let s : Finset (Fin m) := {⟨0, h0⟩, ⟨1, hm⟩}
  let g : Fin m → Fin n := fun k ↦ if k = ⟨0, h0⟩ then i else j
  have hsum := sum_prod_compl_eq s g (fun k l ↦ B l (jdx k) * x l)
  rw [show sᶜ = t by ext k; simp [s, t, and_comm]] at hsum
  simp_rw [show ∀ idx : Fin m → Fin n, (∀ k ∈ s, idx k = g k) ↔
    idx ⟨0, h0⟩ = i ∧ idx ⟨1, hm⟩ = j from fun _ ↦ by simp [s, g, hk01]] at hsum
  rw [hsum]; simp_rw [mul_ite, mul_zero]; rw [Finset.sum_ite_eq Finset.univ (jdx ⟨0, h0⟩)]
  simp only [Finset.mem_univ, ↓reduceIte]
  change (A jdx * B i (jdx ⟨0, h0⟩) * B j (jdx ⟨1, hm⟩)) * ∏ k ∈ t, (Bᵀ *ᵥ x) (jdx k) = _; ring

/-- Scaling homogeneity of `homogForm`: `A (t • x)^m = t^m * A x^m`. -/
theorem homogForm_smul (A : CubicTensor m n R) (t : R) (x : Fin n → R) :
    A.homogForm (t • x) = t ^ m * A.homogForm x := by
  simp only [homogForm, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scaling homogeneity of `vecContract`: `A (t • x)^{m-1} = t^{m-1} • A x^{m-1}`. -/
theorem vecContract_smul (A : CubicTensor m n R) (t : R) (x : Fin n → R) :
    A.vecContract (t • x) = t ^ (m - 1) • A.vecContract x := by
  funext i; by_cases hm : 0 < m
  · simp only [Pi.smul_apply, smul_eq_mul, vecContract_apply_of_pos hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs
    · simp only [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; ring
    · simp only [mul_zero]
  · simp [vecContract_apply, hm]

/-- Scaling homogeneity of `matContract`: `A (t • x)^{m-2} = t^{m-2} • A x^{m-2}`. -/
theorem matContract_smul (A : CubicTensor m n R) (t : R) (x : Fin n → R) :
    A.matContract (t • x) = t ^ (m - 2) • A.matContract x := by
  ext i j; by_cases hm : 2 ≤ m
  · simp only [Matrix.smul_apply, smul_eq_mul, matContract_apply_of_two_le hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        card_erase_two hm]; ring
    · simp only [mul_zero]
  · simp [matContract_apply, hm]

/-- `homogForm` vanishes at `x = 0` when `0 < m`. -/
theorem homogForm_zero (hm : 0 < m) (A : CubicTensor m n R) : A.homogForm 0 = 0 := by
  simpa [zero_pow hm.ne'] using homogForm_smul A (0 : R) 0

/-- `vecContract` vanishes at `x = 0` when `2 ≤ m`. -/
theorem vecContract_zero (hm : 2 ≤ m) (A : CubicTensor m n R) : A.vecContract 0 = 0 := by
  simpa [zero_pow (by omega : m - 1 ≠ 0)] using vecContract_smul A (0 : R) 0

/-- `matContract` vanishes at `x = 0` when `3 ≤ m`. -/
theorem matContract_zero (hm : 3 ≤ m) (A : CubicTensor m n R) : A.matContract 0 = 0 := by
  simpa [zero_pow (by omega : m - 2 ≠ 0)] using matContract_smul A (0 : R) 0

/-- For a symmetric cubic tensor `A`, the matrix contraction `A.matContract x` is symmetric. -/
theorem IsSymmetric.isSymm_matContract {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (x : Fin n → R) : (A.matContract x).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]; by_cases hm : 2 ≤ m
  · have h0 := Nat.zero_lt_two.trans_le hm
    let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, h0⟩ ⟨1, hm⟩
    rw [matContract_apply_of_two_le hm, matContract_apply_of_two_le hm,
      ← Equiv.sum_comp (permIdxEquiv π)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hcond : (permIdxEquiv π idx ⟨0, h0⟩ = j ∧ permIdxEquiv π idx ⟨1, hm⟩ = i) ↔
        (idx ⟨0, h0⟩ = i ∧ idx ⟨1, hm⟩ = j) := by simp [permIdxEquiv, π, and_comm]
    split_ifs with h1 h2 h3
    · rw [show A (permIdxEquiv π idx) = A idx from hA π idx]; congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [permIdxEquiv, π, Equiv.swap_apply_of_ne_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rfl
  · simp [matContract_apply, hm]

end ContractionsCommSemiring

section ContractionsCommRing
variable {m n : ℕ} {R : Type*} [CommRing R]

@[simp] theorem homogForm_neg (A : CubicTensor m n R) (x : Fin n → R) :
    (-A).homogForm x = -A.homogForm x := by simpa using homogForm_smul_left (-1 : R) A x

@[simp] theorem vecContract_neg (A : CubicTensor m n R) (x : Fin n → R) :
    (-A).vecContract x = -A.vecContract x := by simpa using vecContract_smul_left (-1 : R) A x

@[simp] theorem matContract_neg (A : CubicTensor m n R) (x : Fin n → R) :
    (-A).matContract x = -A.matContract x := by simpa using matContract_smul_left (-1 : R) A x

@[simp] theorem homogForm_sub (A B : CubicTensor m n R) (x : Fin n → R) :
    (A - B).homogForm x = A.homogForm x - B.homogForm x := by
  rw [sub_eq_add_neg, homogForm_add, homogForm_neg, ← sub_eq_add_neg]

@[simp] theorem vecContract_sub (A B : CubicTensor m n R) (x : Fin n → R) :
    (A - B).vecContract x = A.vecContract x - B.vecContract x := by
  rw [sub_eq_add_neg, vecContract_add, vecContract_neg, ← sub_eq_add_neg]

@[simp] theorem matContract_sub (A B : CubicTensor m n R) (x : Fin n → R) :
    (A - B).matContract x = A.matContract x - B.matContract x := by
  rw [sub_eq_add_neg, matContract_add, matContract_neg, ← sub_eq_add_neg]

end ContractionsCommRing

/-! ### Section 4: Continuity and Fréchet calculus over `ℝ` -/

section RealCalculus
variable {m n : ℕ}

private lemma contDiff_coord (i : Fin n) : ContDiff ℝ ⊤ (fun y : Fin n → ℝ ↦ y i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma contDiff_ite_prod (p : Prop) [Decidable p] (c : ℝ) (s : Finset (Fin m))
    (idx : Fin m → Fin n) :
    ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ if p then c * ∏ k ∈ s, x (idx k) else 0) := by
  split_ifs
  · exact contDiff_const.mul <| contDiff_prod fun k _ ↦ contDiff_coord (idx k)
  · exact contDiff_const

private lemma hasFDerivAt_coord (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt

/-- For a symmetric real cubic tensor `A`, `A.matContract x` is Hermitian. -/
theorem IsSymmetric.isHermitian_matContract {A : CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (x : Fin n → ℝ) : (A.matContract x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hA.isSymm_matContract x)

/-- `A.homogForm` is `ContDiff ℝ ⊤` for any cubic tensor `A` over `ℝ`. -/
theorem contDiff_homogForm (A : CubicTensor m n ℝ) : ContDiff ℝ ⊤ A.homogForm :=
  ContDiff.sum fun idx _ ↦ contDiff_const.mul <| contDiff_prod fun k _ ↦ contDiff_coord (idx k)

/-- `A.vecContract` is `ContDiff ℝ ⊤` for any cubic tensor `A` over `ℝ`. -/
theorem contDiff_vecContract (A : CubicTensor m n ℝ) : ContDiff ℝ ⊤ A.vecContract := by
  rw [contDiff_pi]; intro i; by_cases hm : 0 < m
  · simpa only [vecContract_apply, hm, ↓reduceDIte] using
      ContDiff.sum fun idx _ ↦ contDiff_ite_prod (idx ⟨0, hm⟩ = i) (A idx) _ idx
  · simp only [vecContract_apply, hm, ↓reduceDIte]; exact contDiff_const

/-- `A.homogForm` is continuous for any cubic tensor `A` over `ℝ`. -/
@[fun_prop] theorem continuous_homogForm (A : CubicTensor m n ℝ) : Continuous A.homogForm :=
  (contDiff_homogForm A).continuous

/-- `A.vecContract` is continuous for any cubic tensor `A` over `ℝ`. -/
@[fun_prop] theorem continuous_vecContract (A : CubicTensor m n ℝ) : Continuous A.vecContract :=
  (contDiff_vecContract A).continuous

/-- `A.matContract` is continuous for any cubic tensor `A` over `ℝ`. -/
@[fun_prop] theorem continuous_matContract (A : CubicTensor m n ℝ) : Continuous A.matContract := by
  refine continuous_matrix fun i j ↦ ContDiff.continuous (𝕜 := ℝ) (n := ⊤) ?_
  by_cases hm : 2 ≤ m
  · simpa only [matContract_apply, hm, ↓reduceDIte] using ContDiff.sum fun idx _ ↦
      contDiff_ite_prod (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ = i ∧ idx ⟨1, hm⟩ = j) (A idx) _ idx
  · simp only [matContract_apply, hm, ↓reduceDIte]; exact contDiff_const

/-- `A.homogForm` is Fréchet differentiable everywhere over `ℝ` (even without symmetry). -/
theorem differentiable_homogForm (A : CubicTensor m n ℝ) : Differentiable ℝ A.homogForm :=
  (contDiff_homogForm A).differentiable (by simp)

/-- `A.vecContract` is Fréchet differentiable everywhere over `ℝ` (even without symmetry). -/
theorem differentiable_vecContract (A : CubicTensor m n ℝ) : Differentiable ℝ A.vecContract :=
  (contDiff_vecContract A).differentiable (by simp)

/-- Bundled CLM `v ↦ m * (A.vecContract x ⬝ᵥ v)`, the Fréchet derivative of `homogForm` at `x`
when `A` is symmetric. -/
noncomputable def homogFormFDeriv (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (m : ℝ) • ∑ i : Fin n,
    (A.vecContract x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

theorem homogFormFDeriv_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.homogFormFDeriv x = (m : ℝ) • ∑ i : Fin n,
      (A.vecContract x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

@[simp, grind =] theorem homogFormFDeriv_apply (A : CubicTensor m n ℝ) (x v : Fin n → ℝ) :
    A.homogFormFDeriv x v = (m : ℝ) * (A.vecContract x ⬝ᵥ v) := by
  simp only [homogFormFDeriv, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Bundled CLM `v ↦ (m - 1) • (A.matContract x *ᵥ v)`, the Fréchet derivative of `vecContract`
at `x` when `A` is symmetric. -/
noncomputable def vecContractFDeriv (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ((m : ℝ) - 1) • ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
    (A.matContract x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

theorem vecContractFDeriv_def (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.vecContractFDeriv x = ((m : ℝ) - 1) • ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n,
      (A.matContract x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j := rfl

@[simp, grind =] theorem vecContractFDeriv_apply (A : CubicTensor m n ℝ) (x v : Fin n → ℝ) :
    A.vecContractFDeriv x v = ((m : ℝ) - 1) • (A.matContract x *ᵥ v) := by
  funext i; simp only [vecContractFDeriv, _root_.smul_apply, ContinuousLinearMap.pi_apply,
    _root_.sum_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]

/-- Exact Fréchet derivative of `A.homogForm` at `x` for symmetric `A` of order `m ≥ 1`. -/
theorem IsSymmetric.hasFDerivAt_homogForm (hm : 1 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (x : Fin n → ℝ) : HasFDerivAt A.homogForm (A.homogFormFDeriv x) x := by
  have hsum : HasFDerivAt A.homogForm _ x := HasFDerivAt.fun_sum fun idx _ ↦
    (HasFDerivAt.finsetProd fun k _ ↦ hasFDerivAt_coord (idx k) x).const_smul (A idx)
  refine hsum.congr_fderiv ?_; ext v
  simp only [homogFormFDeriv_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hmode (k : Fin m) : (∑ idx : Fin m → Fin n,
      A idx * ((∏ l ∈ Finset.univ.erase k, x (idx l)) * v (idx k))) = A.vecContract x ⬝ᵥ v := by
    let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ k
    rw [← Equiv.sum_comp (permIdxEquiv π), vecContract_dot_eq hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [permIdxEquiv, Equiv.coe_fn_mk, Function.comp_apply, hA π idx]
    rw [show π k = ⟨0, hm⟩ from Equiv.swap_apply_right ⟨0, hm⟩ k, mul_assoc]; congr 2
    exact prod_erase_swap Finset.univ ⟨0, hm⟩ k (Finset.mem_univ _) (Finset.mem_univ _) (x ∘ idx)
  simp_rw [hmode]; simp [Finset.sum_const, nsmul_eq_mul]

/-- Exact Fréchet derivative of `A.vecContract` at `x` for symmetric `A` of order `m ≥ 2`. -/
theorem IsSymmetric.hasFDerivAt_vecContract (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (x : Fin n → ℝ) : HasFDerivAt A.vecContract (A.vecContractFDeriv x) x := by
  have h0 := Nat.zero_lt_two.trans_le hm
  have hk01 : (⟨1, hm⟩ : Fin m) ≠ ⟨0, h0⟩ := Fin.ne_of_val_ne Nat.one_ne_zero
  set s := Finset.univ.erase (⟨0, h0⟩ : Fin m)
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  rw [show (fun y : Fin n → ℝ ↦ A.vecContract y i) = fun y ↦ ∑ idx : Fin m → Fin n,
      if idx ⟨0, h0⟩ = i then A idx * ∏ k ∈ s, y (idx k) else 0 from
    funext fun y ↦ vecContract_apply_of_pos h0 A y i]
  have hterm (idx : Fin m → Fin n) : HasFDerivAt (fun y : Fin n → ℝ ↦
      if idx ⟨0, h0⟩ = i then A idx * ∏ k ∈ s, y (idx k) else 0)
      (if idx ⟨0, h0⟩ = i then A idx • ∑ k ∈ s, (∏ l ∈ s.erase k, x (idx l)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (idx k) else 0) x := by
    by_cases hi : idx ⟨0, h0⟩ = i
    · simp only [hi, ↓reduceIte]
      exact (HasFDerivAt.finsetProd fun k _ ↦ hasFDerivAt_coord (idx k) x).const_smul (A idx)
    · simp only [hi, ↓reduceIte]; exact hasFDerivAt_const 0 x
  refine (HasFDerivAt.fun_sum fun idx _ ↦ hterm idx).congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    vecContractFDeriv_apply, Pi.smul_apply, smul_eq_mul, _root_.sum_apply]
  have hinner (idx : Fin m → Fin n) : (if idx ⟨0, h0⟩ = i then A idx • ∑ k ∈ s,
      (∏ l ∈ s.erase k, x (idx l)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (idx k)
      else 0) v = ∑ k ∈ s, if idx ⟨0, h0⟩ = i then
        A idx * ((∏ l ∈ s.erase k, x (idx l)) * v (idx k)) else 0 := by
    by_cases hi : idx ⟨0, h0⟩ = i
    · simp only [hi, ↓reduceIte, _root_.smul_apply, _root_.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    · simp only [hi, ↓reduceIte, _root_.zero_apply, Finset.sum_const_zero]
  simp_rw [hinner]; rw [Finset.sum_comm]
  have hmode (k : Fin m) (hk : k ∈ s) : (∑ idx : Fin m → Fin n, if idx ⟨0, h0⟩ = i then
      A idx * ((∏ l ∈ s.erase k, x (idx l)) * v (idx k)) else 0) = (A.matContract x *ᵥ v) i := by
    let π : Equiv.Perm (Fin m) := Equiv.swap ⟨1, hm⟩ k
    rw [← Equiv.sum_comp (permIdxEquiv π), matContract_mulVec_eq hm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hπ0 : π ⟨0, h0⟩ = ⟨0, h0⟩ :=
      Equiv.swap_apply_of_ne_of_ne hk01.symm (Finset.mem_erase.mp hk).1.symm
    have hcond : permIdxEquiv π idx ⟨0, h0⟩ = i ↔ idx ⟨0, h0⟩ = i := by simp [permIdxEquiv, hπ0]
    split_ifs with h1 h2 h3
    · rw [show A (permIdxEquiv π idx) = A idx from hA π idx,
        show v (permIdxEquiv π idx k) = v (idx ⟨1, hm⟩) by simp [permIdxEquiv, π], mul_assoc]
      congr 2; exact prod_erase_swap s ⟨1, hm⟩ k (Finset.mem_erase.mpr ⟨hk01, Finset.mem_univ _⟩)
        hk (x ∘ idx)
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rfl
  rw [Finset.sum_congr rfl hmode, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

end RealCalculus

/-! ### Section 5: Non-vacuity witnesses on `Fin 2` -/

section Witnesses

/-- Order-2, dimension-2 real cubic tensor corresponding to `[[0, 1], [0, 0]]`, witnessing
non-symmetry and non-diagonality. -/
def nonSymmWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![0, 1], ![0, 0]])

theorem nonSymmWitness_def : nonSymmWitness = ofMatrix (Matrix.of ![![0, 1], ![0, 0]]) := rfl

@[simp, grind =] theorem nonSymmWitness_apply (idx : Fin 2 → Fin 2) :
    nonSymmWitness idx = (![![(0 : ℝ), 1], ![0, 0]]) (idx 0) (idx 1) := rfl

/-- Order-2, dimension-2 real cubic tensor corresponding to `[[0, 1], [1, 0]]`, witnessing a
symmetric tensor that is not diagonal. -/
def symmNonDiagWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![0, 1], ![1, 0]])

theorem symmNonDiagWitness_def :
    symmNonDiagWitness = ofMatrix (Matrix.of ![![0, 1], ![1, 0]]) := rfl

@[simp, grind =] theorem symmNonDiagWitness_apply (idx : Fin 2 → Fin 2) :
    symmNonDiagWitness idx = (![![(0 : ℝ), 1], ![1, 0]]) (idx 0) (idx 1) := rfl

/-- `nonSymmWitness` is not symmetric. -/
theorem not_isSymmetric_nonSymmWitness : ¬ nonSymmWitness.IsSymmetric := by
  intro h; have h01 := h (Equiv.swap (0 : Fin 2) 1) ![1, 0]
  norm_num [nonSymmWitness_apply] at h01

/-- `nonSymmWitness` is not diagonal. -/
theorem not_isDiagonal_nonSymmWitness : ¬ nonSymmWitness.IsDiagonal :=
  fun h ↦ not_isSymmetric_nonSymmWitness h.isSymmetric

/-- `symmNonDiagWitness` is symmetric. -/
theorem isSymmetric_symmNonDiagWitness : symmNonDiagWitness.IsSymmetric := by
  rw [symmNonDiagWitness_def, isSymmetric_ofMatrix_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `symmNonDiagWitness` is not diagonal. -/
theorem not_isDiagonal_symmNonDiagWitness : ¬ symmNonDiagWitness.IsDiagonal := by
  intro h; have h01 := h ![0, 1] ⟨0, 1, by decide⟩; norm_num [symmNonDiagWitness_apply] at h01

/-- Positive non-vacuity witness for `IsDiagonal` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isDiagonal_two : ∃ A : CubicTensor 2 2 ℝ, A.IsDiagonal :=
  ⟨identity 2 2, isDiagonal_identity 2 2⟩

/-- Negative witness for `IsDiagonal` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isDiagonal_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsDiagonal :=
  ⟨nonSymmWitness, not_isDiagonal_nonSymmWitness⟩

/-- Positive non-vacuity witness for `IsSymmetric` on `CubicTensor 2 2 ℝ`. -/
theorem exists_isSymmetric_two : ∃ A : CubicTensor 2 2 ℝ, A.IsSymmetric :=
  ⟨identity 2 2, (isDiagonal_identity 2 2).isSymmetric⟩

/-- Negative witness for `IsSymmetric` on `CubicTensor 2 2 ℝ`. -/
theorem exists_not_isSymmetric_two : ∃ A : CubicTensor 2 2 ℝ, ¬ A.IsSymmetric :=
  ⟨nonSymmWitness, not_isSymmetric_nonSymmWitness⟩

/-- Strict separation witness: a symmetric `CubicTensor 2 2 ℝ` that is not diagonal. -/
theorem exists_isSymmetric_not_isDiagonal_two :
    ∃ A : CubicTensor 2 2 ℝ, A.IsSymmetric ∧ ¬ A.IsDiagonal :=
  ⟨symmNonDiagWitness, isSymmetric_symmNonDiagWitness, not_isDiagonal_symmNonDiagWitness⟩

end Witnesses

end CubicTensor
