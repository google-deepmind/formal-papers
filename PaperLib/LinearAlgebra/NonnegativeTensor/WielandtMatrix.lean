module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Data.Matrix.Mul

import Mathlib.Tactic.Ring

/-!
# Matrix Zero-Nonzero Patterns, Primitive Indices, and Wielandt's Extremal Matrix

This module defines the zero-nonzero pattern `Matrix.zeroPattern` of an arbitrary matrix, the
primitive index (exponent of primitivity) `Matrix.primitiveIndex` of a square matrix over an
ordered semiring, and Wielandt's extremal `n × n` matrix `Matrix.wielandtMatrix` over `ℝ`. For
every `n ≥ 2`, we prove that `wielandtMatrix n` is primitive, that the `(n - 1, n - 1)` entry of
`wielandtMatrix n ^ ((n - 1) ^ 2)` vanishes, and hence that `(n - 1) ^ 2 + 1` is a lower bound for
`(wielandtMatrix n).primitiveIndex` (witnessing sharpness of Wielandt's upper bound).

## Main declarations

* `Matrix.zeroPattern`, `Matrix.zeroPattern_eq_zeroPattern_iff`,
  `Matrix.zeroPattern_eq_iff_pos_iff_pos`: `0`-`1` zero-nonzero indicator matrix and entrywise
  characterizations of pattern equality.
* `Matrix.primitiveIndex`, `Matrix.IsPrimitive.primitiveIndex_pos`,
  `Matrix.IsPrimitive.pow_primitiveIndex_pos`, `Matrix.primitiveIndex_le`,
  `Matrix.IsPrimitive.pow_pos_of_primitiveIndex_le`, `Matrix.primitiveIndex_eq_iff`: primitive
  index of a square matrix and its order-theoretic characterization for primitive matrices.
* `Matrix.wielandtMatrix`, `Matrix.wielandtMatrix_nonneg`, `Matrix.isPrimitive_wielandtMatrix`,
  `Matrix.wielandtMatrix_pow_sq_sub_one_apply_last`,
  `Matrix.wielandtBound_le_primitiveIndex_wielandtMatrix`: Wielandt's `n × n` matrix, its
  primitivity for `n ≥ 2`, exact vanishing at exponent `(n - 1) ^ 2`, and the lower bound
  `(n - 1) ^ 2 + 1 ≤ (wielandtMatrix n).primitiveIndex`.
* `Matrix.primitiveIndex_wielandtMatrix_two`, `Matrix.not_isPrimitive_one_fin_two`: concrete
  evaluation at `n = 2` and non-primitivity of the `2 × 2` identity matrix.

## References

* Pingzhi Yuan, Zilong He, Lihua You, *A conjecture on the primitive degree of Tensors*,
  arXiv:1310.8461 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Matrix

/-! ### Zero-nonzero pattern of a matrix -/

section ZeroPattern

variable {m n R S : Type*}

/-- The zero-nonzero pattern of a matrix `M`, replacing zero entries by `0 : S` and nonzero
entries by `1 : S`. -/
noncomputable def zeroPattern [Zero R] [Zero S] [One S] (M : Matrix m n R) : Matrix m n S :=
  Matrix.of fun i j ↦ by classical exact if M i j = 0 then 0 else 1

/-- Definitional expansion of `Matrix.zeroPattern`. -/
theorem zeroPattern_def [Zero R] [Zero S] [One S] (M : Matrix m n R) :
    M.zeroPattern (S := S) =
      Matrix.of fun i j ↦ by classical exact if M i j = 0 then 0 else 1 :=
  rfl

@[simp, grind =]
theorem zeroPattern_apply [Zero R] [Zero S] [One S] (M : Matrix m n R) (i : m) (j : n) :
    M.zeroPattern (S := S) i j = (by classical exact if M i j = 0 then 0 else 1) :=
  rfl

theorem zeroPattern_eq_zero_iff [Zero R] [Zero S] [One S] [NeZero (1 : S)]
    (M : Matrix m n R) (i : m) (j : n) :
    M.zeroPattern (S := S) i j = 0 ↔ M i j = 0 := by
  rw [zeroPattern_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ False.elim (one_ne_zero h10), fun h0 ↦ False.elim (h h0)⟩

theorem zeroPattern_eq_one_iff [Zero R] [Zero S] [One S] [NeZero (1 : S)]
    (M : Matrix m n R) (i : m) (j : n) :
    M.zeroPattern (S := S) i j = 1 ↔ M i j ≠ 0 := by
  rw [zeroPattern_apply]
  split_ifs with h
  · exact ⟨fun h01 ↦ False.elim (zero_ne_one h01), fun hne ↦ False.elim (hne h)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Over a nontrivial `0`-`1` target `S`, two matrices have the same zero-nonzero pattern if and
only if they have the exact same zero entries. -/
theorem zeroPattern_eq_zeroPattern_iff [Zero R] [Zero S] [One S] [NeZero (1 : S)]
    {M N : Matrix m n R} :
    M.zeroPattern (S := S) = N.zeroPattern (S := S) ↔ ∀ i j, (M i j = 0 ↔ N i j = 0) := by
  constructor
  · intro h i j
    have hij : M.zeroPattern (S := S) i j = N.zeroPattern (S := S) i j := by rw [h]
    rw [← zeroPattern_eq_zero_iff (S := S) M i j, ← zeroPattern_eq_zero_iff (S := S) N i j, hij]
  · intro h
    ext i j
    classical
    simp only [zeroPattern_apply]
    by_cases hM : M i j = 0
    · have hN : N i j = 0 := (h i j).mp hM
      simp [hM, hN]
    · have hN : N i j ≠ 0 := fun hN0 ↦ hM ((h i j).mpr hN0)
      simp [hM, hN]

/-- For entrywise nonnegative matrices over a partially ordered type with `0`, having the same
zero-nonzero pattern over a nontrivial `0`-`1` target `S` is equivalent to having the exact same
strictly positive entries. -/
theorem zeroPattern_eq_iff_pos_iff_pos [Zero R] [PartialOrder R] [Zero S] [One S] [NeZero (1 : S)]
    {M N : Matrix m n R} (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) :
    M.zeroPattern (S := S) = N.zeroPattern (S := S) ↔ ∀ i j, (0 < M i j ↔ 0 < N i j) := by
  rw [zeroPattern_eq_zeroPattern_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hM_iff : 0 < M i j ↔ M i j ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hM i j) hne.symm⟩
  have hN_iff : 0 < N i j ↔ N i j ≠ 0 :=
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hN i j) hne.symm⟩
  rw [hM_iff, hN_iff]
  exact not_iff_not.symm

end ZeroPattern

/-! ### Primitive index of a square matrix -/

section PrimitiveIndexSemiring

variable {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R] [PartialOrder R]

/-- The primitive index (exponent of primitivity) of a square matrix `M`, defined as the infimum
`sInf { k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (M ^ k) i j }` (which equals the least positive exponent
`k` with `M ^ k` entrywise strictly positive when such `k` exists, and `0` otherwise). -/
noncomputable def primitiveIndex (M : Matrix V V R) : ℕ :=
  sInf { k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (M ^ k) i j }

/-- Definitional expansion of `Matrix.primitiveIndex`. -/
theorem primitiveIndex_def (M : Matrix V V R) :
    M.primitiveIndex = sInf { k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (M ^ k) i j } :=
  rfl

/-- Any positive exponent `k` for which `M ^ k` is entrywise strictly positive bounds
`M.primitiveIndex` from above. -/
theorem primitiveIndex_le {M : Matrix V V R} {k : ℕ} (hk : 0 < k)
    (hpos : ∀ i j : V, 0 < (M ^ k) i j) :
    M.primitiveIndex ≤ k :=
  Nat.sInf_le ⟨hk, hpos⟩

end PrimitiveIndexSemiring

section PrimitiveIndexRing

variable {V R : Type*} [Fintype V] [DecidableEq V] [Ring R] [LinearOrder R]

private lemma primitiveIndex_mem_of_isPrimitive {M : Matrix V V R} (hM : M.IsPrimitive) :
    M.primitiveIndex ∈ { k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (M ^ k) i j } := by
  obtain ⟨k, hk_pos, hk⟩ := hM.exists_pos_pow
  exact Nat.sInf_mem ⟨k, hk_pos, hk⟩

/-- The primitive index of a primitive matrix is strictly positive. -/
theorem IsPrimitive.primitiveIndex_pos {M : Matrix V V R} (hM : M.IsPrimitive) :
    0 < M.primitiveIndex :=
  (primitiveIndex_mem_of_isPrimitive hM).1

/-- Raising a primitive matrix `M` to its primitive index produces an entrywise strictly positive
matrix. -/
theorem IsPrimitive.pow_primitiveIndex_pos {M : Matrix V V R} (hM : M.IsPrimitive) (i j : V) :
    0 < (M ^ M.primitiveIndex) i j :=
  (primitiveIndex_mem_of_isPrimitive hM).2 i j

/-- Over a strictly ordered ring, every power `M ^ k` of a primitive matrix `M` with
`M.primitiveIndex ≤ k` is entrywise strictly positive. -/
theorem IsPrimitive.pow_pos_of_primitiveIndex_le [IsStrictOrderedRing R] {M : Matrix V V R}
    (hM : M.IsPrimitive) {k : ℕ} (hk : M.primitiveIndex ≤ k) (i j : V) :
    0 < (M ^ k) i j :=
  pow_apply_pos_of_le hM.nonneg hM.primitiveIndex_pos hM.pow_primitiveIndex_pos hk i j

/-- Over a strictly ordered ring, a positive integer `k` equals the primitive index of a primitive
matrix `M` if and only if `M ^ k` is entrywise strictly positive and every smaller positive power
`M ^ l` (`0 < l < k`) has at least one zero entry. -/
theorem primitiveIndex_eq_iff [IsStrictOrderedRing R] {M : Matrix V V R} (hM : M.IsPrimitive)
    {k : ℕ} (hk : 0 < k) :
    M.primitiveIndex = k ↔
      (∀ i j, 0 < (M ^ k) i j) ∧ ∀ l, 0 < l → l < k → ∃ i j, (M ^ l) i j = 0 := by
  constructor
  · rintro rfl
    refine ⟨hM.pow_primitiveIndex_pos, fun l hl0 hlt ↦ ?_⟩
    by_contra! hne
    have hpos_l : ∀ i j, 0 < (M ^ l) i j := fun i j ↦
      lt_of_le_of_ne (pow_apply_nonneg hM.nonneg l i j) (hne i j).symm
    exact not_le_of_gt hlt (primitiveIndex_le hl0 hpos_l)
  · rintro ⟨hpos, hmin⟩
    have hle : M.primitiveIndex ≤ k := primitiveIndex_le hk hpos
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨i, j, hij0⟩ := hmin M.primitiveIndex hM.primitiveIndex_pos hlt
      exact False.elim ((ne_of_gt (hM.pow_primitiveIndex_pos i j)) hij0)
    · exact heq

end PrimitiveIndexRing

/-! ### Wielandt's extremal `n × n` matrix -/

/-- Wielandt's `n × n` matrix over `ℝ`, with entry `1` at `(0, n - 2)`, `(0, n - 1)`, and every
subdiagonal position `(j + 1, j)`, and `0` elsewhere. -/
def wielandtMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if ((i : ℕ) = 0 ∧ ((j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1)) ∨ (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

/-- Definitional expansion of `Matrix.wielandtMatrix`. -/
theorem wielandtMatrix_def (n : ℕ) :
    wielandtMatrix n = Matrix.of fun (i j : Fin n) ↦
      if ((i : ℕ) = 0 ∧ ((j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1)) ∨ (i : ℕ) = (j : ℕ) + 1 then 1
      else 0 :=
  rfl

@[simp, grind =]
theorem wielandtMatrix_apply (n : ℕ) (i j : Fin n) :
    wielandtMatrix n i j =
      if ((i : ℕ) = 0 ∧ ((j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1)) ∨ (i : ℕ) = (j : ℕ) + 1 then 1
      else 0 :=
  rfl

/-- Every entry of `wielandtMatrix n` is nonnegative. -/
theorem wielandtMatrix_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ wielandtMatrix n i j := by
  rw [wielandtMatrix_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private lemma pow_mul_diag_pos {V R : Type*} [Fintype V] [DecidableEq V]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix V V R}
    (hA : ∀ i j, 0 ≤ A i j) {c : ℕ} {v : V} (hc : 0 < (A ^ c) v v) (p : ℕ) :
    0 < (A ^ (p * c)) v v := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul]
    exact pow_add_apply_pos hA ih hc

private lemma wielandtMatrix_subdiag_pos {n a : ℕ} (ha : a + 1 < n) :
    0 < wielandtMatrix n ⟨a + 1, ha⟩ ⟨a, by omega⟩ := by
  simp [wielandtMatrix_apply]

private lemma wielandtMatrix_top_penult_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < wielandtMatrix n ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := by
  simp [wielandtMatrix_apply]

private lemma wielandtMatrix_top_last_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < wielandtMatrix n ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  simp [wielandtMatrix_apply]

private lemma wielandtMatrix_pow_descent_pos {n a b : ℕ} (hab : a + b < n) :
    0 < (wielandtMatrix n ^ b) ⟨a + b, hab⟩ ⟨a, by omega⟩ := by
  induction b with
  | zero =>
    have heq : (⟨a + 0, hab⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext (Nat.add_zero a)
    rw [heq, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ b ih =>
    have hstep : 0 < (wielandtMatrix n ^ 1) ⟨a + b + 1, hab⟩ ⟨a + b, by omega⟩ := by
      rw [pow_one]
      exact wielandtMatrix_subdiag_pos hab
    have hcomb :=
      pow_add_apply_pos (wielandtMatrix_nonneg n) hstep (ih (by omega))
    have hexp : 1 + b = b + 1 := Nat.add_comm 1 b
    have hidx : (⟨a + b + 1, hab⟩ : Fin n) = ⟨a + (b + 1), hab⟩ := Fin.ext (Nat.add_assoc a b 1)
    rwa [hexp, hidx] at hcomb

private lemma wielandtMatrix_pow_pred_zero_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (wielandtMatrix n ^ (n - 1)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h1 : 0 < (wielandtMatrix n ^ 1) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ := by
    rw [pow_one]
    exact wielandtMatrix_top_penult_pos hn
  have h2 : 0 < (wielandtMatrix n ^ (n - 2)) ⟨n - 2, by omega⟩ ⟨0, by omega⟩ := by
    simpa using wielandtMatrix_pow_descent_pos (n := n) (a := 0) (b := n - 2) (by omega)
  have hcomb := pow_add_apply_pos (wielandtMatrix_nonneg n) h1 h2
  have hexp : 1 + (n - 2) = n - 1 := by omega
  rwa [hexp] at hcomb

private lemma wielandtMatrix_pow_self_zero_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (wielandtMatrix n ^ n) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h1 : 0 < (wielandtMatrix n ^ 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    rw [pow_one]
    exact wielandtMatrix_top_last_pos hn
  have h2 : 0 < (wielandtMatrix n ^ (n - 1)) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    simpa using wielandtMatrix_pow_descent_pos (n := n) (a := 0) (b := n - 1) (by omega)
  have hcomb := pow_add_apply_pos (wielandtMatrix_nonneg n) h1 h2
  have hexp : 1 + (n - 1) = n := by omega
  rwa [hexp] at hcomb

private lemma wielandtMatrix_pow_zero_pos_of_ge {n m : ℕ} (hn : 2 ≤ n)
    (hm : (n - 2) * (n - 1) ≤ m) :
    0 < (wielandtMatrix n ^ m) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let q := m % (n - 1)
  let d := m / (n - 1)
  have hq_lt : q < n - 1 := Nat.mod_lt m (by omega)
  have hdiv : (n - 1) * d + q = m := Nat.div_add_mod m (n - 1)
  have hd_ge : n - 2 ≤ d := by
    by_contra! hd_lt
    have hmul : (n - 1) * (d + 1) ≤ (n - 1) * (n - 2) :=
      Nat.mul_le_mul_left (n - 1) (by omega)
    have hlt1 : m < (n - 1) * (d + 1) := by
      calc m = (n - 1) * d + q := hdiv.symm
        _ < (n - 1) * d + (n - 1) := by omega
        _ = (n - 1) * (d + 1) := by ring
    have hlt2 : m < (n - 2) * (n - 1) := by
      calc m < (n - 1) * (d + 1) := hlt1
        _ ≤ (n - 1) * (n - 2) := hmul
        _ = (n - 2) * (n - 1) := Nat.mul_comm _ _
    exact not_le_of_gt hlt2 hm
  have hqd : q ≤ d := by omega
  have hdecomp : (d - q) * (n - 1) + q * n = m := by
    have hsub : d - q + q = d := Nat.sub_add_cancel hqd
    have hn1 : n = (n - 1) + 1 := by omega
    calc (d - q) * (n - 1) + q * n
      _ = (d - q) * (n - 1) + q * ((n - 1) + 1) := by rw [← hn1]
      _ = (d - q + q) * (n - 1) + q := by ring
      _ = d * (n - 1) + q := by rw [hsub]
      _ = (n - 1) * d + q := by rw [Nat.mul_comm]
      _ = m := hdiv
  rw [← hdecomp]
  exact pow_add_apply_pos (wielandtMatrix_nonneg n)
    (pow_mul_diag_pos (wielandtMatrix_nonneg n) (wielandtMatrix_pow_pred_zero_pos hn) (d - q))
    (pow_mul_diag_pos (wielandtMatrix_nonneg n) (wielandtMatrix_pow_self_zero_pos hn) q)

/-- For every `n ≥ 2`, Wielandt's `n × n` matrix is primitive. -/
theorem isPrimitive_wielandtMatrix {n : ℕ} (hn : 2 ≤ n) :
    (wielandtMatrix n).IsPrimitive := by
  refine ⟨wielandtMatrix_nonneg n, n ^ 2 + n, Nat.add_pos_right (n ^ 2) (by omega), fun i j ↦ ?_⟩
  have hi_lt : (i : ℕ) < n := i.isLt
  have hj_lt : (j : ℕ) < n := j.isLt
  have hi_desc : 0 < (wielandtMatrix n ^ (i : ℕ)) i ⟨0, by omega⟩ := by
    have h := wielandtMatrix_pow_descent_pos (n := n) (a := 0) (b := (i : ℕ)) (by omega)
    have hidx : (⟨0 + (i : ℕ), by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add _)
    rwa [hidx] at h
  let m := n ^ 2 - (i : ℕ) + (j : ℕ)
  have hm_ge : (n - 2) * (n - 1) ≤ m := by
    have hsq : (n - 2) * (n - 1) + n ≤ n ^ 2 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
      have h1 : t + 2 - 2 = t := by omega
      have h2 : t + 2 - 1 = t + 1 := by omega
      have hid : (t + 2) ^ 2 = t * (t + 1) + (t + 2) + (2 * t + 2) := by ring
      rw [h1, h2, hid]
      omega
    omega
  have hm_loop : 0 < (wielandtMatrix n ^ m) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    wielandtMatrix_pow_zero_pos_of_ge hn hm_ge
  have hj_tail : 0 < (wielandtMatrix n ^ (n - (j : ℕ))) ⟨0, by omega⟩ j := by
    have hstep : 0 < (wielandtMatrix n ^ 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
      rw [pow_one]
      exact wielandtMatrix_top_last_pos hn
    have hdesc : 0 < (wielandtMatrix n ^ (n - 1 - (j : ℕ))) ⟨n - 1, by omega⟩ j := by
      have h :=
        wielandtMatrix_pow_descent_pos (n := n) (a := (j : ℕ)) (b := n - 1 - (j : ℕ)) (by omega)
      have hidx1 : (⟨(j : ℕ) + (n - 1 - (j : ℕ)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        dsimp
        omega
      have hidx2 : (⟨(j : ℕ), by omega⟩ : Fin n) = j := Fin.ext rfl
      rwa [hidx1, hidx2] at h
    have hcomb := pow_add_apply_pos (wielandtMatrix_nonneg n) hstep hdesc
    have hexp : 1 + (n - 1 - (j : ℕ)) = n - (j : ℕ) := by omega
    rwa [hexp] at hcomb
  have h12 := pow_add_apply_pos (wielandtMatrix_nonneg n) hi_desc hm_loop
  have h123 := pow_add_apply_pos (wielandtMatrix_nonneg n) h12 hj_tail
  have htot : (i : ℕ) + m + (n - (j : ℕ)) = n ^ 2 + n := by
    have hn_le_sq : n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left n (by omega)
    omega
  rwa [htot] at h123

private lemma wielandtMatrix_pos_iff {n : ℕ} {i j : Fin n} :
    0 < wielandtMatrix n i j ↔
      ((i : ℕ) = 0 ∧ ((j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1)) ∨ (i : ℕ) = (j : ℕ) + 1 := by
  rw [wielandtMatrix_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ zero_lt_one⟩
  · exact ⟨fun h0 ↦ False.elim (lt_irrefl 0 h0), fun hh ↦ False.elim (h hh)⟩

private lemma wielandtMatrix_pow_apply_last_pos_decomp {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (i : Fin n),
      0 < (wielandtMatrix n ^ k) i ⟨n - 1, by omega⟩ →
        (k = 0 ∧ (i : ℕ) = n - 1) ∨ ∃ a b : ℕ, k = (i : ℕ) + 1 + a * (n - 1) + b * n
  | 0, i, h => by
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · exact Or.inl ⟨rfl, congrArg Fin.val hij⟩
    · exact False.elim (lt_irrefl 0 h)
  | k + 1, i, h => by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨u, -, hu_mul⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun x _ ↦
        mul_nonneg (wielandtMatrix_nonneg n i x)
          (pow_apply_nonneg (wielandtMatrix_nonneg n) k x last)).mp h
    have hW_nonneg : 0 ≤ wielandtMatrix n i u := wielandtMatrix_nonneg n i u
    have hWk_nonneg : 0 ≤ (wielandtMatrix n ^ k) u last :=
      pow_apply_nonneg (wielandtMatrix_nonneg n) k u last
    have hW_pos : 0 < wielandtMatrix n i u :=
      lt_of_le_of_ne hW_nonneg fun h0 ↦ by
        rw [← h0, zero_mul] at hu_mul
        exact lt_irrefl 0 hu_mul
    have hWk_pos : 0 < (wielandtMatrix n ^ k) u last :=
      lt_of_le_of_ne hWk_nonneg fun h0 ↦ by
        rw [← h0, mul_zero] at hu_mul
        exact lt_irrefl 0 hu_mul
    have ih := wielandtMatrix_pow_apply_last_pos_decomp hn k u hWk_pos
    rcases wielandtMatrix_pos_iff.mp hW_pos with ⟨hi0, hu_pen | hu_last⟩ | hsub
    · rcases ih with ⟨hk0, hu_eq⟩ | ⟨a, b, hk_eq⟩
      · omega
      · refine Or.inr ⟨a + 1, b, ?_⟩
        have h1 : (u : ℕ) + 1 = n - 1 := by omega
        calc k + 1 = (n - 1) + a * (n - 1) + b * n + 1 := by omega
          _ = 1 + (a + 1) * (n - 1) + b * n := by ring
          _ = (i : ℕ) + 1 + (a + 1) * (n - 1) + b * n := by rw [hi0, Nat.zero_add]
    · rcases ih with ⟨hk0, _⟩ | ⟨a, b, hk_eq⟩
      · exact Or.inr ⟨0, 0, by omega⟩
      · refine Or.inr ⟨a, b + 1, ?_⟩
        have h1 : (u : ℕ) + 1 = n := by omega
        calc k + 1 = n + a * (n - 1) + b * n + 1 := by omega
          _ = 1 + a * (n - 1) + (b + 1) * n := by ring
          _ = (i : ℕ) + 1 + a * (n - 1) + (b + 1) * n := by rw [hi0, Nat.zero_add]
    · rcases ih with ⟨_, hu_eq⟩ | ⟨a, b, hk_eq⟩
      · have hi_lt : (i : ℕ) < n := i.isLt
        omega
      · exact Or.inr ⟨a, b, by omega⟩

/-- For every `n ≥ 2`, the `(n - 1, n - 1)` entry of `wielandtMatrix n ^ ((n - 1) ^ 2)` is `0`. -/
theorem wielandtMatrix_pow_sq_sub_one_apply_last {n : ℕ} (hn : 2 ≤ n) :
    (wielandtMatrix n ^ ((n - 1) ^ 2)) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hnonneg : 0 ≤ (wielandtMatrix n ^ ((n - 1) ^ 2)) last last :=
    pow_apply_nonneg (wielandtMatrix_nonneg n) ((n - 1) ^ 2) last last
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hnonneg
  rcases wielandtMatrix_pow_apply_last_pos_decomp hn ((n - 1) ^ 2) last hpos with
    ⟨hsq0, _⟩ | ⟨a, b, hdecomp⟩
  · have hpos_sq : 0 < (n - 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  · have hlast_val : (last : ℕ) = n - 1 := rfl
    have hn1 : (n - 1) + 1 = n := by omega
    have heq1 : a * (n - 1) + (b + 1) * n = (n - 1) ^ 2 := by
      calc a * (n - 1) + (b + 1) * n
        _ = n + a * (n - 1) + b * n := by ring
        _ = (last : ℕ) + 1 + a * (n - 1) + b * n := by rw [hlast_val, hn1]
        _ = (n - 1) ^ 2 := hdecomp.symm
    have heq2 : (a + b + 1) * (n - 1) + (b + 1) = (n - 1) ^ 2 := by
      calc (a + b + 1) * (n - 1) + (b + 1)
        _ = a * (n - 1) + (b + 1) * ((n - 1) + 1) := by ring
        _ = a * (n - 1) + (b + 1) * n := by rw [hn1]
        _ = (n - 1) ^ 2 := heq1
    have hdvd_sq : (n - 1) ∣ (n - 1) ^ 2 := ⟨n - 1, sq (n - 1)⟩
    have hdvd_left : (n - 1) ∣ (a + b + 1) * (n - 1) := ⟨a + b + 1, Nat.mul_comm _ _⟩
    have hdvd_b : (n - 1) ∣ (b + 1) :=
      (Nat.dvd_add_right hdvd_left).mp (heq2 ▸ hdvd_sq)
    have hb_ge : n - 1 ≤ b + 1 := Nat.le_of_dvd (by omega) hdvd_b
    have hmul_le : (n - 1) * n ≤ (b + 1) * n := Nat.mul_le_mul_right n hb_ge
    have hsq_lt : (n - 1) ^ 2 < (n - 1) * n := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/-- For every `n ≥ 2`, Wielandt's `n × n` matrix has primitive index at least
`(n - 1) ^ 2 + 1`. -/
theorem wielandtBound_le_primitiveIndex_wielandtMatrix {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) ^ 2 + 1 ≤ (wielandtMatrix n).primitiveIndex := by
  by_contra! hlt
  have hle : (wielandtMatrix n).primitiveIndex ≤ (n - 1) ^ 2 := by omega
  have hpos := (isPrimitive_wielandtMatrix hn).pow_pos_of_primitiveIndex_le hle
    ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
  rw [wielandtMatrix_pow_sq_sub_one_apply_last hn] at hpos
  exact lt_irrefl 0 hpos

/-- The `2 × 2` Wielandt matrix has primitive index equal to `2`. -/
theorem primitiveIndex_wielandtMatrix_two :
    (wielandtMatrix 2).primitiveIndex = 2 := by
  have hlow : 2 ≤ (wielandtMatrix 2).primitiveIndex := by
    simpa using wielandtBound_le_primitiveIndex_wielandtMatrix (n := 2) (by decide)
  have hhigh : (wielandtMatrix 2).primitiveIndex ≤ 2 := by
    refine primitiveIndex_le (by decide) fun i j ↦ ?_
    have hcol0 : 0 < (wielandtMatrix 2 ^ 1) i 0 := by
      revert i
      rw [Fin.forall_fin_two]
      simp
    have hrow0 : 0 < (wielandtMatrix 2 ^ 1) 0 j := by
      revert j
      rw [Fin.forall_fin_two]
      simp
    exact pow_add_apply_pos (wielandtMatrix_nonneg 2) hcol0 hrow0
  exact le_antisymm hhigh hlow

/-- The `2 × 2` real identity matrix is not primitive. -/
theorem not_isPrimitive_one_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsPrimitive := by
  rintro ⟨_, k, _, hk⟩
  have h01 := hk 0 1
  rw [one_pow] at h01
  simp at h01

end Matrix
