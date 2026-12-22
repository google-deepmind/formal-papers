/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.LinearAlgebra.End.JordanChain.Partition

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Jordan Types of Strictly Upper-Triangular Matrices and Borodin's Recursion

This module develops Jordan partitions of nilpotent matrices over a field, the upper-left
bordering decomposition of strictly upper-triangular matrices, the ascending extension subspace
chain governing Young-diagram column transitions, and Borodin's corner recursion for counting
strictly upper-triangular matrices of prescribed Jordan type over a finite field.

## Main definitions

* `Matrix.jordanPartition`: Jordan partition of a nilpotent square matrix `A` over `F`.
* `Matrix.strictUpperEquivProd`: bordering bijection for `(n + 1) × (n + 1)` strictly
  upper-triangular matrices as `(B, v)`.
* `Matrix.jordanExtendSubspace`: ascending chain
  `{v | (B ^ k) *ᵥ v ∈ range (B ^ (k + 1)).mulVecLin}`.
* `Matrix.strictUpperJordanPartitionEquiv`: corner-erasure decomposition of strictly
  upper-triangular `(n + 1) × (n + 1)` matrices with Jordan partition `lam`.
* `Matrix.borodinWeight`, `Matrix.strictUpperJordanPoly`: Borodin corner weights and polynomials
  `P_lam ∈ ℤ[X]`.

## Main results

* `Matrix.jordanPartition_zero`, `Matrix.jordanPartition_conjAct`,
  `Matrix.card_filter_jordanPartition_parts`, `Matrix.colLen_ofPartition_jordanPartition`,
  `Matrix.count_jordanPartition_parts_succ`: rank-difference and invariance formulas.
* `Matrix.card_strictUpperTriangular`: `|R| ^ (n.choose 2)` count of strictly upper-triangular
  matrices.
* `Matrix.monotone_jordanExtendSubspace`, `Matrix.finrank_jordanExtendSubspace`,
  `Matrix.rank_strictUpperEquivProd_symm_pow_succ`,
  `Matrix.jordanPartition_strictUpperEquivProd_symm_eq_iff`: extension subspace and corner rules.
* `Matrix.card_strictUpperTriangular_jordanPartition_eq_eval`,
  `Matrix.sum_strictUpperJordanPoly_eq`: Borodin counting formula over finite fields and
  `∑ lam, P_lam = X ^ (n.choose 2)`.

## References

* Dmitry Fuchs, Alexandre Kirillov, *Jordan types of triangular matrices over a finite field*,
  arXiv:2204.00066 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Jordan partitions of nilpotent matrices -/

section JordanPartition

/-- The **Jordan partition** of a nilpotent square matrix `A` over a field `F`, defined as the
Jordan partition of `A.mulVecLin` transported along `Module.finrank_fin_fun F`. -/
noncomputable def jordanPartition {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) : Nat.Partition n :=
  Equiv.cast (congrArg Nat.Partition (Module.finrank_fin_fun F))
    (Module.End.jordanPartition A.mulVecLin ((Matrix.isNilpotent_mulVecLin_iff A).2 hA))

/-- Definitional formula for `Matrix.jordanPartition`. -/
theorem jordanPartition_def {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) :
    A.jordanPartition hA =
      Equiv.cast (congrArg Nat.Partition (Module.finrank_fin_fun F))
        (Module.End.jordanPartition A.mulVecLin ((Matrix.isNilpotent_mulVecLin_iff A).2 hA)) :=
  rfl

/-- `Matrix.jordanPartition` is independent of the proof that `A` is nilpotent. -/
theorem jordanPartition_proof_irrel {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA₁ hA₂ : IsNilpotent A) :
    A.jordanPartition hA₁ = A.jordanPartition hA₂ := rfl

/-- The parts of `A.jordanPartition hA` equal the parts of
`Module.End.jordanPartition A.mulVecLin`. -/
@[simp]
theorem parts_jordanPartition {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) :
    (A.jordanPartition hA).parts =
      (Module.End.jordanPartition A.mulVecLin
        ((Matrix.isNilpotent_mulVecLin_iff A).2 hA)).parts := by
  rw [jordanPartition_def, TauCeti.parts_equivCast (Module.finrank_fin_fun F)]

/-- The Jordan partition of the zero matrix is the finest partition `(1ⁿ)`. -/
theorem jordanPartition_zero (n : ℕ) (F : Type*) [Field F] :
    (0 : Matrix (Fin n) (Fin n) F).jordanPartition IsNilpotent.zero =
      TauCeti.Nat.Partition.ones n := by
  apply Nat.Partition.ext
  rw [parts_jordanPartition]; simp only [Matrix.mulVecLin_zero]
  rw [Module.End.jordanPartition_zero, Module.finrank_fin_fun]

private theorem parts_jordanPartition_eq_of_eq {n : ℕ} {F : Type*} [Field F]
    {f g : Module.End F (Fin n → F)} (hfg : f = g) (hf : IsNilpotent f) (hg : IsNilpotent g) :
    (Module.End.jordanPartition f hf).parts = (Module.End.jordanPartition g hg).parts := by
  subst hfg; rfl

/-- Conjugation by an invertible matrix preserves the Jordan partition of a nilpotent matrix. -/
theorem jordanPartition_conjAct {n : ℕ} {F : Type*} [Field F]
    (g : ConjAct (GL (Fin n) F)) (A : Matrix (Fin n) (Fin n) F)
    (hg : IsNilpotent (g • A)) (hA : IsNilpotent A) :
    (g • A).jordanPartition hg = A.jordanPartition hA := by
  obtain ⟨e, he⟩ := Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj.1
    (⟨g, rfl⟩ : g • A ∈ MulAction.orbit (ConjAct (GL (Fin n) F)) A)
  have he' : e.conj A.mulVecLin = (g • A).mulVecLin := he
  have hnil : IsNilpotent (e.conj A.mulVecLin) :=
    he' ▸ (Matrix.isNilpotent_mulVecLin_iff (g • A)).2 hg
  apply Nat.Partition.ext
  rw [parts_jordanPartition, parts_jordanPartition,
    ← parts_jordanPartition_eq_of_eq he' hnil ((Matrix.isNilpotent_mulVecLin_iff (g • A)).2 hg)]
  exact congrArg Nat.Partition.parts (Module.End.jordanPartition_conj A.mulVecLin e hnil)

private theorem finrank_range_pow_add_finrank_ker_pow {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (m : ℕ) :
    (A ^ m).rank + Module.finrank F (LinearMap.ker ((A ^ m).mulVecLin)) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker ((A ^ m).mulVecLin)
  rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at h
  exact h

/-- The number of parts of `A.jordanPartition hA` strictly greater than `k` equals
`finrank (ker (A ^ (k + 1)).mulVecLin) - finrank (ker (A ^ k).mulVecLin)`. -/
theorem card_filter_jordanPartition_parts_eq_finrank_ker {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    ((A.jordanPartition hA).parts.filter (k < ·)).card =
      Module.finrank F (LinearMap.ker ((A ^ (k + 1)).mulVecLin)) -
        Module.finrank F (LinearMap.ker ((A ^ k).mulVecLin)) := by
  rw [parts_jordanPartition, Module.End.card_filter_jordanPartition_parts,
    ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow]

/-- The number of parts of `A.jordanPartition hA` strictly greater than `k` equals
`(A ^ k).rank - (A ^ (k + 1)).rank`. -/
theorem card_filter_jordanPartition_parts {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    ((A.jordanPartition hA).parts.filter (k < ·)).card = (A ^ k).rank - (A ^ (k + 1)).rank := by
  rw [card_filter_jordanPartition_parts_eq_finrank_ker]
  have h1 := finrank_range_pow_add_finrank_ker_pow A k
  have h2 := finrank_range_pow_add_finrank_ker_pow A (k + 1)
  have hle : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  omega

/-- Column `k` of the Young diagram of `A.jordanPartition hA` has length
`(A ^ k).rank - (A ^ (k + 1)).rank`. -/
theorem colLen_ofPartition_jordanPartition {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    (YoungDiagram.ofPartition (A.jordanPartition hA)).colLen k =
      (A ^ k).rank - (A ^ (k + 1)).rank := by
  rw [YoungDiagram.colLen_ofPartition, card_filter_jordanPartition_parts]

/-- The multiplicity of `k + 1` in `A.jordanPartition hA` is the second difference of the ranks
of powers of `A`. -/
theorem count_jordanPartition_parts_succ {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    (A.jordanPartition hA).parts.count (k + 1) =
      ((A ^ k).rank - (A ^ (k + 1)).rank) - ((A ^ (k + 1)).rank - (A ^ (k + 2)).rank) := by
  rw [parts_jordanPartition, Module.End.count_jordanPartition_parts_succ,
    ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow, ← Matrix.mulVecLin_pow]
  have h0 := finrank_range_pow_add_finrank_ker_pow A k
  have h1 := finrank_range_pow_add_finrank_ker_pow A (k + 1)
  have h2 := finrank_range_pow_add_finrank_ker_pow A (k + 2)
  have hle01 : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  have hle12 : (A ^ (k + 2)).rank ≤ (A ^ (k + 1)).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  omega

private theorem rank_pos_of_ne_zero {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (hA : A ≠ 0) : 0 < A.rank := by
  by_contra h0
  have hrank : A.rank = 0 := Nat.eq_zero_of_not_pos h0
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hrank
  exact hA (Matrix.ext fun i j ↦ by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using
      congrFun (LinearMap.congr_fun hrank (Pi.single j 1)) i)

/-- The Jordan partition of the `n × n` superdiagonal shift matrix is `(n)`. -/
theorem jordanPartition_superdiagonalShift (n : ℕ) (F : Type*) [Field F] :
    (TauCeti.superdiagonalShift (A := F) n).jordanPartition
        (TauCeti.isNilpotent_superdiagonalShift (A := F) n) =
      Nat.Partition.indiscrete n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · set A := TauCeti.superdiagonalShift (A := F) n
    have hA : IsNilpotent A := TauCeti.isNilpotent_superdiagonalShift (A := F) n
    have hpow0 : A ^ n = 0 := TauCeti.superdiagonalShift_pow_self n
    have hpow_ne : A ^ (n - 1) ≠ 0 :=
      TauCeti.superdiagonalShift_pow_ne_zero (Nat.sub_lt hn Nat.zero_lt_one)
    have hcard : ((A.jordanPartition hA).parts.filter (n - 1 < ·)).card ≠ 0 := by
      rw [card_filter_jordanPartition_parts, show n - 1 + 1 = n by omega, hpow0, Matrix.rank_zero,
        Nat.sub_zero]
      exact (rank_pos_of_ne_zero hpow_ne).ne'
    have hne_empty : ((A.jordanPartition hA).parts.filter (n - 1 < ·)) ≠ 0 :=
      fun h ↦ hcard (by rw [h, Multiset.card_zero])
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne_empty
    obtain ⟨hm1, hm2⟩ := Multiset.mem_filter.mp hm
    have hm_le : m ≤ n := Nat.Partition.le_of_mem_parts hm1
    have hm_eq : m = n := by omega
    subst m
    have htail : (A.jordanPartition hA).parts.erase n = 0 := by
      have hsum : (n ::ₘ (A.jordanPartition hA).parts.erase n).sum = n := by
        rw [Multiset.cons_erase hm1, (A.jordanPartition hA).parts_sum]
      rw [Multiset.sum_cons] at hsum
      have hsum0 : ((A.jordanPartition hA).parts.erase n).sum = 0 := by omega
      exact Multiset.eq_zero_of_forall_notMem fun x hx ↦
        ((A.jordanPartition hA).parts_pos (Multiset.erase_subset _ _ hx)).ne'
          (Multiset.sum_eq_zero_iff.mp hsum0 _ hx)
    apply Nat.Partition.ext
    rw [Nat.Partition.indiscrete_parts hn.ne', ← Multiset.cons_erase hm1, htail]; rfl

/-- The `3 × 3` single-entry matrix `Matrix.single 0 1 1` has Jordan partition `(2, 1)`. -/
theorem jordanPartition_single_zero_one_fin_three (F : Type*) [Field F] :
    (Matrix.single (0 : Fin 3) 1 (1 : F)).jordanPartition
        (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦
          strictBlockTriangular_single (b := id) (by decide : (0 : Fin 3) < 1) (1 : F) h) =
      TauCeti.Nat.Partition.singletonSecondRow 1 := by
  let A : Matrix (Fin 3) (Fin 3) F := Matrix.single 0 1 1
  have hA_ne : A ≠ 0 := fun hz ↦ by
    have h01 := congrFun (congrFun hz 0) 1; simp [A] at h01
  have hA2 : A ^ 2 = 0 := by
    ext i j; rw [pow_two, Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by fin_cases l <;> simp [A, Matrix.single_apply]
  have hA_pow (m : ℕ) (hm : 2 ≤ m) : A ^ m = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [pow_add, hA2, Matrix.mul_zero]
  have hrankA : A.rank = 1 := by
    refine le_antisymm ?_ (rank_pos_of_ne_zero hA_ne)
    have hsupp : Function.support A.row ⊆ ({0} : Finset (Fin 3)) := fun i hi ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne; exact hi (funext fun j ↦ by simp [A, Ne.symm hne])
    simpa using Matrix.rank_le_card_of_support_subset A {0} hsupp
  apply Nat.Partition.ext; apply Nat.Partition.parts_eq_iff_count_succ.mpr; intro k
  rw [count_jordanPartition_parts_succ, TauCeti.Nat.Partition.singletonSecondRow_parts]
  change (A ^ k).rank - (A ^ (k + 1)).rank - ((A ^ (k + 1)).rank - (A ^ (k + 2)).rank) =
    Multiset.count (k + 1) {2, 1}
  rcases k with _ | _ | k
  · simp [hrankA, hA2]
  · simp [hrankA, hA2, hA_pow 3 (by decide)]
  · rw [hA_pow (k + 2) (by omega), hA_pow (k + 3) (by omega), hA_pow (k + 4) (by omega)]; simp

/-- On `3 × 3` matrices over any field `F`, `Matrix.single 0 1 1` and
`TauCeti.superdiagonalShift (A := F) 3` have distinct Jordan partitions. -/
theorem jordanPartition_single_zero_one_fin_three_ne_superdiagonalShift (F : Type*) [Field F] :
    (Matrix.single (0 : Fin 3) 1 (1 : F)).jordanPartition
        (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦
          strictBlockTriangular_single (b := id) (by decide : (0 : Fin 3) < 1) (1 : F) h) ≠
      (TauCeti.superdiagonalShift (A := F) 3).jordanPartition
        (TauCeti.isNilpotent_superdiagonalShift (A := F) 3) := by
  rw [jordanPartition_single_zero_one_fin_three, jordanPartition_superdiagonalShift]
  intro heq
  have hcount := congrArg (fun p : Nat.Partition 3 ↦ p.parts.count 3) heq
  simp [TauCeti.Nat.Partition.singletonSecondRow_parts, Nat.Partition.indiscrete_parts] at hcount

/-- Separation witness on `3 × 3` strictly upper-triangular matrices over any field. -/
theorem exists_isStrictlyUpperTriangular_fin_three_jordanPartition_ne (F : Type*) [Field F] :
    ∃ (A B : Matrix (Fin 3) (Fin 3) F)
      (hA : A.IsStrictlyUpperTriangular) (hB : B.IsStrictlyUpperTriangular),
      A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) ≠
        B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) :=
  ⟨Matrix.single 0 1 1, TauCeti.superdiagonalShift (A := F) 3,
    strictBlockTriangular_single (b := id) (by decide : (0 : Fin 3) < 1) 1,
    isStrictlyUpperTriangular_superdiagonalShift F 3,
    jordanPartition_single_zero_one_fin_three_ne_superdiagonalShift F⟩

end JordanPartition

/-! ### Upper-left bordering decomposition and extension subspace chain -/

section BorderingAndSubspace

private theorem ext_fin_succ_matrix {n : ℕ} {R : Type*} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hcc : ∀ i j : Fin n, M i.castSucc j.castSucc = N i.castSucc j.castSucc)
    (hcl : ∀ i : Fin n, M i.castSucc (Fin.last n) = N i.castSucc (Fin.last n))
    (hl : ∀ j : Fin (n + 1), M (Fin.last n) j = N (Fin.last n) j) : M = N := by
  ext i j
  induction i using Fin.lastCases with
  | last => exact hl j
  | cast i => induction j using Fin.lastCases with | last => exact hcl i | cast j => exact hcc i j

/-- Upper-left bordering equivalence identifying `(n + 1) × (n + 1)` strictly upper-triangular
matrices with pairs `(B, v)` of an `n × n` strictly upper-triangular matrix `B` and
`v : Fin n → R`. -/
def strictUpperEquivProd (n : ℕ) (R : Type*) [Zero R] :
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R // A.IsStrictlyUpperTriangular} ≃
      {B : Matrix (Fin n) (Fin n) R // B.IsStrictlyUpperTriangular} × (Fin n → R) where
  toFun A :=
    (⟨A.val.submatrix Fin.castSucc Fin.castSucc,
        A.property.submatrix_of_strictMono Fin.strictMono_castSucc⟩,
      fun i ↦ A.val i.castSucc (Fin.last n))
  invFun Bv :=
    ⟨Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (Bv.1.val i) (Bv.2 i)) 0), by
      intro i j hij
      induction i using Fin.lastCases with
      | last => simp
      | cast i => induction j using Fin.lastCases with
        | last => exact absurd (Fin.castSucc_lt_last i) (not_lt.mpr hij)
        | cast j => simpa using Bv.1.property (Fin.castSucc_le_castSucc_iff.mp hij)⟩
  left_inv A := by
    refine Subtype.ext (ext_fin_succ_matrix (fun _ _ ↦ by simp) (fun _ ↦ by simp) fun j ↦ ?_)
    simp only [Matrix.of_apply, Fin.snoc_last, Pi.zero_apply]
    exact (A.property (Fin.le_last j)).symm
  right_inv _ := Prod.ext (Subtype.ext (Matrix.ext fun _ _ ↦ by simp)) (funext fun _ ↦ by simp)

/-- Explicit description of `Matrix.strictUpperEquivProd`. -/
theorem strictUpperEquivProd_apply {n : ℕ} {R : Type*} [Zero R]
    (A : {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R // A.IsStrictlyUpperTriangular}) :
    strictUpperEquivProd n R A =
      (⟨A.val.submatrix Fin.castSucc Fin.castSucc,
          A.property.submatrix_of_strictMono Fin.strictMono_castSucc⟩,
        fun i ↦ A.val i.castSucc (Fin.last n)) := rfl

@[simp]
theorem strictUpperEquivProd_apply_fst_coe {n : ℕ} {R : Type*} [Zero R]
    (A : {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R // A.IsStrictlyUpperTriangular}) :
    ((strictUpperEquivProd n R A).1 : Matrix (Fin n) (Fin n) R) =
      A.val.submatrix Fin.castSucc Fin.castSucc := rfl

@[simp]
theorem strictUpperEquivProd_apply_snd {n : ℕ} {R : Type*} [Zero R]
    (A : {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R // A.IsStrictlyUpperTriangular}) :
    (strictUpperEquivProd n R A).2 = fun i ↦ A.val i.castSucc (Fin.last n) := rfl

@[simp]
theorem strictUpperEquivProd_symm_apply_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R]
    (B : {B : Matrix (Fin n) (Fin n) R // B.IsStrictlyUpperTriangular}) (v : Fin n → R)
    (i j : Fin n) :
    ((strictUpperEquivProd n R).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      i.castSucc j.castSucc = B.val i j := by simp [strictUpperEquivProd]

@[simp]
theorem strictUpperEquivProd_symm_apply_castSucc_last {n : ℕ} {R : Type*} [Zero R]
    (B : {B : Matrix (Fin n) (Fin n) R // B.IsStrictlyUpperTriangular}) (v : Fin n → R)
    (i : Fin n) :
    ((strictUpperEquivProd n R).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      i.castSucc (Fin.last n) = v i := by simp [strictUpperEquivProd]

@[simp]
theorem strictUpperEquivProd_symm_apply_last {n : ℕ} {R : Type*} [Zero R]
    (B : {B : Matrix (Fin n) (Fin n) R // B.IsStrictlyUpperTriangular}) (v : Fin n → R)
    (j : Fin (n + 1)) :
    ((strictUpperEquivProd n R).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      (Fin.last n) j = 0 := by simp [strictUpperEquivProd]

/-- The number of strictly upper-triangular `n × n` matrices over `R` is `|R| ^ (n.choose 2)`. -/
theorem card_strictUpperTriangular (n : ℕ) (R : Type*) [Zero R] [Fintype R]
    [Fintype {A : Matrix (Fin n) (Fin n) R // A.IsStrictlyUpperTriangular}] :
    Fintype.card {A : Matrix (Fin n) (Fin n) R // A.IsStrictlyUpperTriangular} =
      (Fintype.card R) ^ (n.choose 2) := by
  classical
  have key :
      ∀ m : ℕ, ∀ [Fintype {A : Matrix (Fin m) (Fin m) R // A.IsStrictlyUpperTriangular}],
        Fintype.card {A : Matrix (Fin m) (Fin m) R // A.IsStrictlyUpperTriangular} =
          (Fintype.card R) ^ (m.choose 2) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : Fintype.card {A : Matrix (Fin 0) (Fin 0) R // A.IsStrictlyUpperTriangular} = 1 :=
        Fintype.card_eq_one_iff.mpr
          ⟨⟨0, StrictBlockTriangular.zero⟩, fun A ↦ Subtype.ext (Matrix.ext fun i ↦ i.elim0)⟩
      rw [h1]; simp
    | succ m ih =>
      intro _
      rw [Fintype.card_congr (strictUpperEquivProd m R), Fintype.card_prod, ih,
        Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]
  exact key n

/-- The `k`-th **extension subspace** `{v | (B ^ k) *ᵥ v ∈ range (B ^ (k + 1)).mulVecLin}`. -/
def jordanExtendSubspace {n : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) (k : ℕ) : Submodule F (Fin n → F) :=
  Submodule.comap (B ^ k).mulVecLin (LinearMap.range ((B ^ (k + 1)).mulVecLin))

/-- Definitional formula for `Matrix.jordanExtendSubspace`. -/
theorem jordanExtendSubspace_def {n : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    jordanExtendSubspace B k =
      Submodule.comap (B ^ k).mulVecLin (LinearMap.range ((B ^ (k + 1)).mulVecLin)) := rfl

/-- Membership in `Matrix.jordanExtendSubspace B k`. -/
@[simp, grind =]
theorem mem_jordanExtendSubspace {n : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) (k : ℕ) (v : Fin n → F) :
    v ∈ jordanExtendSubspace B k ↔
      (B ^ k) *ᵥ v ∈ LinearMap.range ((B ^ (k + 1)).mulVecLin) := Iff.rfl

/-- The extension subspaces `jordanExtendSubspace B k` form an ascending chain in `k`. -/
theorem monotone_jordanExtendSubspace {n : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) : Monotone (jordanExtendSubspace B) := by
  refine monotone_nat_of_le_succ fun k v hv ↦ ?_
  rw [mem_jordanExtendSubspace] at hv ⊢
  obtain ⟨y, hy⟩ := hv; refine ⟨y, ?_⟩
  simp only [Matrix.mulVecLin_apply] at hy ⊢
  rw [pow_succ' B (k + 1), ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_mulVec, ← pow_succ' B k]

/-- Once `B ^ k = 0`, the `k`-th extension subspace is `⊤`. -/
theorem jordanExtendSubspace_eq_top_of_pow_eq_zero {n : ℕ} {F : Type*} [Field F]
    {B : Matrix (Fin n) (Fin n) F} {k : ℕ} (hk : B ^ k = 0) :
    jordanExtendSubspace B k = ⊤ := by ext v; simp [hk]

/-- The dimension of `jordanExtendSubspace B k` is `n - ((B ^ k).rank - (B ^ (k + 1)).rank)`. -/
theorem finrank_jordanExtendSubspace {n : ℕ} {F : Type*} [Field F]
    (B : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    Module.finrank F (jordanExtendSubspace B k) = n - ((B ^ k).rank - (B ^ (k + 1)).rank) := by
  set W := jordanExtendSubspace B k
  set S := LinearMap.range ((B ^ (k + 1)).mulVecLin)
  let φ : W →ₗ[F] S :=
    LinearMap.codRestrict S ((B ^ k).mulVecLin.comp W.subtype) fun ⟨_, hv⟩ ↦ hv
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, x, hx⟩
    have hx' : (B ^ k) *ᵥ (B *ᵥ x) = y := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
      simpa only [Matrix.mulVecLin_apply] using hx
    exact ⟨⟨B *ᵥ x, by rw [mem_jordanExtendSubspace, hx']; exact ⟨x, hx⟩⟩, Subtype.ext hx'⟩
  have hker_eq : LinearMap.ker φ ≃ₗ[F] LinearMap.ker ((B ^ k).mulVecLin) :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [LinearMap.mem_ker]; exact congrArg Subtype.val (LinearMap.mem_ker.1 x.property)⟩
      invFun := fun x ↦ ⟨⟨x.val, by
        rw [mem_jordanExtendSubspace, show (B ^ k) *ᵥ x.val = 0 from LinearMap.mem_ker.1 x.property]
        exact Submodule.zero_mem _⟩, by
        rw [LinearMap.mem_ker]; exact Subtype.ext (LinearMap.mem_ker.1 x.property)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hφ_surj, finrank_top, hker_eq.finrank_eq] at hrank_null
  have hB := finrank_range_pow_add_finrank_ker_pow B k
  have hS : Module.finrank F S = (B ^ (k + 1)).rank := Matrix.finrank_range_mulVecLin _
  have hle : (B ^ (k + 1)).rank ≤ (B ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  have hle_n : (B ^ k).rank ≤ n := Matrix.rank_le_width (B ^ k)
  omega

private theorem strictUpperEquivProd_symm_pow_succ_entries {n : ℕ} {R : Type*} [Semiring R]
    (B : {B : Matrix (Fin n) (Fin n) R // B.IsStrictlyUpperTriangular}) (v : Fin n → R)
    (k : ℕ) :
    let A := ((strictUpperEquivProd n R).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (∀ i j : Fin n, (A ^ (k + 1)) i.castSucc j.castSucc = (B.val ^ (k + 1)) i j) ∧
      (∀ i : Fin n, (A ^ (k + 1)) i.castSucc (Fin.last n) = ((B.val ^ k) *ᵥ v) i) ∧
      (∀ j : Fin (n + 1), (A ^ (k + 1)) (Fin.last n) j = 0) := by
  intro A
  induction k with
  | zero => refine ⟨fun _ _ ↦ by simp [A], fun _ ↦ by simp [A], fun _ ↦ by simp [A]⟩
  | succ k ih =>
    obtain ⟨ih_cc, ih_cl, ih_l⟩ := ih
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [pow_succ' A (k + 1), Matrix.mul_apply, Fin.sum_univ_castSucc,
        pow_succ' B.val (k + 1), Matrix.mul_apply]
      have hsum :
          ∑ x : Fin n, A i.castSucc x.castSucc * (A ^ (k + 1)) x.castSucc j.castSucc =
            ∑ x : Fin n, B.val i x * (B.val ^ (k + 1)) x j :=
        Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [A]; rw [strictUpperEquivProd_symm_apply_castSucc_castSucc, ih_cc]
      rw [hsum]; dsimp only [A]
      rw [strictUpperEquivProd_symm_apply_castSucc_last, ih_l, mul_zero, add_zero]
    · rw [pow_succ' A (k + 1), Matrix.mul_apply, Fin.sum_univ_castSucc,
        pow_succ' B.val k, ← Matrix.mulVec_mulVec]
      have hsum :
          ∑ x : Fin n, A i.castSucc x.castSucc * (A ^ (k + 1)) x.castSucc (Fin.last n) =
            (B.val *ᵥ ((B.val ^ k) *ᵥ v)) i := by
        rw [Matrix.mulVec]; exact Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [A]; rw [strictUpperEquivProd_symm_apply_castSucc_castSucc, ih_cl]
      rw [hsum]; dsimp only [A]
      rw [strictUpperEquivProd_symm_apply_castSucc_last, ih_l, mul_zero, add_zero]
    · rw [pow_succ' A (k + 1), Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by
        dsimp only [A]; rw [strictUpperEquivProd_symm_apply_last, zero_mul]

private def snocZeroLin (n : ℕ) (F : Type*) [Semiring F] :
    (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun u := Fin.snoc u 0
  map_add' _ _ := by ext i; induction i using Fin.lastCases <;> simp
  map_smul' _ _ := by ext i; induction i using Fin.lastCases <;> simp

private theorem snocZeroLin_injective (n : ℕ) (F : Type*) [Semiring F] :
    Function.Injective (snocZeroLin n F) := fun _ _ h ↦ by
  simpa [snocZeroLin] using congrArg Fin.init h

/-- **Rank transition under upper-left bordering.** For
`A = (strictUpperEquivProd n F).symm (B, v)`, `rank (A ^ (k + 1))` equals `rank (B ^ (k + 1))` if
`v ∈ jordanExtendSubspace B.1 k`, and `rank (B ^ (k + 1)) + 1` otherwise. -/
theorem rank_strictUpperEquivProd_symm_pow_succ {n : ℕ} {F : Type*} [Field F]
    (B : {B : Matrix (Fin n) (Fin n) F // B.IsStrictlyUpperTriangular}) (v : Fin n → F)
    (k : ℕ) [Decidable (v ∈ jordanExtendSubspace B.val k)] :
    (((strictUpperEquivProd n F).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ^
        (k + 1)).rank =
      (B.val ^ (k + 1)).rank + if v ∈ jordanExtendSubspace B.val k then 0 else 1 := by
  set A := ((strictUpperEquivProd n F).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
  obtain ⟨hcc, hcl, hl⟩ := strictUpperEquivProd_symm_pow_succ_entries B v k
  have hmulVec (w : Fin (n + 1) → F) :
      (A ^ (k + 1)) *ᵥ w =
        snocZeroLin n F
          ((B.val ^ (k + 1)) *ᵥ Fin.init w + w (Fin.last n) • ((B.val ^ k) *ᵥ v)) := by
    ext i
    induction i using Fin.lastCases with
    | last =>
      simp only [snocZeroLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Matrix.mulVec,
        dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hl j, zero_mul]
    | cast i =>
      simp only [snocZeroLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hsum :
          ∑ j : Fin n, (A ^ (k + 1)) i.castSucc j.castSucc * w j.castSucc =
            ∑ j : Fin n, (B.val ^ (k + 1)) i j * Fin.init w j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcc i j, Fin.init_def]
      rw [hsum, hcl i, mul_comm (w (Fin.last n))]; rfl
  have hrange :
      LinearMap.range ((A ^ (k + 1)).mulVecLin) =
        Submodule.map (snocZeroLin n F)
          (LinearMap.range ((B.val ^ (k + 1)).mulVecLin) ⊔ F ∙ ((B.val ^ k) *ᵥ v)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨_, Submodule.add_mem _ (Submodule.mem_sup_left ⟨Fin.init w, rfl⟩)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨w (Fin.last n), rfl⟩)),
        (hmulVec w).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y₁, ⟨u, rfl⟩, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      exact ⟨Fin.snoc u c, by
        simpa only [Matrix.mulVecLin_apply, Fin.init_snoc, Fin.snoc_last, map_add, map_smul] using
          hmulVec (Fin.snoc u c)⟩
  have hfin :
      (A ^ (k + 1)).rank =
        Module.finrank F
          ↥(LinearMap.range ((B.val ^ (k + 1)).mulVecLin) ⊔ F ∙ ((B.val ^ k) *ᵥ v)) := by
    rw [← Matrix.finrank_range_mulVecLin, hrange]
    exact (Submodule.equivMapOfInjective (snocZeroLin n F)
      (snocZeroLin_injective n F) _).finrank_eq.symm
  rw [hfin]
  by_cases hv : v ∈ jordanExtendSubspace B.val k
  · have hsup :
        LinearMap.range ((B.val ^ (k + 1)).mulVecLin) ⊔ F ∙ ((B.val ^ k) *ᵥ v) =
          LinearMap.range ((B.val ^ (k + 1)).mulVecLin) :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((mem_jordanExtendSubspace B.val k v).mp hv))
    rw [hsup, ite_eq_left hv, add_zero, Matrix.finrank_range_mulVecLin]
  · have hv' : (B.val ^ k) *ᵥ v ∉ LinearMap.range ((B.val ^ (k + 1)).mulVecLin) := by
      simpa [mem_jordanExtendSubspace] using hv
    rw [Submodule.finrank_sup_span_singleton hv', ite_eq_right hv, Matrix.finrank_range_mulVecLin]

/-- **Power-rank transition across the jump index `r`.** -/
theorem rank_strictUpperEquivProd_symm_pow_of_min {n : ℕ} {F : Type*} [Field F]
    (B : {B : Matrix (Fin n) (Fin n) F // B.IsStrictlyUpperTriangular}) (v : Fin n → F)
    {r : ℕ} (hr : v ∈ jordanExtendSubspace B.val r)
    (hr_min : 0 < r → v ∉ jordanExtendSubspace B.val (r - 1)) (k : ℕ) :
    (((strictUpperEquivProd n F).symm (B, v) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ^ k).rank =
      (B.val ^ k).rank + if k ≤ r then 1 else 0 := by
  classical
  cases k with
  | zero => simp [Matrix.rank_one]
  | succ k =>
    rw [rank_strictUpperEquivProd_symm_pow_succ]
    by_cases hkr : k + 1 ≤ r
    · have hnot : v ∉ jordanExtendSubspace B.val k := fun hmem ↦
        hr_min (by omega) (monotone_jordanExtendSubspace B.val (by omega) hmem)
      simp [hkr, hnot]
    · have hmem : v ∈ jordanExtendSubspace B.val k :=
        monotone_jordanExtendSubspace B.val (by omega) hr
      simp [hkr, hmem]

/-- **Column-length update under upper-left bordering.** -/
theorem colLen_ofPartition_jordanPartition_strictUpperEquivProd_symm {n : ℕ} {F : Type*} [Field F]
    (B : {B : Matrix (Fin n) (Fin n) F // B.IsStrictlyUpperTriangular}) (v : Fin n → F)
    {r : ℕ} (hr : v ∈ jordanExtendSubspace B.val r)
    (hr_min : 0 < r → v ∉ jordanExtendSubspace B.val (r - 1)) (k : ℕ) :
    (YoungDiagram.ofPartition
        (((strictUpperEquivProd n F).symm (B, v) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F).jordanPartition
          (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦
            ((strictUpperEquivProd n F).symm (B, v)).property h))).colLen k =
      (YoungDiagram.ofPartition
        (B.val.jordanPartition
          (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ B.property h))).colLen k +
        if k = r then 1 else 0 := by
  rw [colLen_ofPartition_jordanPartition, colLen_ofPartition_jordanPartition,
    rank_strictUpperEquivProd_symm_pow_of_min B v hr hr_min k,
    rank_strictUpperEquivProd_symm_pow_of_min B v hr hr_min (k + 1)]
  have hle : (B.val ^ (k + 1)).rank ≤ (B.val ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  split_ifs <;> omega

private theorem youngDiagram_ext_colLen {μ ν : YoungDiagram}
    (h : ∀ k, μ.colLen k = ν.colLen k) : μ = ν := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, h j]

/-- **Corner-erasure transition equivalence (fixed corner).** -/
theorem jordanPartition_strictUpperEquivProd_symm_eq_iff {n : ℕ} {F : Type*} [Field F]
    {lam : (n + 1).Partition} {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (B : {B : Matrix (Fin n) (Fin n) F // B.IsStrictlyUpperTriangular}) (v : Fin n → F)
    (hc_mem : v ∈ jordanExtendSubspace B.val c.2)
    (hc_min : 0 < c.2 → v ∉ jordanExtendSubspace B.val (c.2 - 1)) :
    ((strictUpperEquivProd n F).symm (B, v) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F).jordanPartition
        (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦
          ((strictUpperEquivProd n F).symm (B, v)).property h) = lam ↔
      B.val.jordanPartition
          (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ B.property h) =
        ((YoungDiagram.ofPartition lam).erase c).toPartition (n := n) (by
          have h := hc.card_erase; rw [YoungDiagram.card_ofPartition] at h; omega) := by
  have hpos : 0 < (YoungDiagram.ofPartition lam).colLen c.2 :=
    Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hc.mem)
  have hcol := colLen_ofPartition_jordanPartition_strictUpperEquivProd_symm B v hc_mem hc_min
  constructor
  · intro hA
    apply YoungDiagram.ofPartition_injective; rw [YoungDiagram.ofPartition_toPartition]
    refine youngDiagram_ext_colLen fun k ↦ ?_
    have hk := hcol k; rw [hA] at hk; rw [hc.colLen_erase]
    by_cases hkc : k = c.2
    · subst hkc; simp only [↓reduceIte] at hk ⊢; omega
    · simp only [hkc, Ne.symm hkc, ↓reduceIte] at hk ⊢; omega
  · intro hB
    apply YoungDiagram.ofPartition_injective
    refine youngDiagram_ext_colLen fun k ↦ ?_
    have hk := hcol k; rw [hB, YoungDiagram.ofPartition_toPartition, hc.colLen_erase] at hk; rw [hk]
    by_cases hkc : k = c.2
    · subst hkc; simp only [↓reduceIte]; omega
    · simp only [hkc, Ne.symm hkc, ↓reduceIte, add_zero]

/-- **Existence and uniqueness of the transition corner.** -/
theorem existsUnique_corner_of_jordanPartition_strictUpperEquivProd_symm_eq {n : ℕ} {F : Type*}
    [Field F] {lam : (n + 1).Partition}
    (A : {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F // A.IsStrictlyUpperTriangular})
    (hA : A.val.jordanPartition
      (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ A.property h) = lam) :
    ∃! c : ℕ × ℕ, c ∈ (YoungDiagram.ofPartition lam).corners ∧
      let Bv := strictUpperEquivProd n F A
      (Bv.2 ∈ jordanExtendSubspace Bv.1.val c.2 ∧
        (0 < c.2 → Bv.2 ∉ jordanExtendSubspace Bv.1.val (c.2 - 1))) ∧
      (∀ hc : (YoungDiagram.ofPartition lam).IsCorner c,
        Bv.1.val.jordanPartition
            (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ Bv.1.property h) =
          ((YoungDiagram.ofPartition lam).erase c).toPartition (n := n) (by
            have h := hc.card_erase; rw [YoungDiagram.card_ofPartition] at h; omega)) := by
  classical
  set B := (strictUpperEquivProd n F A).1
  set v := (strictUpperEquivProd n F A).2
  have hBn : B.val ^ n = 0 := by
    simpa [Fintype.card_fin] using
      pow_card_eq_zero_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ B.property h
  have hex : ∃ k, v ∈ jordanExtendSubspace B.val k :=
    ⟨n, by rw [jordanExtendSubspace_eq_top_of_pow_eq_zero hBn]; trivial⟩
  set r := Nat.find hex
  have hr : v ∈ jordanExtendSubspace B.val r := Nat.find_spec hex
  have hr_min : 0 < r → v ∉ jordanExtendSubspace B.val (r - 1) := fun hpos ↦
    Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
  have hsymm : (strictUpperEquivProd n F).symm (B, v) = A :=
    (strictUpperEquivProd n F).symm_apply_apply A
  have hcol := colLen_ofPartition_jordanPartition_strictUpperEquivProd_symm B v hr hr_min
  have hA_eq :
      ((strictUpperEquivProd n F).symm (B, v) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F).jordanPartition
          (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦
            ((strictUpperEquivProd n F).symm (B, v)).property h) = lam := by
    simpa [hsymm] using hA
  set DB := YoungDiagram.ofPartition
    (B.val.jordanPartition
      (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ B.property h))
  set c : ℕ × ℕ := (DB.colLen r, r)
  have hc_corner : (YoungDiagram.ofPartition lam).IsCorner c := by
    rw [YoungDiagram.isCorner_def]
    refine ⟨?_, ?_, ?_⟩ <;> rw [YoungDiagram.mem_iff_lt_colLen]
    · have := hcol r; rw [hA_eq, ite_eq_left rfl] at this; omega
    · have hsucc := hcol (r + 1); rw [hA_eq, ite_eq_right (by omega)] at hsucc
      have hanti : DB.colLen (r + 1) ≤ DB.colLen r := DB.colLen_anti r (r + 1) (Nat.le_succ r)
      dsimp [c]; omega
    · have := hcol r; rw [hA_eq, ite_eq_left rfl] at this; dsimp [c]; omega
  refine ⟨c, ⟨YoungDiagram.mem_corners.mpr hc_corner, ⟨hr, hr_min⟩, fun _ ↦
    (jordanPartition_strictUpperEquivProd_symm_eq_iff hc_corner B v hr hr_min).mp hA_eq⟩, ?_⟩
  rintro c' ⟨hc'_mem, ⟨hc'_r, hc'_min⟩, -⟩
  have hc'_col : c'.2 = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hr_min (by omega) (monotone_jordanExtendSubspace B.val (by omega) hc'_r)
    · exact hc'_min (by omega) (monotone_jordanExtendSubspace B.val (by omega) hr)
  have h1 := (YoungDiagram.mem_corners.mp hc'_mem).colLen_eq_fst_add_one
  have h2 := hc_corner.colLen_eq_fst_add_one
  rw [hc'_col] at h1; rw [show c.2 = r from rfl] at h2
  exact Prod.ext (by omega) hc'_col

private theorem strictUpperJordanPartitionSigma_ext {n : ℕ} {F : Type*} [Field F]
    {lam : (n + 1).Partition}
    {c₁ c₂ : (YoungDiagram.ofPartition lam).corners} (hc : c₁ = c₂)
    {B₁ : {B : Matrix (Fin n) (Fin n) F //
      ∃ hB : B.IsStrictlyUpperTriangular,
        B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
          ((YoungDiagram.ofPartition lam).erase c₁.val).toPartition (n := n) (by
            have h := (YoungDiagram.mem_corners.mp c₁.property).card_erase
            rw [YoungDiagram.card_ofPartition] at h; omega)}}
    {B₂ : {B : Matrix (Fin n) (Fin n) F //
      ∃ hB : B.IsStrictlyUpperTriangular,
        B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
          ((YoungDiagram.ofPartition lam).erase c₂.val).toPartition (n := n) (by
            have h := (YoungDiagram.mem_corners.mp c₂.property).card_erase
            rw [YoungDiagram.card_ofPartition] at h; omega)}}
    (hB : B₁.val = B₂.val)
    {v₁ : {v : Fin n → F //
      v ∈ jordanExtendSubspace B₁.val c₁.val.2 ∧
        (0 < c₁.val.2 → v ∉ jordanExtendSubspace B₁.val (c₁.val.2 - 1))}}
    {v₂ : {v : Fin n → F //
      v ∈ jordanExtendSubspace B₂.val c₂.val.2 ∧
        (0 < c₂.val.2 → v ∉ jordanExtendSubspace B₂.val (c₂.val.2 - 1))}}
    (hv : v₁.val = v₂.val) :
    (⟨c₁, ⟨B₁, v₁⟩⟩ :
      Σ c : (YoungDiagram.ofPartition lam).corners,
        Σ B : {B : Matrix (Fin n) (Fin n) F //
          ∃ hB : B.IsStrictlyUpperTriangular,
            B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
              ((YoungDiagram.ofPartition lam).erase c.val).toPartition (n := n) (by
                have h := (YoungDiagram.mem_corners.mp c.property).card_erase
                rw [YoungDiagram.card_ofPartition] at h; omega)},
          {v : Fin n → F //
            v ∈ jordanExtendSubspace B.val c.val.2 ∧
              (0 < c.val.2 → v ∉ jordanExtendSubspace B.val (c.val.2 - 1))}) =
      ⟨c₂, ⟨B₂, v₂⟩⟩ := by
  subst hc; rcases B₁ with ⟨B₁, _⟩; rcases B₂ with ⟨B₂, _⟩
  dsimp only at hB; subst hB; rcases v₁ with ⟨v₁, _⟩; rcases v₂ with ⟨v₂, _⟩
  dsimp only at hv; subst hv; rfl

/-- **Corner-erasure decomposition equivalence.** -/
noncomputable def strictUpperJordanPartitionEquiv {n : ℕ} (F : Type*) [Field F]
    (lam : (n + 1).Partition) :
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F //
      ∃ hA : A.IsStrictlyUpperTriangular,
        A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
          lam} ≃
      Σ c : (YoungDiagram.ofPartition lam).corners,
        Σ B : {B : Matrix (Fin n) (Fin n) F //
          ∃ hB : B.IsStrictlyUpperTriangular,
            B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
              ((YoungDiagram.ofPartition lam).erase c.val).toPartition (n := n) (by
                have h := (YoungDiagram.mem_corners.mp c.property).card_erase
                rw [YoungDiagram.card_ofPartition] at h; omega)},
          {v : Fin n → F //
            v ∈ jordanExtendSubspace B.val c.val.2 ∧
              (0 < c.val.2 → v ∉ jordanExtendSubspace B.val (c.val.2 - 1))} where
  toFun A :=
    let A' : {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F // M.IsStrictlyUpperTriangular} :=
      ⟨A.val, Classical.choose A.property⟩
    let hex := existsUnique_corner_of_jordanPartition_strictUpperEquivProd_symm_eq
      A' (Classical.choose_spec A.property)
    let c := Classical.choose hex.exists
    let hspec := Classical.choose_spec hex.exists
    ⟨⟨c, hspec.1⟩,
      ⟨(strictUpperEquivProd n F A').1.val,
        ⟨(strictUpperEquivProd n F A').1.property, hspec.2.2
            (YoungDiagram.mem_corners.mp hspec.1)⟩⟩,
      ⟨(strictUpperEquivProd n F A').2, hspec.2.1⟩⟩
  invFun x :=
    let B : {B : Matrix (Fin n) (Fin n) F // B.IsStrictlyUpperTriangular} :=
      ⟨x.2.1.val, Classical.choose x.2.1.property⟩
    let A := (strictUpperEquivProd n F).symm (B, x.2.2.val)
    ⟨A.val, ⟨A.property, (jordanPartition_strictUpperEquivProd_symm_eq_iff
      (YoungDiagram.mem_corners.mp x.1.property) B x.2.2.val x.2.2.property.1 x.2.2.property.2).mpr
      (Classical.choose_spec x.2.1.property)⟩⟩
  left_inv A := by
    refine Subtype.ext ?_; dsimp only
    have hpair :
        ∀ (p : {M : Matrix (Fin n) (Fin n) F // M.IsStrictlyUpperTriangular} × (Fin n → F))
          (h : p.1.val.IsStrictlyUpperTriangular),
          ((strictUpperEquivProd n F).symm (⟨p.1.val, h⟩, p.2) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
            ((strictUpperEquivProd n F).symm p : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
      fun _ _ ↦ rfl
    rw [hpair ((strictUpperEquivProd n F) ⟨A.val, Classical.choose A.property⟩)]
    exact congrArg Subtype.val
      ((strictUpperEquivProd n F).symm_apply_apply ⟨A.val, Classical.choose A.property⟩)
  right_inv x := by
    obtain ⟨c, ⟨B, hB_ex⟩, ⟨v, hv₁, hv₂⟩⟩ := x
    rcases hB_ex with ⟨hB, hBp⟩
    let B₀ : {M : Matrix (Fin n) (Fin n) F // M.IsStrictlyUpperTriangular} :=
      ⟨B, Classical.choose (⟨hB, hBp⟩ : ∃ hB' : B.IsStrictlyUpperTriangular, _)⟩
    let A' : {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F // M.IsStrictlyUpperTriangular} :=
      (strictUpperEquivProd n F).symm (B₀, v)
    have hA' : A'.val.jordanPartition
        (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ A'.property h) = lam :=
      (jordanPartition_strictUpperEquivProd_symm_eq_iff
        (YoungDiagram.mem_corners.mp c.property) B₀ v hv₁ hv₂).mpr hBp
    let hA_ex : ∃ hA : A'.val.IsStrictlyUpperTriangular,
        A'.val.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
          lam :=
      ⟨A'.property, hA'⟩
    let A₀ : {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F // M.IsStrictlyUpperTriangular} :=
      ⟨A'.val, Classical.choose hA_ex⟩
    have hA₀ : A₀ = A' := Subtype.ext rfl
    have hBv : strictUpperEquivProd n F A₀ = (B₀, v) := by
      rw [hA₀]; exact (strictUpperEquivProd n F).apply_symm_apply (B₀, v)
    let hex := existsUnique_corner_of_jordanPartition_strictUpperEquivProd_symm_eq
      A₀ (Classical.choose_spec hA_ex)
    let c₀ := Classical.choose hex.exists
    let hspec := Classical.choose_spec hex.exists
    have heq_c : c₀ = c.val := by
      refine hex.unique hspec ⟨c.property, ?_, fun _ ↦ ?_⟩
      · rw [hBv]; exact ⟨hv₁, hv₂⟩
      · rw [hBv]; exact hBp
    exact strictUpperJordanPartitionSigma_ext (Subtype.ext heq_c)
      (congrArg (fun p ↦ p.1.val) hBv) (congrArg Prod.snd hBv)

@[simp]
theorem strictUpperJordanPartitionEquiv_symm_apply_coe {n : ℕ} (F : Type*) [Field F]
    (lam : (n + 1).Partition)
    (x : Σ c : (YoungDiagram.ofPartition lam).corners,
      Σ B : {B : Matrix (Fin n) (Fin n) F //
        ∃ hB : B.IsStrictlyUpperTriangular,
          B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
            ((YoungDiagram.ofPartition lam).erase c.val).toPartition (n := n) (by
              have h := (YoungDiagram.mem_corners.mp c.property).card_erase
              rw [YoungDiagram.card_ofPartition] at h; omega)},
        {v : Fin n → F //
          v ∈ jordanExtendSubspace B.val c.val.2 ∧
            (0 < c.val.2 → v ∉ jordanExtendSubspace B.val (c.val.2 - 1))}) :
    ((strictUpperJordanPartitionEquiv F lam).symm x : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      ((strictUpperEquivProd n F).symm (⟨x.2.1.val, Classical.choose x.2.1.property⟩, x.2.2.val) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) := rfl

end BorderingAndSubspace

/-! ### Borodin weights, Borodin polynomials, and counting theorem -/

section BorodinRecursion

/-- **Borodin's corner transition weight** for `lam : (n + 1).Partition` and cell `c : ℕ × ℕ`. -/
noncomputable def borodinWeight {n : ℕ} (lam : (n + 1).Partition) (c : ℕ × ℕ) : Polynomial ℤ :=
  if c.2 = 0 then
    Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen 0)
  else
    Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen c.2) -
      Polynomial.X ^ (n - (YoungDiagram.ofPartition lam).colLen (c.2 - 1))

/-- Definitional formula for `Matrix.borodinWeight`. -/
theorem borodinWeight_def {n : ℕ} (lam : (n + 1).Partition) (c : ℕ × ℕ) :
    borodinWeight lam c =
      if c.2 = 0 then
        Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen 0)
      else
        Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen c.2) -
          Polynomial.X ^ (n - (YoungDiagram.ofPartition lam).colLen (c.2 - 1)) := rfl

@[simp]
theorem borodinWeight_zero {n : ℕ} (lam : (n + 1).Partition) {c : ℕ × ℕ} (hc : c.2 = 0) :
    borodinWeight lam c =
      Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen 0) := by
  simp [borodinWeight_def, hc]

@[simp]
theorem borodinWeight_of_ne_zero {n : ℕ} (lam : (n + 1).Partition) {c : ℕ × ℕ} (hc : c.2 ≠ 0) :
    borodinWeight lam c =
      Polynomial.X ^ ((n + 1) - (YoungDiagram.ofPartition lam).colLen c.2) -
        Polynomial.X ^ (n - (YoungDiagram.ofPartition lam).colLen (c.2 - 1)) := by
  simp [borodinWeight_def, hc]

/-- **Borodin's Jordan-type polynomial** `P_lam ∈ ℤ[X]`. -/
noncomputable def strictUpperJordanPoly : ∀ {n : ℕ}, n.Partition → Polynomial ℤ
  | 0, _ => 1
  | n + 1, lam =>
    ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
      borodinWeight lam c.val *
        strictUpperJordanPoly
          (((YoungDiagram.ofPartition lam).erase c.val).toPartition (n := n) (by
            have h := (YoungDiagram.mem_corners.mp c.property).card_erase
            rw [YoungDiagram.card_ofPartition] at h; omega))

/-- At `n = 0`, `Matrix.strictUpperJordanPoly` is `1`. -/
@[simp]
theorem strictUpperJordanPoly_zero (lam : Nat.Partition 0) : strictUpperJordanPoly lam = 1 := rfl

/-- Recursive corner expansion of `Matrix.strictUpperJordanPoly` at `n + 1`. -/
theorem strictUpperJordanPoly_succ {n : ℕ} (lam : (n + 1).Partition) :
    strictUpperJordanPoly lam =
      ∑ c ∈ (YoungDiagram.ofPartition lam).corners.attach,
        borodinWeight lam c.val *
          strictUpperJordanPoly
            (((YoungDiagram.ofPartition lam).erase c.val).toPartition (n := n) (by
              have h := (YoungDiagram.mem_corners.mp c.property).card_erase
              rw [YoungDiagram.card_ofPartition] at h; omega)) := rfl

/-- For `(1ⁿ)`, `Matrix.strictUpperJordanPoly` is `1`. -/
@[simp]
theorem strictUpperJordanPoly_ones (n : ℕ) :
    strictUpperJordanPoly (TauCeti.Nat.Partition.ones n) = 1 := by
  induction n with
  | zero => exact strictUpperJordanPoly_zero _
  | succ n ih =>
    set lam := TauCeti.Nat.Partition.ones (n + 1)
    set D := YoungDiagram.ofPartition lam
    have hcol0 : D.colLen 0 = n + 1 := by
      rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
    have hrow_le (i : ℕ) : D.rowLen i ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one (n + 1) i
    have hcorners : D.corners = {(n, 0)} := by
      ext ⟨i, j⟩
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hij, _, hbelow⟩
        have hj0 : j = 0 := by
          have := YoungDiagram.mem_iff_lt_rowLen.mp hij; have := hrow_le i; omega
        subst hj0
        have hi_lt : i < n + 1 := by simpa [hcol0] using YoungDiagram.mem_iff_lt_colLen.mp hij
        have hi_not : ¬ (i + 1 < n + 1) := by
          simpa [hcol0, YoungDiagram.mem_iff_lt_colLen] using hbelow
        omega
      · rintro ⟨hi, hj⟩; rw [hi, hj]
        refine ⟨?_, ?_, ?_⟩
        · rw [YoungDiagram.mem_iff_lt_colLen, hcol0]; omega
        · rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp; have := hrow_le n; omega
        · rw [YoungDiagram.mem_iff_lt_colLen, hcol0]; omega
    have hattach : D.corners.attach = {⟨(n, 0), hcorners.symm ▸ Finset.mem_singleton_self _⟩} := by
      ext ⟨c, hc⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa [hcorners] using hc
    have hc_corner : D.IsCorner (n, 0) :=
      YoungDiagram.mem_corners.mp (hcorners.symm ▸ Finset.mem_singleton_self _)
    have herase :
        (D.erase (n, 0)).toPartition (n := n) (by
            have h := hc_corner.card_erase
            rw [show D.card = n + 1 from YoungDiagram.card_ofPartition lam] at h; omega) =
          TauCeti.Nat.Partition.ones n := by
      apply YoungDiagram.ofPartition_injective; rw [YoungDiagram.ofPartition_toPartition]
      refine youngDiagram_ext_colLen fun k ↦ ?_
      rw [hc_corner.colLen_erase]
      rcases eq_or_ne k 0 with rfl | hk
      · rw [ite_eq_left rfl, hcol0, YoungDiagram.colLen_zero_ofPartition,
          TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]; omega
      · rw [ite_eq_right hk.symm, YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition,
          TauCeti.Nat.Partition.ones_parts, TauCeti.Nat.Partition.ones_parts]
        have hnil (m : ℕ) : (Multiset.replicate m 1).filter (k < ·) = 0 :=
          Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
            rw [Multiset.mem_filter, Multiset.mem_replicate] at hx; omega
        rw [hnil, hnil]
    rw [strictUpperJordanPoly_succ]; change ∑ c ∈ D.corners.attach, _ = 1
    rw [hattach, Finset.sum_singleton]
    have hwt : borodinWeight lam (n, 0) = 1 := by
      rw [borodinWeight_zero lam rfl, ← show D = YoungDiagram.ofPartition lam from rfl, hcol0]; simp
    rw [hwt, one_mul, herase, ih]

/-- For `(2)`, `Matrix.strictUpperJordanPoly` is `Polynomial.X - 1`. -/
@[simp]
theorem strictUpperJordanPoly_indiscrete_two :
    strictUpperJordanPoly (Nat.Partition.indiscrete 2) = Polynomial.X - 1 := by
  set lam : Nat.Partition 2 := Nat.Partition.indiscrete 2
  set D := YoungDiagram.ofPartition lam
  have hcol0 : D.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by decide)]; simp
  have hcol1 : D.colLen 1 = 1 := by
    rw [YoungDiagram.colLen_ofPartition, Nat.Partition.indiscrete_parts (by decide)]; decide
  have hrow0 : D.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by decide),
      Multiset.sort_singleton]; rfl
  have hcorners : D.corners = {(0, 1)} := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hright, -⟩
      have hi0 : i = 0 := by have := YoungDiagram.lt_colLen_zero_of_mem hij; omega
      subst hi0
      have hj_lt : j < 2 := by simpa [hrow0] using YoungDiagram.mem_iff_lt_rowLen.mp hij
      have hj_not : ¬ (j + 1 < 2) := by
        simpa [hrow0, YoungDiagram.mem_iff_lt_rowLen] using hright
      omega
    · rintro ⟨hi, hj⟩; rw [hi, hj]
      refine ⟨?_, ?_, ?_⟩
      · rw [YoungDiagram.mem_iff_lt_rowLen, hrow0]; omega
      · rw [YoungDiagram.mem_iff_lt_rowLen, hrow0]; omega
      · rw [YoungDiagram.mem_iff_lt_colLen, hcol1]; omega
  have hattach : D.corners.attach = {⟨(0, 1), hcorners.symm ▸ Finset.mem_singleton_self _⟩} := by
    ext ⟨c, hc⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa [hcorners] using hc
  rw [strictUpperJordanPoly_succ]; change ∑ c ∈ D.corners.attach, _ = Polynomial.X - 1
  rw [hattach, Finset.sum_singleton]
  have hwt : borodinWeight lam (0, 1) = Polynomial.X - 1 := by
    rw [borodinWeight_of_ne_zero lam (by decide)]; dsimp only
    rw [← show D = YoungDiagram.ofPartition lam from rfl, hcol0, hcol1]; simp
  have hone :
      (D.erase (0, 1)).toPartition (n := 1) (by
          have h := (YoungDiagram.mem_corners.mp
            (hcorners.symm ▸ Finset.mem_singleton_self _)).card_erase
          rw [show D.card = 2 from YoungDiagram.card_ofPartition lam] at h; omega) =
        TauCeti.Nat.Partition.ones 1 := Subsingleton.elim _ _
  rw [hwt, hone, strictUpperJordanPoly_ones, mul_one]

private theorem card_jordanExtendFiber_eq_eval {m : ℕ} (F : Type*) [Field F] [Fintype F]
    {lam : (m + 1).Partition} {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c)
    (B : Matrix (Fin m) (Fin m) F) (hB : B.IsStrictlyUpperTriangular)
    (hBp : B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
      ((YoungDiagram.ofPartition lam).erase c).toPartition (n := m) (by
        have h := hc.card_erase; rw [YoungDiagram.card_ofPartition] at h; omega))
    [Fintype {v : Fin m → F //
      v ∈ jordanExtendSubspace B c.2 ∧ (0 < c.2 → v ∉ jordanExtendSubspace B (c.2 - 1))}] :
    (Fintype.card {v : Fin m → F //
      v ∈ jordanExtendSubspace B c.2 ∧ (0 < c.2 → v ∉ jordanExtendSubspace B (c.2 - 1))} : ℤ) =
      (borodinWeight lam c).eval (Fintype.card F : ℤ) := by
  classical
  have hdim (k : ℕ) :
      Module.finrank F (jordanExtendSubspace B k) =
        m - (if c.2 = k then (YoungDiagram.ofPartition lam).colLen k - 1
          else (YoungDiagram.ofPartition lam).colLen k) := by
    rw [finrank_jordanExtendSubspace,
      ← colLen_ofPartition_jordanPartition B
        (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) k,
      hBp, YoungDiagram.ofPartition_toPartition, hc.colLen_erase]
  have hpos_col : 1 ≤ (YoungDiagram.ofPartition lam).colLen c.2 :=
    Nat.succ_le_of_lt (Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_colLen.mp hc.mem))
  have hle_col : (YoungDiagram.ofPartition lam).colLen c.2 ≤ m + 1 := by
    calc (YoungDiagram.ofPartition lam).colLen c.2
        ≤ (YoungDiagram.ofPartition lam).colLen 0 :=
          (YoungDiagram.ofPartition lam).colLen_anti 0 c.2 c.2.zero_le
      _ = lam.parts.card := YoungDiagram.colLen_zero_ofPartition lam
      _ ≤ m + 1 := Nat.Partition.card_parts_le lam
  by_cases hc0 : c.2 = 0
  · have heq_sub :
        {v : Fin m → F //
          v ∈ jordanExtendSubspace B c.2 ∧ (0 < c.2 → v ∉ jordanExtendSubspace B (c.2 - 1))} ≃
          ↥(jordanExtendSubspace B 0) :=
      { toFun := fun v ↦ ⟨v.val, by
          let u := v.val; have hv : u ∈ jordanExtendSubspace B c.2 := v.property.1
          rw [hc0] at hv; exact hv⟩
        invFun := fun v ↦ ⟨v.val, by
          let u := v.val; have hv : u ∈ jordanExtendSubspace B 0 := v.property
          rw [← hc0] at hv; exact hv, fun h ↦ absurd h (by omega)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr heq_sub,
      Module.card_eq_pow_finrank (K := F) (V := ↥(jordanExtendSubspace B 0)), hdim 0,
      ite_eq_left hc0, borodinWeight_zero lam hc0,
      show m - ((YoungDiagram.ofPartition lam).colLen 0 - 1) =
        (m + 1) - (YoungDiagram.ofPartition lam).colLen 0 by rw [← hc0]; omega]
    simp
  · have hlt : 0 < c.2 := Nat.pos_of_ne_zero hc0
    have heq_sub :
        {v : Fin m → F //
          v ∈ jordanExtendSubspace B c.2 ∧ (0 < c.2 → v ∉ jordanExtendSubspace B (c.2 - 1))} ≃
          {v : Fin m → F //
            v ∈ jordanExtendSubspace B c.2 ∧ v ∉ jordanExtendSubspace B (c.2 - 1)} :=
      { toFun := fun v ↦ ⟨v.val, v.property.1, v.property.2 hlt⟩
        invFun := fun v ↦ ⟨v.val, v.property.1, fun _ ↦ v.property.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hsplit :
        ↥(jordanExtendSubspace B c.2) ≃
          ↥(jordanExtendSubspace B (c.2 - 1)) ⊕
            {v : Fin m → F //
              v ∈ jordanExtendSubspace B c.2 ∧ v ∉ jordanExtendSubspace B (c.2 - 1)} :=
      { toFun := fun v ↦
          if h : v.val ∈ jordanExtendSubspace B (c.2 - 1) then Sum.inl ⟨v.val, h⟩
          else Sum.inr ⟨v.val, v.property, h⟩
        invFun := Sum.elim
          (fun v ↦ ⟨v.val, monotone_jordanExtendSubspace B (Nat.sub_le _ _) v.property⟩)
          (fun v ↦ ⟨v.val, v.property.1⟩)
        left_inv := fun ⟨v, _⟩ ↦ by by_cases h : v ∈ jordanExtendSubspace B (c.2 - 1) <;> simp [h]
        right_inv := fun s ↦ by rcases s with ⟨v, hv⟩ | ⟨v, _, hv₂⟩ <;> simp [*] }
    have hcard_split := Fintype.card_congr hsplit
    rw [Fintype.card_sum, Module.card_eq_pow_finrank (K := F) (V := ↥(jordanExtendSubspace B c.2)),
      Module.card_eq_pow_finrank (K := F) (V := ↥(jordanExtendSubspace B (c.2 - 1)))]
      at hcard_split
    have hcast := congrArg (Nat.cast (R := ℤ)) hcard_split
    push_cast at hcast
    rw [Fintype.card_congr heq_sub, eq_sub_of_add_eq' hcast.symm,
      hdim c.2, hdim (c.2 - 1), ite_eq_left rfl, ite_eq_right (by omega),
      borodinWeight_of_ne_zero lam hc0,
      show m - ((YoungDiagram.ofPartition lam).colLen c.2 - 1) =
        (m + 1) - (YoungDiagram.ofPartition lam).colLen c.2 by omega]
    simp

/-- Over any finite field `F`, the number of strictly upper-triangular `n × n` matrices with Jordan
partition `lam` equals `(strictUpperJordanPoly lam).eval (Fintype.card F : ℤ)`. -/
theorem card_strictUpperTriangular_jordanPartition_eq_eval {n : ℕ} (F : Type*) [Field F]
    [Fintype F] (lam : n.Partition)
    [Fintype {A : Matrix (Fin n) (Fin n) F //
      ∃ hA : A.IsStrictlyUpperTriangular,
        A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
          lam}] :
    (Fintype.card {A : Matrix (Fin n) (Fin n) F //
      ∃ hA : A.IsStrictlyUpperTriangular,
        A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
          lam} : ℤ) =
      (strictUpperJordanPoly lam).eval (Fintype.card F : ℤ) := by
  classical
  have key :
      ∀ m : ℕ, ∀ (lam' : m.Partition)
        [Fintype {A : Matrix (Fin m) (Fin m) F //
          ∃ hA : A.IsStrictlyUpperTriangular,
            A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
              lam'}],
        (Fintype.card {A : Matrix (Fin m) (Fin m) F //
          ∃ hA : A.IsStrictlyUpperTriangular,
            A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
              lam'} : ℤ) =
          (strictUpperJordanPoly lam').eval (Fintype.card F : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro lam' _
      rw [Fintype.card_eq_one_iff.mpr ⟨⟨0, StrictBlockTriangular.zero, Subsingleton.elim _ _⟩,
        fun A ↦ Subtype.ext (Matrix.ext fun i ↦ i.elim0)⟩]; simp
    | succ m ih =>
      intro lam' _
      have hcongr := Fintype.card_congr (strictUpperJordanPartitionEquiv F lam')
      rw [Fintype.card_sigma] at hcongr
      rw [hcongr, Nat.cast_sum, strictUpperJordanPoly_succ, Polynomial.eval_finsetSum,
        ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc : (YoungDiagram.ofPartition lam').IsCorner c.val :=
          YoungDiagram.mem_corners.mp c.property
      set μ : m.Partition := ((YoungDiagram.ofPartition lam').erase c.val).toPartition (n := m) (by
        have h := hc.card_erase; rw [YoungDiagram.card_ofPartition] at h; omega)
      have hv_card :
          ∀ B : {B : Matrix (Fin m) (Fin m) F //
            ∃ hB : B.IsStrictlyUpperTriangular,
              B.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hB h) =
                μ},
            (Fintype.card {v : Fin m → F //
              v ∈ jordanExtendSubspace B.val c.val.2 ∧
                (0 < c.val.2 → v ∉ jordanExtendSubspace B.val (c.val.2 - 1))} : ℤ) =
              (borodinWeight lam' c.val).eval (Fintype.card F : ℤ) :=
        fun B ↦ card_jordanExtendFiber_eq_eval F hc B.val
          (Classical.choose B.property) (Classical.choose_spec B.property)
      rw [Fintype.card_sigma, Nat.cast_sum]
      simp_rw [hv_card]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm, ih _, Polynomial.eval_mul]
  exact key n lam

private theorem sum_strictUpperJordanPoly_eval_prime (n p : ℕ) [Fact p.Prime] :
    (∑ lam : n.Partition, strictUpperJordanPoly lam).eval (p : ℤ) =
      (Polynomial.X ^ (n.choose 2)).eval (p : ℤ) := by
  classical
  let f : {A : Matrix (Fin n) (Fin n) (ZMod p) // A.IsStrictlyUpperTriangular} → n.Partition :=
    fun A ↦ A.val.jordanPartition
      (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ A.property h)
  have hpart := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at hpart
  have hfib (lam : n.Partition) :
      {A : {A : Matrix (Fin n) (Fin n) (ZMod p) // A.IsStrictlyUpperTriangular} // f A = lam} ≃
        {A : Matrix (Fin n) (Fin n) (ZMod p) //
          ∃ hA : A.IsStrictlyUpperTriangular,
            A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
              lam} :=
    { toFun := fun ⟨⟨A, hA⟩, h⟩ ↦ ⟨A, hA, h⟩
      invFun := fun x ↦ ⟨⟨x.val, Classical.choose x.property⟩, Classical.choose_spec x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum :
      (Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod p) // A.IsStrictlyUpperTriangular} : ℤ) =
        ∑ lam : n.Partition,
          (Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod p) //
            ∃ hA : A.IsStrictlyUpperTriangular,
              A.jordanPartition (isNilpotent_of_apply_eq_zero_of_le (b := id) fun _ _ h ↦ hA h) =
                lam} : ℤ) := by
    rw [← hpart, Nat.cast_sum]
    exact Finset.sum_congr rfl fun lam _ ↦
      congrArg (Nat.cast (R := ℤ)) (Fintype.card_congr (hfib lam))
  rw [card_strictUpperTriangular, ZMod.card] at hsum
  simp_rw [card_strictUpperTriangular_jordanPartition_eq_eval, ZMod.card] at hsum
  rw [Polynomial.eval_finsetSum, ← hsum]; simp

/-- **Partition sum of Borodin polynomials.** -/
theorem sum_strictUpperJordanPoly_eq (n : ℕ) :
    ∑ lam : n.Partition, strictUpperJordanPoly lam = Polynomial.X ^ (n.choose 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M.toNat + 1)
  have hmem :
      (p : ℤ) ∈
        {x : ℤ | (∑ lam : n.Partition, strictUpperJordanPoly lam).eval x =
          (Polynomial.X ^ (n.choose 2)).eval x} :=
    @sum_strictUpperJordanPoly_eval_prime n p ⟨hp_prime⟩
  have hle := hM hmem; omega

end BorodinRecursion

end Matrix
