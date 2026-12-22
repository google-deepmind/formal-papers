module

public import PaperLib.Combinatorics.Additive.PartitionRank.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor Rank, Essential Partition Rank, and Disjoint Submatrix Rank

Order-$d$ tensors, multilinear forms, contractions and subtensor slices, array tensor rank and
bridges to `PaperLib.Function.partitionRank`, essential and disjoint partition rank, the
Schur-complement matrix disjoint rank theorem, and unconditional order-$2$ disjoint-minor and
slice-to-tensor-rank bounds.

## Main declarations

* `TensorRank.toMultilinearMap`, `TensorRank.ofMultilinearMap`, `TensorRank.tensorMultilinearEquiv`,
  `TensorRank.contractFirst`, `TensorRank.subTensorMerge`, `TensorRank.subTensorSlice`
* `TensorRank.isPartitionRankOne_fin_iff`, `TensorRank.hasPartitionRankLe_fin_iff`,
  `TensorRank.IsTensorRankOne`, `TensorRank.HasTensorRankLe`, `TensorRank.tensorRank`,
  `TensorRank.partitionRank_le_tensorRank`, `TensorRank.tensorRank_two_eq_matrix_rank`,
  `TensorRank.partitionRank_two_eq_matrix_rank_pi`, `TensorRank.partitionRank_two_eq_matrix_rank`,
  `TensorRank.tensorRank_subTensorSlice_le`
* `TensorRank.IsDiagSupported`, `TensorRank.essentialPartitionRank`,
  `TensorRank.disjointPartitionRank`, `TensorRank.disjointPartitionRank_le_essentialPartitionRank`,
  `TensorRank.matrix_exists_disjoint_submatrix_rank_ge`,
  `TensorRank.essentialPartitionRank_two_le_three_mul_disjointPartitionRank`
* `TensorRank.disjointRankMinors_two`, `TensorRank.slicePartitionToTensorRank_two`

## References

* W. T. Gowers, Thomas Karam, *Equidistribution of high-rank polynomials with variables
  restricted to subsets of $\mathbb{F}_p$*, arXiv:2209.04932 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix
universe u v w
namespace TensorRank

/-! ### Order-$d$ tensors, multilinear forms, contractions, and subtensors -/
section Multilinear
variable {d : ℕ} {K : Type u} {X : Fin d → Type v}

private lemma prod_update_apply [CommSemiring K] [DecidableEq (Fin d)]
    (m : ∀ i : Fin d, X i → K) (i : Fin d) (v : X i → K) (idx : ∀ j : Fin d, X j) :
    (∏ j : Fin d, Function.update m i v j (idx j)) =
      v (idx i) * ∏ j ∈ Finset.univ.erase i, m j (idx j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (v (idx i) * ·) (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

section CommSemiringFintype
variable [CommSemiring K]

/-- Order-`d` tensor obtained by evaluating a `K`-multilinear form on standard indicators. -/
noncomputable def ofMultilinearMap (m : MultilinearMap (RingHom.id K) (fun i : Fin d ↦ X i → K) K) :
    (∀ i : Fin d, X i) → K := fun idx ↦
  let _ : ∀ i, DecidableEq (X i) := fun _ ↦ Classical.decEq _
  m (fun i ↦ Pi.single (idx i) 1)

@[simp] theorem ofMultilinearMap_apply [∀ i, DecidableEq (X i)]
    (m : MultilinearMap (RingHom.id K) (fun i : Fin d ↦ X i → K) K) (idx : ∀ i, X i) :
    ofMultilinearMap m idx = m (fun i ↦ Pi.single (idx i) 1) := by
  unfold ofMultilinearMap; dsimp only
  exact congrArg m (funext fun i ↦ funext fun y ↦ by by_cases hy : y = idx i <;> simp [hy])

variable [∀ i, Fintype (X i)]

/-- `K`-multilinear form associated to `T : (∀ i : Fin d, X i) → K`. -/
def toMultilinearMap (T : (∀ i : Fin d, X i) → K) :
    MultilinearMap (RingHom.id K) (fun i ↦ X i → K) K where
  toFun x := ∑ idx : ∀ i, X i, T idx * ∏ i : Fin d, x i (idx i)
  map_update_add' m i x y := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, prod_update_apply, Pi.add_apply, add_mul]
  map_update_smul' m i c x := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [prod_update_apply, prod_update_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem toMultilinearMap_apply (T : (∀ i : Fin d, X i) → K) (x : ∀ i, X i → K) :
    toMultilinearMap T x = ∑ idx : ∀ i, X i, T idx * ∏ i : Fin d, x i (idx i) := by
  unfold toMultilinearMap; rfl

@[simp] theorem toMultilinearMap_zero :
    toMultilinearMap (0 : (∀ i : Fin d, X i) → K) = 0 := by ext x; simp

@[simp] theorem toMultilinearMap_add (S T : (∀ i : Fin d, X i) → K) :
    toMultilinearMap (S + T) = toMultilinearMap S + toMultilinearMap T := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

@[simp] theorem toMultilinearMap_smul (c : K) (T : (∀ i : Fin d, X i) → K) :
    toMultilinearMap (c • T) = c • toMultilinearMap T := by
  ext x; simp [mul_assoc, Finset.mul_sum]

@[simp] theorem ofMultilinearMap_toMultilinearMap (T : (∀ i : Fin d, X i) → K) :
    ofMultilinearMap (toMultilinearMap T) = T := by
  classical
  funext idx; rw [ofMultilinearMap_apply, toMultilinearMap_apply, Finset.sum_eq_single idx]
  · simp [Pi.single_eq_same]
  · intro idx' _ hne; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ idx)).elim

@[simp] theorem toMultilinearMap_ofMultilinearMap
    (m : MultilinearMap (RingHom.id K) (fun i : Fin d ↦ X i → K) K) :
    toMultilinearMap (ofMultilinearMap m) = m := by
  classical
  ext x
  have hx : x = fun i ↦ ∑ a ∈ (Finset.univ : Finset (X i)), x i a • Pi.single a (1 : K) :=
    funext fun i ↦ funext fun b ↦ by simp [Pi.single_apply]
  conv_rhs => rw [hx]
  rw [MultilinearMap.map_sum_finset, toMultilinearMap_apply,
    show Fintype.piFinset (fun i : Fin d ↦ (Finset.univ : Finset (X i))) = Finset.univ by
      ext; simp]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm, ofMultilinearMap_apply]
    simp

/-- `TensorRank.toMultilinearMap` is injective on tensors over finite domains. -/
theorem toMultilinearMap_injective :
    Function.Injective (toMultilinearMap (d := d) (K := K) (X := X)) := fun _ _ h ↦ by
  simpa using congrArg ofMultilinearMap h

/-- `K`-linear equivalence between order-`d` tensors and `K`-multilinear forms. -/
noncomputable def tensorMultilinearEquiv :
    ((∀ i : Fin d, X i) → K) ≃ₗ[K] MultilinearMap (RingHom.id K) (fun i ↦ X i → K) K where
  toFun := toMultilinearMap; map_add' := toMultilinearMap_add; map_smul' := toMultilinearMap_smul
  invFun := ofMultilinearMap; left_inv := ofMultilinearMap_toMultilinearMap
  right_inv := toMultilinearMap_ofMultilinearMap

@[simp] theorem tensorMultilinearEquiv_apply (T : (∀ i : Fin d, X i) → K) :
    tensorMultilinearEquiv T = toMultilinearMap T := by unfold tensorMultilinearEquiv; rfl

@[simp] theorem tensorMultilinearEquiv_symm_apply
    (m : MultilinearMap (RingHom.id K) (fun i ↦ X i → K) K) :
    tensorMultilinearEquiv.symm m = ofMultilinearMap m := by unfold tensorMultilinearEquiv; rfl
end CommSemiringFintype

section Contraction
variable [CommSemiring K] {X : Fin (d + 1) → Type v}

/-- First-coordinate contraction of an order-`(d + 1)` tensor `T` against `u : X 0 → K`. -/
def contractFirst [Fintype (X 0)] (T : (∀ i : Fin (d + 1), X i) → K) (u : X 0 → K) :
    (∀ i : Fin d, X i.succ) → K := fun y ↦ ∑ x₀ : X 0, u x₀ * T (Fin.cons x₀ y)

@[simp] theorem contractFirst_apply [Fintype (X 0)] (T : (∀ i : Fin (d + 1), X i) → K)
    (u : X 0 → K) (y : ∀ i : Fin d, X i.succ) :
    contractFirst T u y = ∑ x₀ : X 0, u x₀ * T (Fin.cons x₀ y) := by unfold contractFirst; rfl

/-- First-coordinate contraction is additive in the tensor argument. -/
theorem contractFirst_add_left [Fintype (X 0)] (S T : (∀ i : Fin (d + 1), X i) → K) (u : X 0 → K) :
    contractFirst (S + T) u = contractFirst S u + contractFirst T u := funext fun _ ↦ by
  simp [contractFirst_apply, mul_add, Finset.sum_add_distrib]

/-- First-coordinate contraction is homogeneous in the tensor argument. -/
theorem contractFirst_smul_left [Fintype (X 0)] (c : K) (T : (∀ i : Fin (d + 1), X i) → K)
    (u : X 0 → K) : contractFirst (c • T) u = c • contractFirst T u := funext fun _ ↦ by
  simp only [contractFirst_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracting `T` in coordinate `0` against `u` evaluates its multilinear form at `u`. -/
theorem toMultilinearMap_contractFirst [∀ i, Fintype (X i)] (T : (∀ i : Fin (d + 1), X i) → K)
    (u : X 0 → K) (x : ∀ i : Fin d, X i.succ → K) :
    toMultilinearMap (contractFirst T u) x =
      toMultilinearMap T (Fin.cons (α := fun i ↦ X i → K) u x) := by
  rw [toMultilinearMap_apply, toMultilinearMap_apply]
  let e : (X 0 × ∀ i : Fin d, X i.succ) ≃ ∀ i : Fin (d + 1), X i :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun idx ↦ (idx 0, fun i ↦ idx i.succ),
      fun ⟨_, _⟩ ↦ rfl, fun idx ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [contractFirst_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  change u x₀ * T (Fin.cons x₀ y) * ∏ i : Fin d, x i (y i) =
    T (Fin.cons x₀ y) * ∏ j : Fin (d + 1), Fin.cons (α := fun i ↦ X i → K) u x j (Fin.cons x₀ y j)
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
end Contraction

section SubTensor
variable (I : Finset (Fin d)) (y : ∀ i : ↥Iᶜ, X i)

/-- Merge a sub-tuple `z` on `I : Finset (Fin d)` (ordered via `I.orderIsoOfFin rfl`) with a fixed
complementary tuple `y` on `Iᶜ`. -/
def subTensorMerge (z : ∀ j : Fin I.card, X (I.orderIsoOfFin rfl j)) : ∀ i : Fin d, X i := fun i ↦
  if hi : i ∈ I then
    cast (congrArg (fun p : I ↦ X p.val) ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩))
      (z ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩))
  else y ⟨i, Finset.mem_compl.mpr hi⟩

@[simp] theorem subTensorMerge_orderEmb (z : ∀ j : Fin I.card, X (I.orderIsoOfFin rfl j))
    (j : Fin I.card) : subTensorMerge I y z (I.orderEmbOfFin rfl j) = z j := by
  unfold subTensorMerge; rw [dite_eq_left (Finset.orderEmbOfFin_mem I rfl j)]
  exact cast_eq_iff_heq.mpr (congr_arg_heq z ((I.orderIsoOfFin rfl).symm_apply_apply j))

/-- Evaluation of `subTensorMerge` on coordinates in `I` via `I.orderIsoOfFin`. -/
theorem subTensorMerge_orderIso (z : ∀ j : Fin I.card, X (I.orderIsoOfFin rfl j))
    (j : Fin I.card) : subTensorMerge I y z (I.orderIsoOfFin rfl j) = z j := by
  simpa only [Finset.coe_orderIsoOfFin_apply] using subTensorMerge_orderEmb I y z j

@[simp] theorem subTensorMerge_compl (z : ∀ j : Fin I.card, X (I.orderIsoOfFin rfl j)) (i : ↥Iᶜ) :
    subTensorMerge I y z i.val = y i := by
  unfold subTensorMerge; rw [dite_eq_right (Finset.mem_compl.mp i.property)]

/-- Subtensor slice of `T` on coordinates `I : Finset (Fin d)` with complement fixed to `y`. -/
def subTensorSlice (T : (∀ i : Fin d, X i) → K) (I : Finset (Fin d))
    (y : ∀ i : ↥Iᶜ, X i) : (∀ j : Fin I.card, X (I.orderIsoOfFin rfl j)) → K :=
  fun z ↦ T (subTensorMerge I y z)

@[simp] theorem subTensorSlice_apply (T : (∀ i : Fin d, X i) → K)
    (z : ∀ j : Fin I.card, X (I.orderIsoOfFin rfl j)) :
    subTensorSlice T I y z = T (subTensorMerge I y z) := by unfold subTensorSlice; rfl

/-- Taking a subtensor slice is additive in the tensor. -/
theorem subTensorSlice_add [Add K] (S T : (∀ i : Fin d, X i) → K) :
    subTensorSlice (S + T) I y = subTensorSlice S I y + subTensorSlice T I y := funext fun _ ↦ by
  simp only [subTensorSlice_apply, Pi.add_apply]

/-- Taking a subtensor slice commutes with scalar multiplication. -/
theorem subTensorSlice_smul [SMul K K] (c : K) (T : (∀ i : Fin d, X i) → K) :
    subTensorSlice (c • T) I y = c • subTensorSlice T I y := funext fun _ ↦ by
  simp only [subTensorSlice_apply, Pi.smul_apply]
end SubTensor
end Multilinear

/-! ### Partition rank bridges and tensor rank definitions -/

private lemma singleton_zero_ne_univ {d : ℕ} (hd : 2 ≤ d) :
    ({⟨0, by omega⟩} : Finset (Fin d)) ≠ Finset.univ := fun h ↦ by
  have : (1 : ℕ) = 0 := congrArg Fin.val
    (Finset.mem_singleton.mp (h ▸ Finset.mem_univ (⟨1, by omega⟩ : Fin d)))
  omega

section RankDefs
variable {d : ℕ} {K : Type u} [CommSemiring K] {X : Fin d → Type v}

/-- `Finset` bipartition characterization of `Function.IsPartitionRankOne` on `Fin d`. -/
theorem isPartitionRankOne_fin_iff {T : (∀ i : Fin d, X i) → K} :
    Function.IsPartitionRankOne T ↔
      ∃ (I : Finset (Fin d)), I.Nonempty ∧ I ≠ Finset.univ ∧
        ∃ (a : (∀ i : I, X i) → K) (b : (∀ i : ↥Iᶜ, X i) → K),
          ∀ x, T x = a (fun i ↦ x i.val) * b (fun i ↦ x i.val) := by
  classical
  rw [Function.isPartitionRankOne_iff_bipartition]
  constructor
  · rintro ⟨A, hA, hAc, f, g, hT⟩
    refine ⟨A.toFinset, A.toFinset_nonempty.mpr hA, ?_,
      fun u ↦ f (fun j ↦ u ⟨j.val, A.mem_toFinset.mpr j.property⟩),
      fun v ↦ g (fun j ↦ v ⟨j.val, Finset.mem_compl.mpr (A.mem_toFinset.not.mpr j.property)⟩),
      fun x ↦ hT x⟩
    intro huniv
    obtain ⟨j, hj⟩ := hAc
    exact hj (A.mem_toFinset.mp (huniv ▸ Finset.mem_univ j))
  · rintro ⟨I, hI, hproper, a, b, hT⟩
    have hcompl : ((I : Set (Fin d))ᶜ).Nonempty := by
      by_contra hnc; apply hproper; ext j
      simp only [Finset.mem_univ, iff_true]
      by_contra hj; exact hnc ⟨j, hj⟩
    exact ⟨(I : Set (Fin d)), Finset.coe_nonempty.mpr hI, hcompl,
      fun u ↦ a (fun j ↦ u ⟨j.val, j.property⟩),
      fun v ↦ b (fun j ↦ v ⟨j.val, Finset.mem_compl.mp j.property⟩),
      fun x ↦ hT x⟩

private lemma isPartitionRankOne_zero (hd : 2 ≤ d) :
    Function.IsPartitionRankOne (0 : (∀ i : Fin d, X i) → K) :=
  isPartitionRankOne_fin_iff.mpr
    ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, singleton_zero_ne_univ hd, 0, 0, fun _ ↦ by simp⟩

/-- Exact-length `Fin k` decomposition characterization of `Function.HasPartitionRankLe` for
`2 ≤ d`. -/
theorem hasPartitionRankLe_fin_iff (hd : 2 ≤ d) {k : ℕ} {T : (∀ i : Fin d, X i) → K} :
    Function.HasPartitionRankLe T k ↔
      ∃ f : Fin k → (∀ i : Fin d, X i) → K,
        (∀ j, Function.IsPartitionRankOne (f j)) ∧ T = ∑ j, f j := by
  constructor
  · rintro ⟨m, S, hmk, hS, rfl⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
    refine ⟨Fin.addCases S (fun _ : Fin r ↦ 0), fun j ↦ ?_, by rw [Fin.sum_univ_add]; simp⟩
    refine Fin.addCases (fun a ↦ ?_) (fun _ ↦ ?_) j
    · simpa using hS a
    · simpa using isPartitionRankOne_zero hd
  · rintro ⟨f, hf, hT⟩
    exact ⟨k, f, le_rfl, hf, hT⟩

/-- `T` has *tensor rank one* if it is a pure product `∏ i, a i (x i)`. -/
def IsTensorRankOne (T : (∀ i : Fin d, X i) → K) : Prop :=
  ∃ a : ∀ i : Fin d, X i → K, ∀ x, T x = ∏ i : Fin d, a i (x i)

theorem isTensorRankOne_iff {T : (∀ i : Fin d, X i) → K} :
    IsTensorRankOne T ↔ ∃ a : ∀ i : Fin d, X i → K, ∀ x, T x = ∏ i : Fin d, a i (x i) := Iff.rfl

/-- `T` has tensor rank at most `k` if it is a sum of `k` tensor-rank-one tensors. -/
def HasTensorRankLe (k : ℕ) (T : (∀ i : Fin d, X i) → K) : Prop :=
  ∃ f : Fin k → (∀ i : Fin d, X i) → K, (∀ j, IsTensorRankOne (f j)) ∧ T = ∑ j, f j

theorem hasTensorRankLe_iff {k : ℕ} {T : (∀ i : Fin d, X i) → K} :
    HasTensorRankLe k T ↔
      ∃ f : Fin k → (∀ i : Fin d, X i) → K, (∀ j, IsTensorRankOne (f j)) ∧ T = ∑ j, f j := Iff.rfl

/-- The *tensor rank* of `T`, the least `k : ℕ` with `HasTensorRankLe k T`. -/
noncomputable def tensorRank (T : (∀ i : Fin d, X i) → K) : ℕ := sInf {k | HasTensorRankLe k T}

theorem tensorRank_def (T : (∀ i : Fin d, X i) → K) :
    tensorRank T = sInf {k | HasTensorRankLe k T} := by unfold tensorRank; rfl
end RankDefs

/-! ### Private rank-one, generic-rank, and matrix-rank helpers -/

private lemma isTensorRankOne_zero {d : ℕ} {K : Type u} [CommSemiring K] {X : Fin d → Type v}
    (hd : 1 ≤ d) : IsTensorRankOne (0 : (∀ i : Fin d, X i) → K) :=
  ⟨fun _ _ ↦ 0, fun _ ↦ by simp [zero_pow (by omega : d ≠ 0)]⟩

private lemma isPartitionRankOne_smul {d : ℕ} {K : Type u} [CommSemiring K] {X : Fin d → Type v}
    (c : K) {T : (∀ i : Fin d, X i) → K} (h : Function.IsPartitionRankOne T) :
    Function.IsPartitionRankOne (c • T) := by
  obtain ⟨I, hne, hp, a, b, hT⟩ := isPartitionRankOne_fin_iff.mp h
  exact isPartitionRankOne_fin_iff.mpr ⟨I, hne, hp, c • a, b, fun _ ↦ by simp [hT, mul_assoc]⟩

private lemma isTensorRankOne_smul {d : ℕ} {K : Type u} [CommSemiring K] {X : Fin d → Type v}
    (hd : 1 ≤ d) (c : K) {T : (∀ i : Fin d, X i) → K} (h : IsTensorRankOne T) :
    IsTensorRankOne (c • T) := by
  obtain ⟨a, hT⟩ := h; let i0 : Fin d := ⟨0, hd⟩
  refine ⟨fun i y ↦ (if i = i0 then c else 1) * a i y, fun x ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hT x, Finset.prod_mul_distrib]; simp [i0]

private lemma isPartitionRankOne_comp_perm {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {Y : Fin d → Type w} (σ : Equiv.Perm (Fin d))
    (g : ∀ i, Y (σ i) → X i) {T : (∀ i : Fin d, X i) → K} (h : Function.IsPartitionRankOne T) :
    Function.IsPartitionRankOne (fun y : ∀ i : Fin d, Y i ↦ T (fun i ↦ g i (y (σ i)))) := by
  obtain ⟨I, hne, hproper, a, b, hT⟩ := isPartitionRankOne_fin_iff.mp h
  let I' : Finset (Fin d) := I.map σ.toEmbedding
  have hproper' : I' ≠ Finset.univ := fun huniv ↦ hproper <| by
    ext i; simp only [Finset.mem_univ, iff_true]
    simpa [I'] using (huniv ▸ Finset.mem_univ (σ i) : σ i ∈ I')
  exact isPartitionRankOne_fin_iff.mpr ⟨I', hne.map, hproper',
    fun u ↦ a (fun i ↦ g i.val (u ⟨σ i.val, Finset.mem_map_equiv.mpr (by simp)⟩)),
    fun v ↦ b (fun i ↦ g i.val (v ⟨σ i.val, Finset.mem_compl.mpr (by
      simpa [I'] using Finset.mem_compl.mp i.property)⟩)),
    fun y ↦ hT (fun i ↦ g i (y (σ i)))⟩

private lemma isPartitionRankOne_of_isTensorRankOne {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} (hd : 2 ≤ d) {T : (∀ i : Fin d, X i) → K} (h : IsTensorRankOne T) :
    Function.IsPartitionRankOne T := by
  obtain ⟨a, hT⟩ := h; let I : Finset (Fin d) := {⟨0, by omega⟩}
  refine isPartitionRankOne_fin_iff.mpr ⟨I, Finset.singleton_nonempty _, singleton_zero_ne_univ hd,
    fun u ↦ ∏ i : I, a i.val (u i), fun v ↦ ∏ i : ↥Iᶜ, a i.val (v i), fun x ↦ ?_⟩
  dsimp only; rw [hT x, Finset.prod_coe_sort I (fun i ↦ a i (x i)),
    Finset.prod_coe_sort Iᶜ (fun i ↦ a i (x i)), Finset.prod_mul_prod_compl]

private lemma hasRankLe_add {α : Type*} [AddCommMonoid α] {P : α → Prop} {k l : ℕ} {S T : α}
    (hS : ∃ f : Fin k → α, (∀ j, P (f j)) ∧ S = ∑ j, f j)
    (hT : ∃ g : Fin l → α, (∀ j, P (g j)) ∧ T = ∑ j, g j) :
    ∃ h : Fin (k + l) → α, (∀ j, P (h j)) ∧ S + T = ∑ j, h j := by
  obtain ⟨f, hfP, rfl⟩ := hS; obtain ⟨g, hgP, rfl⟩ := hT
  exact ⟨Fin.addCases f g, fun j ↦ Fin.addCases (by simpa using hfP) (by simpa using hgP) j,
    by rw [Fin.sum_univ_add]; simp⟩

private lemma hasRankLe_mono {α : Type*} [AddCommMonoid α] {P : α → Prop} (h0 : P 0)
    {k l : ℕ} (hkl : k ≤ l) {T : α} (hT : ∃ f : Fin k → α, (∀ j, P (f j)) ∧ T = ∑ j, f j) :
    ∃ g : Fin l → α, (∀ j, P (g j)) ∧ T = ∑ j, g j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  simpa using hasRankLe_add hT (T := (0 : α)) ⟨fun _ : Fin m ↦ 0, fun _ ↦ h0, by simp⟩

private lemma sInf_rank_map_le {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    {P : α → Prop} {Q : β → Prop} (φ : α → β)
    (hsum : ∀ {k} (f : Fin k → α), φ (∑ j, f j) = ∑ j, φ (f j)) (hP : ∀ x, P x → Q (φ x))
    {x : α} {k : ℕ} (hx : ∃ f : Fin k → α, (∀ j, P (f j)) ∧ x = ∑ j, f j) :
    sInf {m | ∃ g : Fin m → β, (∀ j, Q (g j)) ∧ φ x = ∑ j, g j} ≤ k := by
  obtain ⟨f, hf, rfl⟩ := hx; exact Nat.sInf_le ⟨fun j ↦ φ (f j), fun j ↦ hP _ (hf j), hsum f⟩

private lemma rank_sum_le_of_subadd {α : Type*} [AddCommMonoid α] {ι : Type w} (r : α → ℕ)
    (h0 : r 0 = 0) (hadd : ∀ a b, r (a + b) ≤ r a + r b) (s : Finset ι) (f : ι → α) :
    r (∑ a ∈ s, f a) ≤ ∑ a ∈ s, r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

private lemma isPartitionRankOne_two_iff_isTensorRankOne {K : Type u} [CommSemiring K]
    {X : Fin 2 → Type v} (T : (∀ i : Fin 2, X i) → K) :
    Function.IsPartitionRankOne T ↔ IsTensorRankOne T := by
  refine ⟨fun h ↦ ?_, isPartitionRankOne_of_isTensorRankOne le_rfl⟩
  obtain ⟨I, hne, hproper, a, b, hT⟩ := isPartitionRankOne_fin_iff.mp h
  have hcases : I = {0} ∨ I = {1} := by
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · exact (hproper (by ext i; fin_cases i <;> simp [h0, h1])).elim
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
    · exact Or.inr (by ext i; fin_cases i <;> simp [h0, h1])
    · obtain ⟨i, hi⟩ := hne; fin_cases i <;> simp_all
  have mk {p q : Fin 2} (I₀ : Finset (Fin 2)) (hp : ∀ i : I₀, i.val = p)
      (hq : ∀ i : ↥I₀ᶜ, i.val = q) (f₁ : (∀ i : I₀, X i) → K) (f₂ : (∀ i : ↥I₀ᶜ, X i) → K)
      (x : ∀ i : Fin 2, X i) : f₁ (fun i ↦ x i.val) * f₂ (fun i ↦ x i.val) =
        f₁ (fun i ↦ cast (congrArg X (hp i).symm) (x p)) *
          f₂ (fun i ↦ cast (congrArg X (hq i).symm) (x q)) := by
    congr 1 <;> congr 1 <;> funext i
    · exact (cast_eq_iff_heq.mpr (congr_arg_heq x (hp i).symm)).symm
    · exact (cast_eq_iff_heq.mpr (congr_arg_heq x (hq i).symm)).symm
  rcases hcases with rfl | rfl
  · have hp (i : ↥({0} : Finset (Fin 2))) : i.val = 0 := Finset.mem_singleton.mp i.property
    have hq (i : ↥({0} : Finset (Fin 2))ᶜ) : i.val = 1 := by
      have := Finset.mem_singleton.not.mp (Finset.mem_compl.mp i.property); omega
    exact ⟨Fin.cons (fun z ↦ a (fun i ↦ cast (congrArg X (hp i).symm) z))
      (Fin.cons (fun z ↦ b (fun i ↦ cast (congrArg X (hq i).symm) z)) finZeroElim),
      fun x ↦ by rw [hT x, Fin.prod_univ_two]; exact mk {0} hp hq a b x⟩
  · have hp (i : ↥({1} : Finset (Fin 2))ᶜ) : i.val = 0 := by
      have := Finset.mem_singleton.not.mp (Finset.mem_compl.mp i.property); omega
    have hq (i : ↥({1} : Finset (Fin 2))) : i.val = 1 := Finset.mem_singleton.mp i.property
    exact ⟨Fin.cons (fun z ↦ b (fun i ↦ cast (congrArg X (hp i).symm) z))
      (Fin.cons (fun z ↦ a (fun i ↦ cast (congrArg X (hq i).symm) z)) finZeroElim), fun x ↦ by
      rw [hT x, Fin.prod_univ_two, mul_comm]
      simpa [mul_comm] using mk ({1} : Finset (Fin 2)) hq hp a b x⟩

/-! ### Tensor rank API -/

section TensorRankAPI
variable {d : ℕ} {K : Type u} {X : Fin d → Type v}

@[simp] theorem tensorRank_zero [CommSemiring K] : tensorRank (0 : (∀ i : Fin d, X i) → K) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩)

/-- A tensor-rank-one tensor has tensor rank at most `1`. -/
theorem tensorRank_of_isTensorRankOne [CommSemiring K] {T : (∀ i : Fin d, X i) → K}
    (h : IsTensorRankOne T) : tensorRank T ≤ 1 := Nat.sInf_le ⟨fun _ ↦ T, fun _ ↦ h, by simp⟩

section FiniteTensorRank
variable [CommSemiring K] [∀ i, Finite (X i)]

/-- Every tensor on finite domains of order `d ≥ 1` has finite tensor rank. -/
theorem hasTensorRankLe_of_fintype (hd : 1 ≤ d) (T : (∀ i : Fin d, X i) → K) :
    ∃ k, HasTensorRankLe k T := by
  classical
  have _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  let e := Fintype.equivFin (∀ i : Fin d, X i); let i0 : Fin d := ⟨0, hd⟩
  let a : Fin (Fintype.card (∀ i : Fin d, X i)) → ∀ i : Fin d, X i → K :=
    fun j i y ↦ (if i = i0 then T (e.symm j) else 1) * (if y = e.symm j i then 1 else 0)
  refine ⟨Fintype.card (∀ i : Fin d, X i), fun j x ↦ ∏ i, a j i (x i),
    fun j ↦ ⟨a j, fun _ ↦ rfl⟩, funext fun x ↦ ?_⟩
  simp only [Finset.sum_apply, a]
  rw [Equiv.sum_comp e.symm (g := fun idx ↦ ∏ i : Fin d,
    (if i = i0 then T idx else 1) * (if x i = idx i then 1 else 0)), Finset.sum_eq_single x]
  · simp [i0]
  · intro idx _ hne; obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi])
  · exact fun h ↦ (h (Finset.mem_univ x)).elim

/-- `tensorRank T` is achieved by a representation of length `tensorRank T`. -/
theorem hasTensorRankLe_tensorRank (hd : 1 ≤ d) (T : (∀ i : Fin d, X i) → K) :
    HasTensorRankLe (tensorRank T) T := by
  obtain ⟨k, hk⟩ := hasTensorRankLe_of_fintype hd T
  exact Nat.sInf_mem (⟨k, hk⟩ : {m | HasTensorRankLe m T}.Nonempty)

/-- For finite domains and `1 ≤ d`, `tensorRank T ≤ k` holds iff `HasTensorRankLe k T`. -/
theorem tensorRank_le_iff (hd : 1 ≤ d) {k : ℕ} {T : (∀ i : Fin d, X i) → K} :
    tensorRank T ≤ k ↔ HasTensorRankLe k T :=
  ⟨fun h ↦ hasRankLe_mono (isTensorRankOne_zero hd) h (hasTensorRankLe_tensorRank hd T),
    fun h ↦ Nat.sInf_le h⟩

/-- Tensor rank is subadditive. -/
theorem tensorRank_add_le (hd : 1 ≤ d) (S T : (∀ i : Fin d, X i) → K) :
    tensorRank (S + T) ≤ tensorRank S + tensorRank T :=
  Nat.sInf_le (hasRankLe_add (hasTensorRankLe_tensorRank hd S) (hasTensorRankLe_tensorRank hd T))

/-- Scaling a tensor does not increase its tensor rank. -/
theorem tensorRank_smul_le (hd : 1 ≤ d) (c : K) (T : (∀ i : Fin d, X i) → K) :
    tensorRank (c • T) ≤ tensorRank T :=
  sInf_rank_map_le (c • ·) (fun _ ↦ Finset.smul_sum) (fun _ ↦ isTensorRankOne_smul hd c)
    (hasTensorRankLe_tensorRank hd T)

/-- Tensor rank of a finite sum is at most the sum of tensor ranks. -/
theorem tensorRank_sum_le (hd : 1 ≤ d) {ι : Type w} (s : Finset ι)
    (f : ι → (∀ i : Fin d, X i) → K) : tensorRank (∑ a ∈ s, f a) ≤ ∑ a ∈ s, tensorRank (f a) :=
  rank_sum_le_of_subadd tensorRank tensorRank_zero (tensorRank_add_le hd) s f

/-- Pulling back a tensor along coordinate maps does not increase tensor rank. -/
theorem tensorRank_pullback_le (hd : 1 ≤ d) {Y : Fin d → Type w} (g : ∀ i, Y i → X i)
    (T : (∀ i : Fin d, X i) → K) : tensorRank (fun y ↦ T (fun i ↦ g i (y i))) ≤ tensorRank T :=
  sInf_rank_map_le (fun (S : (∀ i, X i) → K) (y : ∀ i, Y i) ↦ S (fun i ↦ g i (y i)))
    (fun _ ↦ funext fun _ ↦ by rw [Finset.sum_apply, Finset.sum_apply])
    (fun _ ⟨a, hS⟩ ↦ ⟨fun i y ↦ a i (g i y), fun _ ↦ hS _⟩) (hasTensorRankLe_tensorRank hd T)

/-- Taking a nonempty subtensor slice does not increase tensor rank. -/
theorem tensorRank_subTensorSlice_le (T : (∀ i : Fin d, X i) → K) (I : Finset (Fin d))
    (hI : I.Nonempty) (y : ∀ i : ↥Iᶜ, X i) : tensorRank (subTensorSlice T I y) ≤ tensorRank T := by
  have hd : 1 ≤ d := by obtain ⟨i, _⟩ := hI; have := i.isLt; omega
  refine sInf_rank_map_le (fun S ↦ subTensorSlice S I y)
    (fun _ ↦ funext fun _ ↦ by
      rw [subTensorSlice_apply, Finset.sum_apply, Finset.sum_apply]; simp_rw [subTensorSlice_apply])
    (fun S ⟨a, hS⟩ ↦ ?_) (hasTensorRankLe_tensorRank hd T)
  have heq : subTensorSlice S I y = (∏ i : ↥Iᶜ, a i.val (y i)) •
      (fun z ↦ ∏ k : Fin I.card, a (I.orderIsoOfFin rfl k) (z k)) := funext fun z ↦ by
    rw [subTensorSlice_apply, hS, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_prod_compl I,
      mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort Iᶜ]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [subTensorMerge_compl]
    · rw [← Finset.prod_coe_sort I, ← Equiv.prod_comp (I.orderIsoOfFin rfl).toEquiv]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        simp only [OrderIso.coe_toEquiv]; rw [subTensorMerge_orderIso]
  rw [heq]
  exact isTensorRankOne_smul hI.card_pos _ ⟨fun k v ↦ a (I.orderIsoOfFin rfl k) v, fun _ ↦ rfl⟩
end FiniteTensorRank

/-- For order `d = 2`, tensor rank equals matrix rank over any field (dependent domains). -/
theorem tensorRank_two_eq_matrix_rank_pi [Field K] {X : Fin 2 → Type v}
    [Finite (X 0)] [Finite (X 1)] (T : (∀ i : Fin 2, X i) → K) :
    tensorRank T =
      (Matrix.of fun (i : X 0) (j : X 1) ↦ T (Fin.cons i (Fin.cons j finZeroElim))).rank := by
  classical
  have _ : Fintype (X 1) := Fintype.ofFinite (X 1)
  have _ : ∀ i : Fin 2, Finite (X i) :=
    Fin.cases ‹Finite (X 0)› (Fin.cases ‹Finite (X 1)› finZeroElim)
  set M : Matrix (X 0) (X 1) K := Matrix.of fun i j ↦ T (Fin.cons i (Fin.cons j finZeroElim))
  apply le_antisymm
  · rw [← Matrix.finrank_range_mulVecLin M]
    let b := Module.finBasis K (LinearMap.range M.mulVecLin)
    have hcol (j : X 1) : M.col j ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    refine Nat.sInf_le ⟨fun t x ↦ (b t : X 0 → K) (x 0) * b.repr ⟨M.col (x 1), hcol (x 1)⟩ t,
      fun t ↦ ⟨Fin.cons (b t : X 0 → K)
        (Fin.cons (fun j ↦ b.repr ⟨M.col j, hcol j⟩ t) finZeroElim),
        fun _ ↦ by simp only [Fin.prod_univ_two, Fin.cons_zero]; rfl⟩, funext fun x ↦ ?_⟩
    have hrepr : ∑ t, b.repr ⟨M.col (x 1), hcol (x 1)⟩ t • (b t : X 0 → K) = M.col (x 1) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨M.col (x 1), hcol (x 1)⟩)
    have heval := congrFun hrepr (x 0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, M,
      Matrix.of_apply] at heval
    rw [show x = Fin.cons (x 0) (Fin.cons (x 1) finZeroElim) by funext i; fin_cases i <;> rfl,
      ← heval, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · obtain ⟨f, hf, hT⟩ := hasTensorRankLe_tensorRank (by decide : 1 ≤ 2) T; choose a ha using hf
    have hMsum : M = ∑ t : Fin (tensorRank T), Matrix.vecMulVec (a t 0) (a t 1) := by
      ext i j; simp only [M, Matrix.of_apply, hT, Finset.sum_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [ha t, Fin.prod_univ_two]; simp [Matrix.vecMulVec_apply]
    rw [hMsum]
    exact (rank_sum_le_of_subadd (fun N : Matrix (X 0) (X 1) K ↦ N.rank)
      (Matrix.rank_zero (m := X 0) (n := X 1) (R := K)) Matrix.rank_add_le Finset.univ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)

/-- Order-`2` tensor rank on `(Fin 2 → α) → K` equals `Matrix.rank (fun i j ↦ T ![i, j])`. -/
theorem tensorRank_two_eq_matrix_rank [Field K] {α : Type v} [Finite α]
    (T : (Fin 2 → α) → K) : tensorRank T = Matrix.rank (fun i j ↦ T ![i, j]) :=
  tensorRank_two_eq_matrix_rank_pi T
end TensorRankAPI

/-! ### Partition rank bridges on `Fin d` -/

section PartitionRankAPI
variable {d : ℕ} {K : Type u} {X : Fin d → Type v}

/-- Negation preserves `Function.partitionRank`. -/
theorem partitionRank_neg [CommRing K] (T : (∀ i : Fin d, X i) → K) :
    Function.partitionRank (-T) = Function.partitionRank T := by
  rw [Function.partitionRank_def, Function.partitionRank_def]; congr 1; ext k
  constructor <;> rintro ⟨m, f, hm, hf, hT⟩
  · exact ⟨m, fun j ↦ -f j, hm, fun j ↦ by simpa using isPartitionRankOne_smul (-1 : K) (hf j),
      by rw [← neg_neg T, hT, Finset.sum_neg_distrib]⟩
  · exact ⟨m, fun j ↦ -f j, hm, fun j ↦ by simpa using isPartitionRankOne_smul (-1 : K) (hf j),
      by rw [hT, Finset.sum_neg_distrib]⟩

/-- Permuting coordinates of a dependent tensor preserves `Function.partitionRank`. -/
theorem partitionRank_perm_pi [CommSemiring K] (σ : Equiv.Perm (Fin d))
    (T : (∀ i : Fin d, X (σ i)) → K) :
    Function.partitionRank (fun x : ∀ i : Fin d, X i ↦ T (fun i ↦ x (σ i))) =
      Function.partitionRank T := by
  rw [Function.partitionRank_def, Function.partitionRank_def]; congr 1; ext k; constructor
  · rintro ⟨m, f, hm, hf, hT⟩
    let g : ∀ i, X (σ (σ.symm i)) → X i := fun i z ↦ cast (congrArg X (σ.apply_symm_apply i)) z
    refine ⟨m, fun j y ↦ f j (fun i ↦ g i (y (σ.symm i))), hm,
      fun j ↦ isPartitionRankOne_comp_perm (Y := fun i ↦ X (σ i)) σ.symm g (hf j),
      funext fun y ↦ ?_⟩
    have hee : (fun i ↦ g (σ i) (y (σ.symm (σ i)))) = y := funext fun i ↦
      cast_eq_iff_heq.mpr (congr_arg_heq y (σ.symm_apply_apply i))
    simpa [hee] using congrFun hT (fun i ↦ g i (y (σ.symm i)))
  · rintro ⟨m, f, hm, hf, hT⟩
    exact ⟨m, fun j x ↦ f j (fun i ↦ x (σ i)), hm,
      fun j ↦ isPartitionRankOne_comp_perm (X := fun i ↦ X (σ i)) σ (fun _ ↦ id) (hf j),
      funext fun x ↦ by simp [hT]⟩

/-- Permuting coordinates of a tensor `T : (Fin d → α) → K` preserves `Function.partitionRank`. -/
theorem partitionRank_perm [CommSemiring K] {α : Type v} (σ : Equiv.Perm (Fin d))
    (T : (Fin d → α) → K) :
    Function.partitionRank (fun x ↦ T (x ∘ σ)) = Function.partitionRank T :=
  partitionRank_perm_pi (X := fun _ ↦ α) σ T

/-- At order `d = 2`, `Function.partitionRank` and `tensorRank` coincide unconditionally. -/
theorem partitionRank_two_eq_tensorRank [CommSemiring K] {X : Fin 2 → Type v}
    (T : (∀ i : Fin 2, X i) → K) : Function.partitionRank T = tensorRank T := by
  rw [Function.partitionRank_def, tensorRank_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, hasPartitionRankLe_fin_iff (by decide : 2 ≤ 2), HasTensorRankLe,
    isPartitionRankOne_two_iff_isTensorRankOne]

section FinitePartitionRank
variable [∀ i, Finite (X i)]

/-- Scaling a tensor does not increase `Function.partitionRank`. -/
theorem partitionRank_smul_le [CommSemiring K] (hd : 2 ≤ d) (c : K) (T : (∀ i : Fin d, X i) → K) :
    Function.partitionRank (c • T) ≤ Function.partitionRank T := by
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  obtain ⟨m, f, hm, hf, hT⟩ := Function.hasPartitionRankLe_partitionRank hcard T
  exact Function.HasPartitionRankLe.partitionRank_le
    ⟨m, fun j ↦ c • f j, hm, fun j ↦ isPartitionRankOne_smul c (hf j),
      by rw [hT, Finset.smul_sum]⟩

/-- `Function.partitionRank` is bounded above by `tensorRank` for `2 ≤ d`. -/
theorem partitionRank_le_tensorRank [CommSemiring K] (hd : 2 ≤ d) (T : (∀ i : Fin d, X i) → K) :
    Function.partitionRank T ≤ tensorRank T := by
  obtain ⟨f, hf, hT⟩ := hasTensorRankLe_tensorRank (by omega : 1 ≤ d) T
  exact Function.HasPartitionRankLe.partitionRank_le
    ⟨tensorRank T, f, le_rfl, fun j ↦ isPartitionRankOne_of_isTensorRankOne hd (hf j), hT⟩

/-- `Function.partitionRank` is subadditive under subtraction. -/
theorem partitionRank_sub_le [CommRing K] (S T : (∀ i : Fin d, X i) → K) :
    Function.partitionRank (S - T) ≤ Function.partitionRank S + Function.partitionRank T := by
  rw [sub_eq_add_neg]
  exact (Function.partitionRank_add_le S (-T)).trans (by rw [partitionRank_neg])

end FinitePartitionRank

/-- For order `d = 2`, `Function.partitionRank` equals matrix rank over any field. -/
theorem partitionRank_two_eq_matrix_rank_pi [Field K] {X : Fin 2 → Type v}
    [Finite (X 0)] [Finite (X 1)] (T : (∀ i : Fin 2, X i) → K) :
    Function.partitionRank T =
      (Matrix.of fun (i : X 0) (j : X 1) ↦ T (Fin.cons i (Fin.cons j finZeroElim))).rank := by
  rw [partitionRank_two_eq_tensorRank, tensorRank_two_eq_matrix_rank_pi]

/-- Order-`2` `Function.partitionRank` on `(Fin 2 → α) → K` equals
`Matrix.rank (fun i j ↦ T ![i, j])`. -/
theorem partitionRank_two_eq_matrix_rank [Field K] {α : Type v} [Finite α]
    (T : (Fin 2 → α) → K) : Function.partitionRank T = Matrix.rank (fun i j ↦ T ![i, j]) := by
  rw [partitionRank_two_eq_tensorRank, tensorRank_two_eq_matrix_rank]
end PartitionRankAPI

/-! ### Essential partition rank, disjoint partition rank, and the Matrix Disjoint Rank Theorem -/

section EssentialDisjoint
variable {d : ℕ} {K : Type u} {α : Type v}

/-- `V : (Fin d → α) → K` is *diagonally supported* if it vanishes on every injective tuple. -/
def IsDiagSupported [Zero K] (V : (Fin d → α) → K) : Prop :=
  ∀ x : Fin d → α, Function.Injective x → V x = 0

theorem isDiagSupported_iff [Zero K] {V : (Fin d → α) → K} :
    IsDiagSupported V ↔ ∀ x : Fin d → α, Function.Injective x → V x = 0 := Iff.rfl

@[simp] theorem isDiagSupported_zero [Zero K] :
    IsDiagSupported (0 : (Fin d → α) → K) := fun _ _ ↦ rfl

section CommSemiringED
variable [CommSemiring K]

/-- *Essential partition rank*: minimum of `Function.partitionRank (T + V)` over diagonally
supported `V`. -/
noncomputable def essentialPartitionRank (T : (Fin d → α) → K) : ℕ :=
  sInf {k | ∃ V, IsDiagSupported V ∧ Function.partitionRank (T + V) = k}

theorem essentialPartitionRank_def (T : (Fin d → α) → K) :
    essentialPartitionRank T =
      sInf {k | ∃ V, IsDiagSupported V ∧ Function.partitionRank (T + V) = k} := by
  unfold essentialPartitionRank; rfl

private lemma essential_set_nonempty (T : (Fin d → α) → K) :
    {m | ∃ V, IsDiagSupported V ∧ Function.partitionRank (T + V) = m}.Nonempty :=
  ⟨Function.partitionRank T, 0, isDiagSupported_zero, by simp⟩

/-- Essential partition rank is bounded above by partition rank. -/
theorem essentialPartitionRank_le_partitionRank (T : (Fin d → α) → K) :
    essentialPartitionRank T ≤ Function.partitionRank T := by
  rw [essentialPartitionRank_def]; exact Nat.sInf_le ⟨0, isDiagSupported_zero, by simp⟩

/-- `essentialPartitionRank T ≤ k` iff some `V` with `IsDiagSupported V` has
`Function.partitionRank (T + V) ≤ k`. -/
theorem essentialPartitionRank_le_iff {T : (Fin d → α) → K} {k : ℕ} :
    essentialPartitionRank T ≤ k ↔
      ∃ V, IsDiagSupported V ∧ Function.partitionRank (T + V) ≤ k := by
  rw [essentialPartitionRank_def]
  refine ⟨fun h ↦ ?_, fun ⟨V, hV, hle⟩ ↦ (Nat.sInf_le (s := {m | ∃ V,
    IsDiagSupported V ∧ Function.partitionRank (T + V) = m}) ⟨V, hV, rfl⟩).trans hle⟩
  obtain ⟨V, hV, hEq⟩ := Nat.sInf_mem (essential_set_nonempty T); exact ⟨V, hV, hEq.trans_le h⟩

/-- *Disjoint partition rank*: supremum of partition ranks on pairwise disjoint finite subsets. -/
noncomputable def disjointPartitionRank (T : (Fin d → α) → K) : ℕ :=
  sSup {k | ∃ X : Fin d → Finset α, Pairwise (Disjoint on X) ∧
    Function.partitionRank (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) = k}

theorem disjointPartitionRank_def (T : (Fin d → α) → K) :
    disjointPartitionRank T =
      sSup {k | ∃ X : Fin d → Finset α, Pairwise (Disjoint on X) ∧
        Function.partitionRank (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) = k} := by
  unfold disjointPartitionRank; rfl

private lemma disjoint_set_nonempty (T : (Fin d → α) → K) :
    {k | ∃ X : Fin d → Finset α, Pairwise (Disjoint on X) ∧
      Function.partitionRank (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) = k}.Nonempty :=
  ⟨_, fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty_left _, rfl⟩

private lemma disjoint_set_bddAbove [Finite α] (T : (Fin d → α) → K) :
    BddAbove {k | ∃ X : Fin d → Finset α, Pairwise (Disjoint on X) ∧
      Function.partitionRank (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) = k} :=
  ⟨Function.partitionRank T, fun _ ⟨X, _, hEq⟩ ↦
    hEq ▸ Function.partitionRank_comp_le T (fun i (u : ↥(X i)) ↦ u.val)⟩

/-- Disjoint partition rank is bounded above by essential partition rank. -/
theorem disjointPartitionRank_le_essentialPartitionRank [Finite α] (T : (Fin d → α) → K) :
    disjointPartitionRank T ≤ essentialPartitionRank T := by
  obtain ⟨V, hV, hEq⟩ := Nat.sInf_mem (essential_set_nonempty T)
  rw [← essentialPartitionRank_def] at hEq; rw [disjointPartitionRank_def]
  refine csSup_le (disjoint_set_nonempty T) fun _ ⟨X, hdisj, hX⟩ ↦ ?_
  have hrestr : (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) =
      (fun x : ∀ i, X i ↦ (T + V) (fun i ↦ (x i).val)) := funext fun x ↦ by
    have hinj : Function.Injective (fun i ↦ (x i).val) := fun i j hij ↦ by
      by_contra hneij; have hij' : (x i).val = (x j).val := hij
      exact Finset.disjoint_left.mp (hdisj hneij) (x i).property (hij' ▸ (x j).property)
    simp [hV _ hinj]
  rw [← hX, hrestr, ← hEq]
  exact Function.partitionRank_comp_le (T + V) (fun i (u : ↥(X i)) ↦ u.val)

/-- `k ≤ disjointPartitionRank T` iff some pairwise disjoint `X : Fin d → Finset α` gives
restriction partition rank at least `k`. -/
theorem le_disjointPartitionRank_iff [Finite α] {T : (Fin d → α) → K} {k : ℕ} :
    k ≤ disjointPartitionRank T ↔
      ∃ X : Fin d → Finset α, Pairwise (Disjoint on X) ∧
        k ≤ Function.partitionRank (fun x : ∀ i, X i ↦ T (fun i ↦ (x i).val)) := by
  have hbdd := disjoint_set_bddAbove T; rw [disjointPartitionRank_def]
  refine ⟨fun hk ↦ ?_, fun ⟨X, hdisj, hle⟩ ↦ hle.trans (le_csSup hbdd ⟨X, hdisj, rfl⟩)⟩
  obtain ⟨X, hdisj, hEq⟩ := Nat.sSup_mem (disjoint_set_nonempty T) hbdd
  exact ⟨X, hdisj, hk.trans_eq hEq.symm⟩
end CommSemiringED

/-- **Matrix Disjoint Rank Theorem**: If every diagonal shift `A + Matrix.diagonal D` of
`A : Matrix α α K` over a field `K` has rank at least `k`, then there exist disjoint
`X, Y : Finset α` with `k ≤ 3 * (A.submatrix (↑ : X → α) (↑ : Y → α)).rank`. -/
theorem matrix_exists_disjoint_submatrix_rank_ge [Field K] [Finite α] [DecidableEq α]
    (A : Matrix α α K) (k : ℕ) (h : ∀ D : α → K, k ≤ (A + Matrix.diagonal D).rank) :
    ∃ X Y : Finset α, Disjoint X Y ∧
      k ≤ 3 * (A.submatrix (Subtype.val : X → α) (Subtype.val : Y → α)).rank := by
  have _ : Fintype α := Fintype.ofFinite α
  let S : Finset (Finset α × Finset α) := Finset.univ.filter (fun p ↦ Disjoint p.1 p.2)
  obtain ⟨⟨X0, Y0⟩, hmem, hmax⟩ := Finset.exists_max_image S
    (fun p ↦ (A.submatrix (Subtype.val : p.1 → α) (Subtype.val : p.2 → α)).rank)
    ⟨(∅, ∅), by simp [S]⟩
  have hdisj0 : Disjoint X0 Y0 := (Finset.mem_filter.mp hmem).2
  set A0 : Matrix X0 Y0 K := A.submatrix (Subtype.val : X0 → α) (Subtype.val : Y0 → α) with hA0
  set r := A0.rank with hr
  obtain ⟨f0, g0, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl A0.rank)
  let f : Fin r → α := Subtype.val ∘ f0; let g : Fin r → α := Subtype.val ∘ g0
  let M : Matrix (Fin r) (Fin r) K := A.submatrix f g
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let X' : Finset α := Finset.univ.image f; let Y' : Finset α := Finset.univ.image g
  have hdisj' : Disjoint X' Y' := hdisj0.mono
    (fun _ ha ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact (f0 i).property)
    (fun _ ha ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha; exact (g0 j).property)
  let B : Matrix α α K := A.submatrix id g * M⁻¹ * A.submatrix f id
  have hB_rank : B.rank ≤ r := (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_left _ _).trans <|
      (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin r)
  have hB_row (i : Fin r) (b : α) : B (f i) b = A (f i) b := by
    change ((A.submatrix id g * M⁻¹) * A.submatrix f id) (f i) b = A (f i) b; rw [Matrix.mul_apply]
    have hrow (s : Fin r) : (A.submatrix id g * M⁻¹) (f i) s = (1 : Matrix _ _ K) i s := by
      rw [Matrix.mul_apply, ← Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_apply]; rfl
    simp_rw [hrow, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]; rfl
  have hB_col (a : α) (j : Fin r) : B a (g j) = A a (g j) := by
    change (A.submatrix id g * M⁻¹ * A.submatrix f id) a (g j) = A a (g j)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol (s : Fin r) : (M⁻¹ * A.submatrix f id) s (g j) = (1 : Matrix _ _ K) s j := by
      rw [Matrix.mul_apply, ← Matrix.nonsing_inv_mul M hM_unit, Matrix.mul_apply]; rfl
    simp_rw [hcol, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]; rfl
  have hB_off (a b : α) (hab : a ≠ b) (haX : a ∉ X') (haY : a ∉ Y')
      (hbX : b ∉ X') (hbY : b ∉ Y') : B a b = A a b := by
    let X1 := insert a X'; let Y1 := insert b Y'
    have hdisj1 : Disjoint X1 Y1 := Finset.disjoint_insert_left.mpr
      ⟨by simp [Y1, hab, haY], Finset.disjoint_insert_right.mpr ⟨hbX, hdisj'⟩⟩
    let r1 : Fin r ⊕ Unit → X1 :=
      Sum.elim (fun i ↦ ⟨f i, by simp [X1, X']⟩) (fun _ ↦ ⟨a, Finset.mem_insert_self a X'⟩)
    let c1 : Fin r ⊕ Unit → Y1 :=
      Sum.elim (fun j ↦ ⟨g j, by simp [Y1, Y']⟩) (fun _ ↦ ⟨b, Finset.mem_insert_self b Y'⟩)
    let N := Matrix.fromBlocks M (A.submatrix f (fun _ : Unit ↦ b))
      (A.submatrix (fun _ : Unit ↦ a) g) (A.submatrix (fun _ : Unit ↦ a) (fun _ : Unit ↦ b))
    have hN_rank : N.rank ≤ r := by
      rw [show N = (A.submatrix (Subtype.val : X1 → α)
          (Subtype.val : Y1 → α)).submatrix r1 c1 by ext i j; cases i <;> cases j <;> rfl]
      exact (Matrix.rank_submatrix_le _ r1 c1).trans
        (hmax (X1, Y1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj1⟩))
    have hN_det : N.det = 0 := by
      by_contra hne; have hfull := Matrix.rank_of_det_ne_zero hne
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hfull; omega
    have _ : Invertible M := ((Matrix.isUnit_iff_isUnit_det M).mpr hM_unit).invertible
    have hschur := hN_det ▸ Matrix.det_fromBlocks₁₁ M (A.submatrix f (fun _ : Unit ↦ b))
      (A.submatrix (fun _ : Unit ↦ a) g) (A.submatrix (fun _ : Unit ↦ a) (fun _ : Unit ↦ b))
    have hdet_unit := (mul_eq_zero.mp hschur.symm).resolve_left hdet
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.invOf_eq_nonsing_inv M] at hdet_unit
    exact (sub_eq_zero.mp hdet_unit).symm
  let D : α → K := fun a ↦ B a a - A a a; let E : Matrix α α K := A + Matrix.diagonal D - B
  have hE_supp (a b : α) (ha : a ∉ Y') (hb : b ∉ X') : E a b = 0 := by
    by_cases hab : a = b
    · subst hab; simp [E, D]
    · simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab, add_zero]
      by_cases haX : a ∈ X'
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haX; rw [hB_row i b, sub_self]
      · by_cases hbY : b ∈ Y'
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbY; rw [hB_col a j, sub_self]
        · rw [hB_off a b hab haX ha hb hbY, sub_self]
  let E1 : Matrix α α K := Matrix.of fun a b ↦ if a ∈ Y' then E a b else 0
  let E2 : Matrix α α K := Matrix.of fun a b ↦ if a ∈ Y' then 0 else E a b
  have hdecomp : A + Matrix.diagonal D = B + (E1 + E2) := by
    ext a b; by_cases ha : a ∈ Y' <;> simp [E, E1, E2, ha]
  have hE1_rank : E1.rank ≤ r := (E1.rank_le_card_of_support_subset Y' fun a ha ↦ by
    by_contra hna; apply ha; funext b; simp [E1, Finset.mem_coe.not.mp hna]).trans
    (Finset.card_image_le.trans (by simp))
  have hE2_rank : E2.rank ≤ r := by
    rw [← Matrix.rank_transpose]
    exact (E2ᵀ.rank_le_card_of_support_subset X' fun b hb ↦ by
      by_contra hnb; apply hb; funext a
      by_cases ha : a ∈ Y' <;> simp [E2, ha, hE_supp a b _ (Finset.mem_coe.not.mp hnb)]).trans
      (Finset.card_image_le.trans (by simp))
  refine ⟨X0, Y0, hdisj0, ?_⟩; have hk := hdecomp ▸ h D
  have hsum := (Matrix.rank_add_le B _).trans (Nat.add_le_add_left (Matrix.rank_add_le E1 E2) _)
  rw [← hA0, ← hr]; omega

/-- For order-`2` tensors over a field, `essentialPartitionRank T ≤ 3 * disjointPartitionRank T`. -/
theorem essentialPartitionRank_two_le_three_mul_disjointPartitionRank [Field K] [Finite α]
    (T : (Fin 2 → α) → K) : essentialPartitionRank T ≤ 3 * disjointPartitionRank T := by
  classical
  have _ : Fintype α := Fintype.ofFinite α; let A : Matrix α α K := Matrix.of fun i j ↦ T ![i, j]
  have hdiag (D : α → K) : essentialPartitionRank T ≤ (A + Matrix.diagonal D).rank := by
    let V : (Fin 2 → α) → K := fun x ↦ if x 0 = x 1 then D (x 0) else 0
    have hV : IsDiagSupported V := fun x hx ↦ by
      simp [V, show x 0 ≠ x 1 from fun h ↦ by have : (0 : Fin 2) = 1 := hx h; omega]
    rw [← show Function.partitionRank (T + V) = (A + Matrix.diagonal D).rank by
      rw [partitionRank_two_eq_matrix_rank]
      exact congrArg Matrix.rank (by ext i j; by_cases hij : i = j <;> simp [A, V, hij]),
      essentialPartitionRank_def]
    exact Nat.sInf_le ⟨V, hV, rfl⟩
  obtain ⟨X, Y, hXY, hbound⟩ :=
    matrix_exists_disjoint_submatrix_rank_ge A (essentialPartitionRank T) hdiag
  let Z : Fin 2 → Finset α := ![X, Y]
  have hZ : Pairwise (Disjoint on Z) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hXY | exact hXY.symm
  have hle : (A.submatrix (Subtype.val : X → α) (Subtype.val : Y → α)).rank ≤
      disjointPartitionRank T :=
    le_disjointPartitionRank_iff.mpr ⟨Z, hZ, le_of_eq <| by
      rw [partitionRank_two_eq_matrix_rank_pi]; congr 1; ext i j
      exact congrArg T (funext fun k ↦ by fin_cases k <;> rfl)⟩
  omega
end EssentialDisjoint

/-! ### Unconditional order-$2$ disjoint-minor and slice-to-tensor-rank bounds -/

section OrderTwoBounds

/-- Unconditional order-`2` disjoint-rank minors bound with `Λ l = 3 * l`: if an order-`2` tensor
`T : (Fin 2 → α) → K` over a field `K` satisfies `3 * l ≤ essentialPartitionRank T`, then
`l ≤ disjointPartitionRank T`. -/
theorem disjointRankMinors_two {K : Type u} [Field K] {α : Type v} [Finite α]
    (l : ℕ) (T : (Fin 2 → α) → K) (h : 3 * l ≤ essentialPartitionRank T) :
    l ≤ disjointPartitionRank T := by
  have hle := essentialPartitionRank_two_le_three_mul_disjointPartitionRank T; omega

/-- Unconditional order-`2` slice-to-tensor-rank bound: if `Function.partitionRank T ≤ l` on an
order-`2` tensor `T`, then `tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ 2)`. -/
theorem slicePartitionToTensorRank_two {K : Type u} [CommSemiring K] {X : Fin 2 → Type v}
    (T : (∀ i, X i) → K) (l : ℕ) (hpr : Function.partitionRank T ≤ l) :
    tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ 2) := by
  rw [← partitionRank_two_eq_tensorRank]
  have h1 : l ≤ 4 * l ^ 3 :=
    (Nat.le_self_pow (by decide) l).trans (Nat.le_mul_of_pos_left _ (by decide))
  exact (hpr.trans h1).trans (Nat.le_self_pow (by decide) _)

end OrderTwoBounds

end TensorRank
