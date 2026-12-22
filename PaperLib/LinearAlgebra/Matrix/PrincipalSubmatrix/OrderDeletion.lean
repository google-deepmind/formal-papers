/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.PrincipalSubmatrix.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Order-Preserving Deletion of Rows and Columns in Principal Submatrices

This module formalizes the order-preserving deletion of `k` rows and columns indexed by a strict
order embedding `s : Fin k ↪o Fin n` from a square matrix `A : Matrix (Fin n) (Fin n) R` over an
arbitrary type `R : Type*`, under standard Lean axioms. It constructs the complementary strict
order embedding `Matrix.deleteOrderEmb`, defines the resulting `(n - k) × (n - k)` principal
submatrix `Matrix.deleteOrderPrincipal` directly via `Matrix.submatrix`, establishes specialization
lemmas for `k = 0` and `k = 1` (deleting the first or last index), and bridges the construction to
`Matrix.principalSubmatrix`, `Matrix.principalMinor`, and `Matrix.IsHermitian`.

## Main declarations

- `Matrix.deleteOrderEmb`, `Matrix.deleteOrderEmb_def`, `Matrix.deleteOrderEmb_strictMono`,
  `Matrix.deleteOrderEmb_notMem_range`, `Matrix.deleteOrderEmb_mem_compl`: the strict order
  embedding `Fin (n - k) ↪o Fin n` enumerating the complement of `Set.range s` in ascending order.
- `Matrix.deleteOrderEmb_zero`, `Matrix.deleteOrderEmb_singleton_zero`,
  `Matrix.deleteOrderEmb_singleton_last`: explicit formulas for `deleteOrderEmb` when `k = 0` or
  `k = 1` (deleting index `0` or index `n - 1`).
- `Matrix.deleteOrderPrincipal`, `Matrix.deleteOrderPrincipal_def`,
  `Matrix.deleteOrderPrincipal_apply`: the `(n - k) × (n - k)` principal submatrix obtained by
  deleting rows and columns along `s`.
- `Matrix.deleteOrderPrincipal_eq_reindex_principalSubmatrix`,
  `Matrix.det_deleteOrderPrincipal_eq_principalMinor`, `Matrix.deleteOrderPrincipal_isHermitian`:
  reindexing equivalence with `Matrix.principalSubmatrix`, determinant identity with
  `Matrix.principalMinor`, and preservation of `Matrix.IsHermitian`.

## References

* Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei, *The eigenvectors-eigenvalues identity and Sun's
  conjectures on determinants and permanents*, arXiv:2206.02592 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Matrix

private lemma card_sdiff_image_orderEmb {n k : ℕ} (s : Fin k ↪o Fin n) :
    (Finset.univ \ Finset.univ.image s).card = n - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ s.injective, Finset.card_univ,
    Fintype.card_fin]

/-- The strict order embedding `Fin (n - k) ↪o Fin n` enumerating in ascending order the indices
not lying in the image of `s : Fin k ↪o Fin n`. -/
@[expose]
noncomputable def deleteOrderEmb {n k : ℕ} (s : Fin k ↪o Fin n) : Fin (n - k) ↪o Fin n :=
  (Finset.univ \ Finset.univ.image s).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ s.injective, Finset.card_univ,
      Fintype.card_fin])

/-- Definitional characterization of `deleteOrderEmb` as `Finset.orderEmbOfFin` on the
complement of `Finset.univ.image s`. -/
theorem deleteOrderEmb_def {n k : ℕ} (s : Fin k ↪o Fin n) :
    deleteOrderEmb s =
      (Finset.univ \ Finset.univ.image s).orderEmbOfFin (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_image_of_injective _ s.injective, Finset.card_univ,
          Fintype.card_fin]) :=
  rfl

/-- `deleteOrderEmb s` is strictly monotone. -/
theorem deleteOrderEmb_strictMono {n k : ℕ} (s : Fin k ↪o Fin n) :
    StrictMono (deleteOrderEmb s) :=
  (deleteOrderEmb s).strictMono

/-- Every index in the range of `deleteOrderEmb s` lies in the complementary finset
`Finset.univ \ Finset.univ.image s`. -/
theorem deleteOrderEmb_mem_compl {n k : ℕ} (s : Fin k ↪o Fin n) (i : Fin (n - k)) :
    deleteOrderEmb s i ∈ (Finset.univ \ Finset.univ.image s) := by
  rw [deleteOrderEmb_def]
  exact Finset.orderEmbOfFin_mem _ (card_sdiff_image_orderEmb s) i

/-- Every index in the range of `deleteOrderEmb s` avoids `Set.range s`. -/
theorem deleteOrderEmb_notMem_range {n k : ℕ} (s : Fin k ↪o Fin n) (i : Fin (n - k)) :
    deleteOrderEmb s i ∉ Set.range s := by
  have hmem := deleteOrderEmb_mem_compl s i
  rw [Finset.mem_sdiff, Finset.mem_image] at hmem
  rintro ⟨j, hj⟩
  exact hmem.2 ⟨j, Finset.mem_univ j, hj⟩

/-- Deleting `0` rows and columns yields the identity embedding on `Fin n`. -/
theorem deleteOrderEmb_zero {n : ℕ} (s : Fin 0 ↪o Fin n) (i : Fin (n - 0)) :
    deleteOrderEmb s i = i := by
  let f : Fin (n - 0) ↪o Fin n := ⟨⟨id, fun _ _ h ↦ h⟩, Iff.rfl⟩
  have hemb : deleteOrderEmb s = f := by
    rw [deleteOrderEmb_def]
    refine (Finset.orderEmbOfFin_unique' _ fun j ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨Finset.mem_univ _, fun ⟨a, _, _⟩ ↦ Fin.elim0 a⟩
  rw [hemb]
  rfl

/-- Deleting index `0` from `Fin n` (`0 < n`) shifts each surviving index `i : Fin (n - 1)` to
`i + 1`. -/
theorem deleteOrderEmb_singleton_zero {n : ℕ} (hn : 0 < n) (s : Fin 1 ↪o Fin n)
    (hs : s ⟨0, Nat.one_pos⟩ = ⟨0, hn⟩) (i : Fin (n - 1)) :
    (deleteOrderEmb s i : ℕ) = i.val + 1 := by
  let f : Fin (n - 1) ↪o Fin n :=
    ⟨⟨fun j ↦ ⟨j.val + 1, by have := j.isLt; omega⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩,
      fun {a b} ↦ by change a.val + 1 ≤ b.val + 1 ↔ a.val ≤ b.val; omega⟩
  have hemb : deleteOrderEmb s = f := by
    rw [deleteOrderEmb_def]
    refine (Finset.orderEmbOfFin_unique' _ fun j ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_image]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨a, _, ha⟩
    have ha0 : a = ⟨0, Nat.one_pos⟩ := Subsingleton.elim a _
    rw [ha0, hs] at ha
    have hval := congrArg Fin.val ha
    change 0 = j.val + 1 at hval
    omega
  rw [hemb]
  rfl

/-- Deleting the last index `n - 1` from `Fin n` (`0 < n`) acts as `Fin.castLE`. -/
theorem deleteOrderEmb_singleton_last {n : ℕ} (hn : 0 < n) (s : Fin 1 ↪o Fin n)
    (hs : s ⟨0, Nat.one_pos⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (i : Fin (n - 1)) :
    deleteOrderEmb s i = Fin.castLE (Nat.sub_le n 1) i := by
  let f : Fin (n - 1) ↪o Fin n :=
    ⟨⟨Fin.castLE (Nat.sub_le n 1), Fin.castLE_injective _⟩,
      fun {a b} ↦ Fin.castLE_le_castLE_iff (Nat.sub_le n 1)⟩
  have hemb : deleteOrderEmb s = f := by
    rw [deleteOrderEmb_def]
    refine (Finset.orderEmbOfFin_unique' _ fun j ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_image]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨a, _, ha⟩
    have ha0 : a = ⟨0, Nat.one_pos⟩ := Subsingleton.elim a _
    rw [ha0, hs] at ha
    have hval := congrArg Fin.val ha
    change n - 1 = j.val at hval
    have hj := j.isLt
    omega
  rw [hemb]
  rfl

/-- Principal `(n - k) × (n - k)` submatrix of `A : Matrix (Fin n) (Fin n) R` obtained by
deleting the rows and columns indexed by `s : Fin k ↪o Fin n` while preserving index order. -/
@[expose]
noncomputable def deleteOrderPrincipal {R : Type*} {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪o Fin n) :
    Matrix (Fin (n - k)) (Fin (n - k)) R :=
  A.submatrix (deleteOrderEmb s) (deleteOrderEmb s)

/-- Definitional characterization of `deleteOrderPrincipal` as `Matrix.submatrix` along
`deleteOrderEmb s`. -/
theorem deleteOrderPrincipal_def {R : Type*} {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪o Fin n) :
    A.deleteOrderPrincipal s = A.submatrix (deleteOrderEmb s) (deleteOrderEmb s) :=
  rfl

/-- Entrywise evaluation of `deleteOrderPrincipal`. -/
@[simp]
theorem deleteOrderPrincipal_apply {R : Type*} {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪o Fin n) (i j : Fin (n - k)) :
    A.deleteOrderPrincipal s i j = A (deleteOrderEmb s i) (deleteOrderEmb s j) :=
  rfl

private lemma card_compl_range_eq {n k : ℕ} (s : Fin k ↪o Fin n)
    [Fintype ↥((Set.range s)ᶜ)] :
    Fintype.card ↥((Set.range s)ᶜ) = n - k := by
  rw [Fintype.card_of_subtype (Finset.univ \ Finset.univ.image s) (fun x ↦ by simp),
    card_sdiff_image_orderEmb]

/-- `A.deleteOrderPrincipal s` is the reindexing of `A.principalSubmatrix ((Set.range s)ᶜ)` via a
canonical equivalence `↥((Set.range s)ᶜ) ≃ Fin (n - k)` whose inverse sends `i` to
`deleteOrderEmb s i`. -/
theorem deleteOrderPrincipal_eq_reindex_principalSubmatrix {R : Type*} {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪o Fin n) :
    ∃ e : ↥((Set.range s)ᶜ) ≃ Fin (n - k),
      (∀ i : Fin (n - k), (e.symm i : Fin n) = deleteOrderEmb s i) ∧
        A.deleteOrderPrincipal s = (A.principalSubmatrix (Set.range s)ᶜ).reindex e e := by
  classical
  let g : Fin (n - k) → ↥((Set.range s)ᶜ) :=
    fun i ↦ ⟨deleteOrderEmb s i, deleteOrderEmb_notMem_range s i⟩
  have hg_inj : Function.Injective g := fun _ _ hij ↦
    (deleteOrderEmb s).injective (Subtype.mk.inj hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, card_compl_range_eq]⟩
  let e : ↥((Set.range s)ᶜ) ≃ Fin (n - k) := (Equiv.ofBijective g hg_bij).symm
  refine ⟨e, fun i ↦ rfl, ?_⟩
  ext i j
  rw [deleteOrderPrincipal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Matrix.principalSubmatrix_apply A (Set.range s)ᶜ (e.symm i) (e.symm j)).symm

/-- The determinant of `A.deleteOrderPrincipal s` equals the principal minor of `A` on the
complementary finset `Finset.univ \ Finset.univ.image s`. -/
theorem det_deleteOrderPrincipal_eq_principalMinor {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Fin k ↪o Fin n) :
    (A.deleteOrderPrincipal s).det = A.principalMinor (Finset.univ \ Finset.univ.image s) := by
  let t : Finset (Fin n) := Finset.univ \ Finset.univ.image s
  let g : Fin (n - k) → ↥t := fun i ↦ ⟨deleteOrderEmb s i, deleteOrderEmb_mem_compl s i⟩
  have hg_inj : Function.Injective g := fun _ _ hij ↦
    (deleteOrderEmb s).injective (Subtype.mk.inj hij)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, card_sdiff_image_orderEmb]⟩
  let e : ↥t ≃ Fin (n - k) := (Equiv.ofBijective g hg_bij).symm
  have he : A.deleteOrderPrincipal s = (A.finsetPrincipalSubmatrix t).reindex e e := by
    ext i j
    rw [deleteOrderPrincipal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Matrix.finsetPrincipalSubmatrix_apply A t (e.symm i) (e.symm j)).symm
  rw [he, Matrix.det_reindex_self, Matrix.det_finsetPrincipalSubmatrix_eq_principalMinor]

/-- Order-preserving principal submatrix deletion preserves `Matrix.IsHermitian`. -/
theorem deleteOrderPrincipal_isHermitian {R : Type*} [Star R] {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsHermitian) (s : Fin k ↪o Fin n) :
    (A.deleteOrderPrincipal s).IsHermitian := by
  rw [deleteOrderPrincipal_def]
  exact hA.submatrix (deleteOrderEmb s)

end Matrix
