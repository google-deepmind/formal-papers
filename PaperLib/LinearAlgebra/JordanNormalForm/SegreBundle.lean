/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.CanonicalData

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.End.JordanChain.Partition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Segre Characteristics and Jordan Matrix Bundles

This module develops spectral Jordan partitions, Segre characteristics, and Jordan bundles over
canonical Jordan data `Matrix.JordanForm` and square matrices over fields:

1. **Distinct eigenvalues and per-eigenvalue block partitions**: `Matrix.distinctEigenvalues`
   (characteristic-polynomial root set), `Matrix.eigenvalueBlockSizes` (non-increasing Jordan
   partition attached to a scalar via `Module.End.jordanPartition`), invariance under `GL (Fin n) K`
   conjugation, and explicit evaluations on `J.toMatrix`.
2. **Segre characteristics and Jordan bundles (`Matrix.segreCharacteristic`,
   `Matrix.jordanBundle`)**: similarity-invariant multiset of non-increasing Jordan partitions
   across distinct eigenvalues, equivalence-class and orbit-union laws, and matched-Jordan-form
   characterizations (`exists_replaceEigenval_conj_of_mem_jordanBundle{_of_splits}`,
   `mem_jordanBundle_toMatrix_iff`, `jordanBundle_toMatrix_eq_iUnion_orbit`).
3. **Low-dimensional bundle witnesses**: uniform bundle membership of `upperJordanBlock k μ`,
   non-membership separating `upperJordanBlock 2 0` from `0`, and bundle membership without
   `GL (Fin 2) K` conjugacy in characteristic zero.

## Main declarations

* `Matrix.distinctEigenvalues`, `Matrix.distinctEigenvalues_eq_toFinset`,
  `Matrix.mem_distinctEigenvalues_iff_isRoot`, `Matrix.mem_distinctEigenvalues_iff`,
  `Matrix.mem_distinctEigenvalues_iff_exists_eigenvector`, `Matrix.distinctEigenvalues_conj`,
  `Matrix.distinctEigenvalues_toMatrix`, `Matrix.card_distinctEigenvalues_toMatrix`.
* `Matrix.eigenvalueBlockSizes`, `Matrix.eigenvalueBlockSizes_eq_of_rank_eq`,
  `Matrix.eigenvalueBlockSizes_conj`, `Matrix.eigenvalueBlockSizes_toMatrix_eigenval`.
* `Matrix.segreCharacteristic`, `Matrix.segreCharacteristic_def`, `Matrix.card_segreCharacteristic`,
  `Matrix.segreCharacteristic_conj`, `Matrix.segreCharacteristic_conjAct_smul`,
  `Matrix.segreCharacteristic_toMatrix`.
* `Matrix.jordanBundle`, `Matrix.jordanBundle_def`, `Matrix.mem_jordanBundle_iff`,
  `Matrix.self_mem_jordanBundle`, `Matrix.mem_jordanBundle_comm`, `Matrix.jordanBundle_eq_iff_mem`,
  `Matrix.conj_mem_jordanBundle_iff`, `Matrix.orbit_subset_jordanBundle`,
  `Matrix.jordanBundle_eq_biUnion_orbit`, `Matrix.card_distinctEigenvalues_of_mem_jordanBundle`,
  `Matrix.replaceEigenval_toMatrix_mem_jordanBundle`,
  `Matrix.exists_replaceEigenval_conj_of_mem_jordanBundle_of_splits`,
  `Matrix.exists_replaceEigenval_conj_of_mem_jordanBundle`, `Matrix.mem_jordanBundle_toMatrix_iff`,
  `Matrix.jordanBundle_toMatrix_eq_iUnion_orbit`.
* `Matrix.upperJordanBlock_mem_jordanBundle`,
  `Matrix.upperJordanBlock_two_zero_notMem_jordanBundle_zero`,
  `Matrix.upperJordanBlock_two_zero_mem_jordanBundle_and_not_conj`.

## References

* Andrii Dmytryshyn, *Versal deformations: A tool of linear algebra*, arXiv:2312.14910 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped Matrix

namespace Matrix

section FieldSegre

variable {K : Type*} [Field K] {n : ℕ}

/-- The finite set of distinct characteristic roots (eigenvalues) of `A : Matrix (Fin n) (Fin n) K`.
-/
noncomputable def distinctEigenvalues (A : Matrix (Fin n) (Fin n) K) : Finset K := by
  classical exact A.charpoly.roots.toFinset

/-- Explicit `toFinset` form of `Matrix.distinctEigenvalues` when `[DecidableEq K]` is present. -/
theorem distinctEigenvalues_eq_toFinset [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) :
    A.distinctEigenvalues = A.charpoly.roots.toFinset := by ext μ; simp [distinctEigenvalues]

/-- A scalar `μ ∈ K` belongs to `A.distinctEigenvalues` iff `μ` is a root of `A.charpoly`. -/
theorem mem_distinctEigenvalues_iff_isRoot {A : Matrix (Fin n) (Fin n) K} {μ : K} :
    μ ∈ A.distinctEigenvalues ↔ A.charpoly.IsRoot μ := by
  simp [distinctEigenvalues, A.charpoly_monic.ne_zero]

@[simp, grind =]
theorem mem_distinctEigenvalues_iff {A : Matrix (Fin n) (Fin n) K} {μ : K} :
    μ ∈ A.distinctEigenvalues ↔ ¬ IsUnit (A - μ • 1) := by
  rw [mem_distinctEigenvalues_iff_isRoot, ← mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, ← neg_sub A (μ • 1), IsUnit.neg_iff]

/-- Membership in `A.distinctEigenvalues` is equivalent to the existence of a nonzero eigenvector
`v` with `A *ᵥ v = μ • v`. -/
theorem mem_distinctEigenvalues_iff_exists_eigenvector {A : Matrix (Fin n) (Fin n) K} {μ : K} :
    μ ∈ A.distinctEigenvalues ↔ ∃ v : Fin n → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_distinctEigenvalues_iff_isRoot, ← mem_spectrum_iff_isRoot_charpoly,
    mem_spectrum_iff_exists_mulVec_eq_smul]

/-- Conjugation by `S ∈ GL (Fin n) K` preserves `Matrix.distinctEigenvalues`. -/
theorem distinctEigenvalues_conj (S : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    ((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K)).distinctEigenvalues =
      A.distinctEigenvalues := by
  have hcp : ((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K)).charpoly = A.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, one_mul]
  ext μ; rw [mem_distinctEigenvalues_iff_isRoot, mem_distinctEigenvalues_iff_isRoot, hcp]

@[simp]
theorem distinctEigenvalues_toMatrix (J : JordanForm K n) :
    J.toMatrix.distinctEigenvalues = Finset.map ⟨J.eigenval, J.injective_eigenval⟩ Finset.univ := by
  ext μ
  simp only [mem_distinctEigenvalues_iff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun hnot ↦ ?_, fun ⟨i, hi⟩ hu ↦ ?_⟩
  · by_contra hmem
    have hrank := J.rank_toMatrix_sub_smul_pow_of_notMem_range (fun ⟨i, hi⟩ ↦ hmem ⟨i, hi⟩) 1
    rw [pow_one] at hrank
    exact hnot (mulVec_injective_iff_isUnit.mp
      ((rank_eq_card_iff_mulVec_injective _).mp (by simpa using hrank)))
  · subst hi
    have hrank : ((J.toMatrix - J.eigenval i • (1 : Matrix (Fin n) (Fin n) K)) ^ 1).rank = n := by
      rw [pow_one]
      simpa using (rank_eq_card_iff_mulVec_injective _).mpr (mulVec_injective_iff_isUnit.mpr hu)
    exact (J.mem_range_eigenval_iff_rank_lt (J.eigenval i)).mp ⟨i, rfl⟩ |>.ne hrank

/-- The number of distinct eigenvalues of `J.toMatrix` equals `J.r`. -/
theorem card_distinctEigenvalues_toMatrix (J : JordanForm K n) :
    J.toMatrix.distinctEigenvalues.card = J.r := by simp

private def restrictMaxGenSub (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.End K (Module.End.maxGenEigenspace A.toLin' μ) :=
  (A.toLin' - algebraMap K (Module.End K (Fin n → K)) μ).restrict fun _ hx ↦
    Module.End.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes A.toLin' μ) μ hx

private lemma isNilpotent_restrictMaxGenSub (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    IsNilpotent (restrictMaxGenSub A μ) :=
  Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap A.toLin' μ _

/-- Non-increasing list of Jordan block sizes of `A` attached to scalar `μ : K`. -/
noncomputable def eigenvalueBlockSizes (A : Matrix (Fin n) (Fin n) K) (μ : K) : List ℕ :=
  ((Module.End.jordanPartition (restrictMaxGenSub A μ)
    (isNilpotent_restrictMaxGenSub A μ)).parts).sort (· ≥ ·)

private lemma restrictMaxGenSub_pow_coe (A : Matrix (Fin n) (Fin n) K) (μ : K) (d : ℕ)
    (x : Module.End.maxGenEigenspace A.toLin' μ) :
    (((restrictMaxGenSub A μ ^ d) x : Module.End.maxGenEigenspace A.toLin' μ) : Fin n → K) =
      (((A - μ • 1) ^ d).mulVecLin) x.val := by
  have h1 : (((restrictMaxGenSub A μ ^ d) x : Module.End.maxGenEigenspace A.toLin' μ) :
      Fin n → K) = ((A.toLin' - μ • (1 : Module.End K (Fin n → K))) ^ d) x.val := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change (A.toLin' - algebraMap K (Module.End K (Fin n → K)) μ)
        (((restrictMaxGenSub A μ ^ d) x : _) : Fin n → K) = _
      rw [ih, Algebra.algebraMap_eq_smul_one]
  have hpow : ((A - μ • 1) ^ d).mulVecLin =
      (A.toLin' - μ • (1 : Module.End K (Fin n → K))) ^ d := by
    change toLinAlgEquiv' ((A - μ • 1) ^ d) = _; rw [map_pow, map_sub, map_smul, map_one]; rfl
  rw [hpow, h1]

private lemma finrank_ker_restrictMaxGenSub_pow (A : Matrix (Fin n) (Fin n) K) (μ : K) (d : ℕ) :
    Module.finrank K (LinearMap.ker (restrictMaxGenSub A μ ^ d)) = n - ((A - μ • 1) ^ d).rank := by
  have hpow : ((A - μ • 1) ^ d).mulVecLin =
      (A.toLin' - μ • (1 : Module.End K (Fin n → K))) ^ d := by
    change toLinAlgEquiv' ((A - μ • 1) ^ d) = _; rw [map_pow, map_sub, map_smul, map_one]; rfl
  have hmem_max {v : Fin n → K} (hv : v ∈ LinearMap.ker (((A - μ • 1) ^ d).mulVecLin)) :
      v ∈ Module.End.maxGenEigenspace A.toLin' μ := by
    rw [Module.End.mem_maxGenEigenspace]; exact ⟨d, hpow ▸ LinearMap.mem_ker.mp hv⟩
  let e : LinearMap.ker (restrictMaxGenSub A μ ^ d) ≃ₗ[K]
      LinearMap.ker (((A - μ • 1) ^ d).mulVecLin) :=
    { toFun z := ⟨z.val.val, by
        rw [LinearMap.mem_ker, ← restrictMaxGenSub_pow_coe]
        exact congrArg Subtype.val (LinearMap.mem_ker.mp z.property)⟩
      invFun w := ⟨⟨w.val, hmem_max w.property⟩, Subtype.ext (by
        rw [ZeroMemClass.coe_zero, restrictMaxGenSub_pow_coe]
        exact LinearMap.mem_ker.mp w.property)⟩
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrr := (((A - μ • 1) ^ d).mulVecLin).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at hrr; rw [e.finrank_eq]; omega

/-- Equal shifted-power ranks at `μ` imply equal `eigenvalueBlockSizes` at `μ`. -/
theorem eigenvalueBlockSizes_eq_of_rank_eq {A B : Matrix (Fin n) (Fin n) K} {μ : K}
    (h : ∀ d : ℕ, ((A - μ • 1) ^ d).rank = ((B - μ • 1) ^ d).rank) :
    A.eigenvalueBlockSizes μ = B.eigenvalueBlockSizes μ := by
  dsimp only [eigenvalueBlockSizes]; congr 1
  apply Nat.Partition.parts_eq_iff_count_succ.mpr; intro k
  rw [Module.End.count_jordanPartition_parts_succ, Module.End.count_jordanPartition_parts_succ]
  simp only [finrank_ker_restrictMaxGenSub_pow, h]

/-- Conjugation by `S ∈ GL (Fin n) K` preserves `Matrix.eigenvalueBlockSizes` at every scalar `μ`.
-/
theorem eigenvalueBlockSizes_conj (S : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    ((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K)).eigenvalueBlockSizes μ =
      A.eigenvalueBlockSizes μ :=
  eigenvalueBlockSizes_eq_of_rank_eq fun d ↦ rank_conj_sub_smul_pow S A μ d

@[simp]
theorem eigenvalueBlockSizes_toMatrix_eigenval (J : JordanForm K n) (i : Fin J.r) :
    J.toMatrix.eigenvalueBlockSizes (J.eigenval i) = List.ofFn (J.blockSize i) := by
  rw [eigenvalueBlockSizes]
  set p := Module.End.jordanPartition (restrictMaxGenSub J.toMatrix (J.eigenval i))
    (isNilpotent_restrictMaxGenSub J.toMatrix (J.eigenval i))
  have hsum_min (d : ℕ) :
      (p.parts.map (min d)).sum = ∑ j : Fin (J.numBlocks i), min d (J.blockSize i j) := by
    rw [← Module.End.finrank_ker_pow_eq_sum_jordanPartition,
      finrank_ker_restrictMaxGenSub_pow J.toMatrix (J.eigenval i) d,
      J.sub_rank_toMatrix_sub_smul_pow_eigenval i d]
  let q : Nat.Partition (∑ j : Fin (J.numBlocks i), J.blockSize i j) :=
    { parts := Finset.univ.val.map (J.blockSize i)
      parts_pos := fun {_} hx ↦ by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; exact J.blockSize_pos i j
      parts_sum := rfl }
  have hcount_gt (d : ℕ) : (p.parts.filter (d < ·)).card = (q.parts.filter (d < ·)).card := by
    have hp : (p.parts.filter (d < ·)).card =
        (p.parts.map (min (d + 1))).sum - (p.parts.map (min d)).sum := by
      rw [← Module.End.finrank_ker_pow_eq_sum_jordanPartition,
        ← Module.End.finrank_ker_pow_eq_sum_jordanPartition,
        Module.End.card_filter_jordanPartition_parts]
    have hq1 : (q.parts.filter (d < ·)).card =
        #{j : Fin (J.numBlocks i) | d < J.blockSize i j} := by
      change ((Finset.univ.val.map (J.blockSize i)).filter (d < ·)).card = _
      rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]; rfl
    have hq2 : ∑ j : Fin (J.numBlocks i), min (d + 1) (J.blockSize i j) =
        ∑ j : Fin (J.numBlocks i), min d (J.blockSize i j) +
          #{j : Fin (J.numBlocks i) | d < J.blockSize i j} := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
    rw [hp, hq1, hsum_min, hsum_min]; omega
  have hparts : p.parts = q.parts := Nat.Partition.parts_eq_iff_count_succ.mpr fun k ↦ by
    have hsplit_m (m : Multiset ℕ) :
        (m.filter (k < ·)).card = m.count (k + 1) + (m.filter (k + 1 < ·)).card := by
      have hpart : m.filter (k < ·) = m.filter (Eq (k + 1)) + m.filter (k + 1 < ·) := by
        ext x; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
          Multiset.count_filter]; split_ifs <;> omega
      rw [hpart, Multiset.card_add, Multiset.filter_eq, Multiset.card_replicate]
    have hp := hsplit_m p.parts; have hq := hsplit_m q.parts
    have hc1 := hcount_gt k; have hc2 := hcount_gt (k + 1); omega
  have hperm : (p.parts.sort (· ≥ ·)).Perm (List.ofFn (J.blockSize i)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hparts]; simp [q]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort p.parts (· ≥ ·))
    (J.antitone_blockSize i).sortedGE_ofFn.pairwise

/-- The **Segre characteristic** of `A : Matrix (Fin n) (Fin n) K`: the multiset of non-increasing
Jordan block-size lists `A.eigenvalueBlockSizes μ` across `μ ∈ A.distinctEigenvalues`. -/
noncomputable def segreCharacteristic (A : Matrix (Fin n) (Fin n) K) : Multiset (List ℕ) :=
  A.distinctEigenvalues.val.map A.eigenvalueBlockSizes

/-- Definitional expansion of `Matrix.segreCharacteristic`. -/
theorem segreCharacteristic_def (A : Matrix (Fin n) (Fin n) K) :
    A.segreCharacteristic = A.distinctEigenvalues.val.map A.eigenvalueBlockSizes := by rfl

@[simp] theorem card_segreCharacteristic (A : Matrix (Fin n) (Fin n) K) :
    A.segreCharacteristic.card = A.distinctEigenvalues.card := by simp [segreCharacteristic_def]

/-- Conjugation by `S ∈ GL (Fin n) K` preserves `Matrix.segreCharacteristic`. -/
theorem segreCharacteristic_conj (S : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    ((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K)).segreCharacteristic =
      A.segreCharacteristic := by
  rw [segreCharacteristic_def, segreCharacteristic_def, distinctEigenvalues_conj]
  exact Multiset.map_congr rfl fun μ _ ↦ eigenvalueBlockSizes_conj S A μ

@[simp] theorem segreCharacteristic_conjAct_smul (g : ConjAct (GL (Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) :
    (g • A).segreCharacteristic = A.segreCharacteristic := by
  simpa [ConjAct.units_smul_def] using segreCharacteristic_conj (ConjAct.ofConjAct g)⁻¹ A

@[simp] theorem segreCharacteristic_toMatrix (J : JordanForm K n) :
    J.toMatrix.segreCharacteristic =
      Multiset.map (fun i : Fin J.r ↦ List.ofFn (J.blockSize i)) Finset.univ.val := by
  rw [segreCharacteristic_def, distinctEigenvalues_toMatrix]; simp [Function.comp_def]

/-- The **Jordan bundle** `B(B)` of `B : Matrix (Fin n) (Fin n) K`: the set of all `n × n`
matrices sharing the Segre characteristic of `B`. -/
def jordanBundle (B : Matrix (Fin n) (Fin n) K) : Set (Matrix (Fin n) (Fin n) K) :=
  { A | A.segreCharacteristic = B.segreCharacteristic }

/-- Definitional expansion of `Matrix.jordanBundle`. -/
theorem jordanBundle_def (B : Matrix (Fin n) (Fin n) K) :
    jordanBundle B = { A | A.segreCharacteristic = B.segreCharacteristic } := by rfl

@[simp, grind =] theorem mem_jordanBundle_iff {A B : Matrix (Fin n) (Fin n) K} :
    A ∈ jordanBundle B ↔ A.segreCharacteristic = B.segreCharacteristic := by rfl

/-- Every square matrix belongs to its own Jordan bundle. -/
theorem self_mem_jordanBundle (B : Matrix (Fin n) (Fin n) K) : B ∈ jordanBundle B := by rfl

/-- Bundle membership is symmetric. -/
theorem mem_jordanBundle_comm {A B : Matrix (Fin n) (Fin n) K} :
    A ∈ jordanBundle B ↔ B ∈ jordanBundle A := by
  rw [mem_jordanBundle_iff, mem_jordanBundle_iff, eq_comm]

/-- Two matrix bundles coincide if and only if one representative belongs to the other's bundle. -/
theorem jordanBundle_eq_iff_mem {A B : Matrix (Fin n) (Fin n) K} :
    jordanBundle A = jordanBundle B ↔ A ∈ jordanBundle B :=
  ⟨fun h ↦ h ▸ self_mem_jordanBundle A, fun h ↦ Set.ext fun _ ↦ by simp [mem_jordanBundle_iff.mp h]⟩

/-- Conjugation by `S ∈ GL (Fin n) K` preserves membership in `Matrix.jordanBundle`. -/
theorem conj_mem_jordanBundle_iff (S : GL (Fin n) K) {A B : Matrix (Fin n) (Fin n) K} :
    (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) ∈ jordanBundle B ↔
      A ∈ jordanBundle B := by
  rw [mem_jordanBundle_iff, mem_jordanBundle_iff, segreCharacteristic_conj]

/-- Every matrix in the similarity orbit of `A` lies in `jordanBundle B` whenever `A` does. -/
theorem orbit_subset_jordanBundle {A B : Matrix (Fin n) (Fin n) K} (h : A ∈ jordanBundle B) :
    MulAction.orbit (ConjAct (GL (Fin n) K)) A ⊆ jordanBundle B := by
  rintro _ ⟨g, rfl⟩; simpa [mem_jordanBundle_iff] using mem_jordanBundle_iff.mp h

/-- Every matrix bundle is the union of the `GL (Fin n) K` similarity orbits of its members. -/
theorem jordanBundle_eq_biUnion_orbit (B : Matrix (Fin n) (Fin n) K) :
    jordanBundle B = ⋃ A ∈ jordanBundle B, MulAction.orbit (ConjAct (GL (Fin n) K)) A :=
  Set.Subset.antisymm (fun A hA ↦ Set.mem_biUnion hA (MulAction.mem_orbit_self A))
    (Set.iUnion₂_subset fun _ hA ↦ orbit_subset_jordanBundle hA)

/-- Any matrix `A` in `jordanBundle B` has the same number of distinct eigenvalues as `B`. -/
theorem card_distinctEigenvalues_of_mem_jordanBundle {A B : Matrix (Fin n) (Fin n) K}
    (h : A ∈ jordanBundle B) : A.distinctEigenvalues.card = B.distinctEigenvalues.card := by
  rw [← card_segreCharacteristic, ← card_segreCharacteristic, mem_jordanBundle_iff.mp h]

/-- Replacing the eigenvalues of `J` by any injective tuple `μ : Fin J.r → K` yields a canonical
Jordan matrix in `jordanBundle J.toMatrix`. -/
theorem replaceEigenval_toMatrix_mem_jordanBundle (J : JordanForm K n)
    (μ : Fin J.r → K) (hμ : Function.Injective μ) :
    (J.replaceEigenval μ hμ).toMatrix ∈ jordanBundle J.toMatrix := by
  rw [mem_jordanBundle_iff, segreCharacteristic_toMatrix, segreCharacteristic_toMatrix]; rfl

private lemma exists_equiv_of_multiset_map_univ_eq {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    {f₁ : ι₁ → α} {f₂ : ι₂ → α}
    (h : Multiset.map f₁ Finset.univ.val = Multiset.map f₂ Finset.univ.val) :
    ∃ σ : ι₂ ≃ ι₁, ∀ i, f₁ (σ i) = f₂ i := by
  classical
  have hcard (x : α) : Fintype.card {i : ι₂ // f₂ i = x} = Fintype.card {i : ι₁ // f₁ i = x} := by
    have hc := congrArg (Multiset.count x) h
    simp only [Multiset.count_map, ← Finset.filter_val] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_congr (fun _ _ ↦ eq_comm), Finset.filter_congr (s := Finset.univ)
        (p := fun i : ι₁ ↦ f₁ i = x) (fun _ _ ↦ eq_comm)]
    exact hc.symm
  exact ⟨Equiv.ofFiberEquiv (f := f₂) (g := f₁) fun x ↦ Fintype.equivOfCardEq (hcard x),
    fun i ↦ Equiv.ofFiberEquiv_map _ i⟩

/-- **Matched Jordan form for bundle members (split characteristic polynomial).** If `A.charpoly`
splits and `A ∈ jordanBundle J.toMatrix`, then `A` is conjugate to
`(J.replaceEigenval μ hμ).toMatrix` for some injective `μ : Fin J.r → K`. -/
theorem exists_replaceEigenval_conj_of_mem_jordanBundle_of_splits {J : JordanForm K n}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.charpoly.Splits) (hmem : A ∈ jordanBundle J.toMatrix) :
    ∃ (μ : Fin J.r → K) (hμ : Function.Injective μ) (P : GL (Fin n) K),
      (P⁻¹ : GL (Fin n) K) * A * (P : Matrix (Fin n) (Fin n) K) =
        (J.replaceEigenval μ hμ).toMatrix := by
  obtain ⟨J_A, S, hS⟩ := exists_units_conj_jordanForm_of_splits A hA
  have hseg : J_A.toMatrix.segreCharacteristic = J.toMatrix.segreCharacteristic := by
    rw [← hS, segreCharacteristic_conj, mem_jordanBundle_iff.mp hmem]
  rw [segreCharacteristic_toMatrix, segreCharacteristic_toMatrix] at hseg
  obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_univ_eq hseg
  have hnb_symm (i : Fin J_A.r) : J.numBlocks (σ.symm i) = J_A.numBlocks i := by
    have hl := congrArg List.length (hσ (σ.symm i))
    rw [σ.apply_symm_apply] at hl; simpa using hl.symm
  have hbs_symm (i : Fin J_A.r) (j : Fin (J_A.numBlocks i)) :
      J.blockSize (σ.symm i) (Fin.cast (hnb_symm i).symm j) = J_A.blockSize i j := by
    have hget := congrArg (fun l : List ℕ ↦ l[j.val]?) (hσ (σ.symm i))
    rw [σ.apply_symm_apply] at hget
    have hj₁ : (j : ℕ) < (List.ofFn (J_A.blockSize i)).length := by simp
    have hj₂ : (j : ℕ) < (List.ofFn (J.blockSize (σ.symm i))).length := by simp [hnb_symm i]
    rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.some.injEq,
      List.getElem_ofFn, List.getElem_ofFn] at hget
    exact hget.symm
  let μ : Fin J.r → K := fun i ↦ J_A.eigenval (σ i)
  have hμ : Function.Injective μ := J_A.injective_eigenval.comp σ.injective
  obtain ⟨T, hT⟩ := JordanForm.exists_units_conj_of_equiv
    (J₁ := J_A) (J₂ := J.replaceEigenval μ hμ) σ.symm hnb_symm
    (fun i ↦ by change J_A.eigenval (σ (σ.symm i)) = J_A.eigenval i; simp) hbs_symm
  refine ⟨μ, hμ, S * T, ?_⟩
  calc (((S * T)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
        ((S * T : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = (T⁻¹ : GL (Fin n) K) * ((S⁻¹ : GL (Fin n) K) * A * S) * T := by simp [Matrix.mul_assoc]
    _ = (J.replaceEigenval μ hμ).toMatrix := by rw [hS, hT]

end FieldSegre

section AlgClosedBundles

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- **Matched Jordan form for bundle members.** Over `[IsAlgClosed K]`, every
`A ∈ jordanBundle J.toMatrix` is conjugate under `GL (Fin n) K` to
`(J.replaceEigenval μ hμ).toMatrix` for some injective `μ : Fin J.r → K`. -/
theorem exists_replaceEigenval_conj_of_mem_jordanBundle {J : JordanForm K n}
    {A : Matrix (Fin n) (Fin n) K} (hmem : A ∈ jordanBundle J.toMatrix) :
    ∃ (μ : Fin J.r → K) (hμ : Function.Injective μ) (P : GL (Fin n) K),
      (P⁻¹ : GL (Fin n) K) * A * (P : Matrix (Fin n) (Fin n) K) =
        (J.replaceEigenval μ hμ).toMatrix :=
  exists_replaceEigenval_conj_of_mem_jordanBundle_of_splits (IsAlgClosed.splits _) hmem

/-- Characterization of `jordanBundle J.toMatrix` over `[IsAlgClosed K]` via injective eigenvalue
replacements and `GL (Fin n) K` conjugation. -/
theorem mem_jordanBundle_toMatrix_iff (J : JordanForm K n) (A : Matrix (Fin n) (Fin n) K) :
    A ∈ jordanBundle J.toMatrix ↔
      ∃ (μ : Fin J.r → K) (hμ : Function.Injective μ) (P : GL (Fin n) K),
        (P⁻¹ : GL (Fin n) K) * A * (P : Matrix (Fin n) (Fin n) K) =
          (J.replaceEigenval μ hμ).toMatrix :=
  ⟨exists_replaceEigenval_conj_of_mem_jordanBundle, fun ⟨μ, hμ, P, hP⟩ ↦ by
    rw [← conj_mem_jordanBundle_iff P, hP]; exact replaceEigenval_toMatrix_mem_jordanBundle J μ hμ⟩

/-- Over `[IsAlgClosed K]`, `jordanBundle J.toMatrix` is the union of the similarity orbits of
`(J.replaceEigenval μ.1 μ.2).toMatrix` over all injective tuples `μ : Fin J.r → K`. -/
theorem jordanBundle_toMatrix_eq_iUnion_orbit (J : JordanForm K n) :
    jordanBundle J.toMatrix =
      ⋃ μ : {μ : Fin J.r → K // Function.Injective μ},
        MulAction.orbit (ConjAct (GL (Fin n) K)) (J.replaceEigenval μ.val μ.property).toMatrix := by
  ext A
  simp only [Set.mem_iUnion, Subtype.exists, mem_jordanBundle_toMatrix_iff,
    MulAction.mem_orbit_iff, ConjAct.toConjAct.surjective.exists, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]
  exact ⟨fun ⟨μ, hμ, P, hP⟩ ↦ ⟨μ, hμ, P, by rw [← hP]; simp [Matrix.mul_assoc]⟩,
    fun ⟨μ, hμ, g, hg⟩ ↦ ⟨μ, hμ, g, by rw [← hg]; simp [Matrix.mul_assoc]⟩⟩

end AlgClosedBundles

section Witnesses

/-- For every size `k` and scalars `μ, ν` in a field `K`, `upperJordanBlock k μ` belongs to
`jordanBundle (upperJordanBlock k ν)`. -/
theorem upperJordanBlock_mem_jordanBundle {K : Type*} [Field K] (k : ℕ) (μ ν : K) :
    upperJordanBlock k μ ∈ jordanBundle (upperJordanBlock k ν) := by
  rcases k with _ | k
  · rw [upperJordanBlock_zero_left, upperJordanBlock_zero_left]
    exact self_mem_jordanBundle _
  · rw [← JordanForm.toMatrix_singleBlock, ← JordanForm.toMatrix_singleBlock,
      mem_jordanBundle_iff, segreCharacteristic_toMatrix, segreCharacteristic_toMatrix]; rfl

/-- Over any field `K`, `J_2(0) ∉ jordanBundle 0` (Segre `[2]` vs `[1, 1]`). -/
theorem upperJordanBlock_two_zero_notMem_jordanBundle_zero {K : Type*} [Field K] :
    upperJordanBlock 2 (0 : K) ∉ jordanBundle (0 : Matrix (Fin 2) (Fin 2) K) := by
  rw [← JordanForm.toMatrix_singleBlock 1 (0 : K), ← JordanForm.toMatrix_scalarTwo_zero,
    mem_jordanBundle_iff, segreCharacteristic_toMatrix, segreCharacteristic_toMatrix]
  intro h
  let i0 : Fin (JordanForm.singleBlock 1 (0 : K)).r := ⟨0, Nat.zero_lt_one⟩
  have hmem : ([2] : List ℕ) ∈ Multiset.map (fun i : Fin (JordanForm.scalarTwo (0 : K)).r ↦
      List.ofFn ((JordanForm.scalarTwo (0 : K)).blockSize i)) Finset.univ.val := by
    rw [← h]; exact Multiset.mem_map.mpr ⟨i0, Finset.mem_univ_val i0, rfl⟩
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
  have hlen := congrArg List.length hi
  rw [List.length_ofFn, JordanForm.scalarTwo_numBlocks] at hlen
  exact absurd hlen (by decide)

/-- Over any characteristic-zero field `K`, `J_2(0)` and `J_2(1)` lie in the same `jordanBundle`
yet lie in distinct `GL (Fin 2) K` similarity orbits. -/
theorem upperJordanBlock_two_zero_mem_jordanBundle_and_not_conj {K : Type*} [Field K]
    [CharZero K] :
    upperJordanBlock 2 (0 : K) ∈ jordanBundle (upperJordanBlock 2 (1 : K)) ∧
      ¬ ∃ S : GL (Fin 2) K,
        (S⁻¹ : GL (Fin 2) K) * upperJordanBlock 2 (0 : K) * (S : Matrix (Fin 2) (Fin 2) K) =
          upperJordanBlock 2 (1 : K) := by
  refine ⟨upperJordanBlock_mem_jordanBundle 2 0 1, fun ⟨S, hS⟩ ↦ ?_⟩
  have htr := congrArg Matrix.trace hS
  rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
    trace_upperJordanBlock, trace_upperJordanBlock] at htr
  norm_num at htr

end Witnesses

end Matrix
