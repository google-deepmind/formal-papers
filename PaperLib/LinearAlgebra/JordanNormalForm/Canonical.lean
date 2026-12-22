/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Block
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct

import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Semisimple

/-!
# Canonical Jordan Multisets, Conjugacy Completeness, and Orbit Rigidity

This module develops the coordinate-free canonical Jordan normal form for split finite-dimensional
linear endomorphisms and square matrices over arbitrary fields:
1. Canonical Jordan partition `Module.End.jordanPartitionAt` at each eigenvalue and canonical
   Jordan block multiset `Module.End.jordanBlocks`, with positivity, dimension sum, and
   kernel-dimension drop formulas (`count_jordanPartitionAt_succ`).
2. Conjugacy invariance and completeness for split endomorphisms
   (`exists_linearEquiv_conj_eq_iff_jordanBlocks_eq`).
3. Characteristic polynomial (`charpoly_eq_prod_jordanBlocks`), minimal polynomial
   (`rootMultiplicity_minpoly_eq_fold_max`, `minpoly_eq_prod_hasEigenvalue`,
   `minpoly_dvd_iff_of_iSup_maxGenEigenspace_eq_top`), and semisimplicity criteria
   (`isSemisimple_iff_forall_mem_jordanBlocks_eq_one`,
   `isSemisimple_tfae_of_iSup_maxGenEigenspace_eq_top`).
4. Block-diagonal additivity (`jordanPartitionAt_lmap`, `jordanBlocks_lmap`,
   `jordanPartitionAt_blockDiagonal'`, `jordanBlocks_blockDiagonal'`), Jordan block multisets of
   `jordanFormBlock`, `(jordanFormBlock μ m)⁻¹`, and `jordanBlockDirectSum`, Jordan basis
   existence, and `GL`-conjugacy (`exists_jordanBlockDirectSum_conj`,
   `exists_jordanBlockDirectSum_conj_of_isAlgClosed`).
5. Equality of `SL(n, K)`- and `GL(n, K)`-conjugacy orbits over algebraically closed fields
   (`mem_orbit_sl_iff_mem_orbit_gl`, `exists_sl_conj_eq_iff_jordanBlocks_eq`).
6. Complex conjugate-inverse Jordan block law (`jordanBlocks_toLin'_inv_star_map`).
7. Concrete `Fin 3` rational and `Fin 2` complex witnesses.

## Main declarations

* `Module.End.jordanPartitionAt`, `Module.End.jordanPartitionAt_def`,
  `Module.End.jordanPartitionAt_of_not_hasEigenvalue`, `Module.End.jordanPartitionAt_pos`,
  `Module.End.sum_jordanPartitionAt`, `Module.End.count_jordanPartitionAt_succ`,
  `Module.End.jordanBlocks`, `Module.End.jordanBlocks_def`, `Module.End.count_jordanBlocks`,
  `Module.End.mem_jordanBlocks_iff`, `Module.End.pos_of_mem_jordanBlocks`,
  `Module.End.sum_snd_jordanBlocks_eq_finrank`.
* `Module.End.jordanPartitionAt_conj`, `Module.End.jordanBlocks_conj`,
  `Module.End.exists_linearEquiv_conj_eq_iff_jordanBlocks_eq`.
* `Module.End.hasEigenvalue_iff_exists_mem_jordanBlocks`,
  `Module.End.charpoly_eq_prod_jordanBlocks`, `Module.End.rootMultiplicity_minpoly_eq_fold_max`,
  `Module.End.minpoly_eq_prod_hasEigenvalue`,
  `Module.End.minpoly_dvd_iff_of_iSup_maxGenEigenspace_eq_top`,
  `Module.End.isSemisimple_iff_forall_mem_jordanBlocks_eq_one`,
  `Module.End.isSemisimple_tfae_of_iSup_maxGenEigenspace_eq_top`.
* `Module.End.jordanPartitionAt_lmap`, `Module.End.jordanBlocks_lmap`,
  `Matrix.jordanPartitionAt_blockDiagonal'`, `Matrix.jordanBlocks_blockDiagonal'`,
  `Matrix.jordanBlocks_toLin'_jordanFormBlock`, `Matrix.jordanBlocks_toLin'_inv_jordanFormBlock`,
  `Matrix.jordanBlocks_toLin'_jordanBlockDirectSum`,
  `Module.End.exists_basis_toMatrix_eq_jordanBlockDirectSum`,
  `Matrix.exists_jordanBlockDirectSum_conj`,
  `Matrix.exists_jordanBlockDirectSum_conj_of_isAlgClosed`.
* `Matrix.mem_orbit_gl_iff_jordanBlocks_eq`, `Matrix.mem_orbit_sl_iff_mem_orbit_gl`,
  `Matrix.mem_orbit_sl_iff_jordanBlocks_eq`, `Matrix.exists_sl_conj_eq_iff_jordanBlocks_eq`.
* `Matrix.jordanBlocks_toLin'_inv_star_map`.
* `Matrix.jordanBlocks_fin_three_rat_witness`,
  `Matrix.jordanBlocks_inv_star_fin_two_complex_witness`.

## References

* Krishnendu Gongopadhyay, Rahul Mondal, *Conjugate reversibility in complex special linear
  groups*, arXiv:2506.15336 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped DirectSum MatrixGroups

/-! ### 1. Canonical Jordan partition at an eigenvalue and Jordan block multiset -/

namespace Module.End

section PartitionAndMultiset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma maxGenEigenspace_eq_bot_of_not_hasEigenvalue {f : End K V} {μ : K}
    (hμ : ¬ f.HasEigenvalue μ) : f.maxGenEigenspace μ = ⊥ := by
  by_contra hne
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at hne
  exact hμ (hasEigenvalue_of_hasGenEigenvalue hne)

/-- The canonical nilpotent Jordan partition of `(f - μ • 1)` restricted to `f.maxGenEigenspace μ`
when `f.HasEigenvalue μ`, and `0` otherwise. -/
noncomputable def jordanPartitionAt (f : End K V) (μ : K) : Multiset ℕ := by
  classical
  exact if f.HasEigenvalue μ then
    (Module.End.jordanPartition ((f - algebraMap K (End K V) μ).restrict
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ))
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)).parts
  else 0

/-- Definitional expansion of `Module.End.jordanPartitionAt`. -/
theorem jordanPartitionAt_def (f : End K V) (μ : K) :
    f.jordanPartitionAt μ = by
      classical
      exact if f.HasEigenvalue μ then
        (Module.End.jordanPartition ((f - algebraMap K (End K V) μ).restrict
          (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ))
          (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)).parts
      else 0 := rfl

/-- Outside the eigenvalues of `f`, `Module.End.jordanPartitionAt` is empty. -/
@[simp]
theorem jordanPartitionAt_of_not_hasEigenvalue {f : End K V} {μ : K} (hμ : ¬ f.HasEigenvalue μ) :
    f.jordanPartitionAt μ = 0 := by
  classical
  simp only [jordanPartitionAt_def, hμ, ↓reduceIte]

/-- Unconditional identification of `f.jordanPartitionAt μ` with the Jordan partition parts of
`(f - algebraMap K (End K V) μ).restrict _` on `f.maxGenEigenspace μ`. -/
theorem jordanPartitionAt_eq_parts (f : End K V) (μ : K) :
    f.jordanPartitionAt μ =
      (Module.End.jordanPartition ((f - algebraMap K (End K V) μ).restrict
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ))
        (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)).parts := by
  classical
  by_cases hμ : f.HasEigenvalue μ
  · simp only [jordanPartitionAt_def, hμ, ↓reduceIte]
  · rw [jordanPartitionAt_of_not_hasEigenvalue hμ]
    let p := Module.End.jordanPartition ((f - algebraMap K (End K V) μ).restrict
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ))
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)
    have hsum : p.parts.sum = 0 := by
      rw [p.parts_sum, maxGenEigenspace_eq_bot_of_not_hasEigenvalue hμ, finrank_bot]
    exact (Multiset.eq_zero_iff_forall_notMem.mpr fun m hm ↦ by
      have hpos := p.parts_pos hm
      have hle := (Multiset.le_sum_of_mem hm).trans_eq hsum
      omega).symm

/-- Every part in `f.jordanPartitionAt μ` is strictly positive. -/
theorem jordanPartitionAt_pos {f : End K V} {μ : K} {m : ℕ} (hm : m ∈ f.jordanPartitionAt μ) :
    0 < m := by
  rw [jordanPartitionAt_eq_parts] at hm; exact Nat.Partition.parts_pos _ hm

/-- The parts of `f.jordanPartitionAt μ` sum to `Module.finrank K (f.maxGenEigenspace μ)`. -/
@[simp]
theorem sum_jordanPartitionAt (f : End K V) (μ : K) :
    (f.jordanPartitionAt μ).sum = Module.finrank K (f.maxGenEigenspace μ) := by
  rw [jordanPartitionAt_eq_parts, Nat.Partition.parts_sum]

omit [FiniteDimensional K V] in
private lemma coe_restrict_pow_apply {g : End K V} {p : Submodule K V}
    (hg : ∀ x ∈ p, g x ∈ p) (k : ℕ) (x : p) :
    (((LinearMap.restrict g hg) ^ k) x : V) = (g ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (LinearMap.coe_restrict_apply hg _).trans (congrArg g ih)

omit [FiniteDimensional K V] in
private lemma finrank_ker_pow_restrict_maxGen (f : End K V) (μ : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((LinearMap.restrict (f - algebraMap K (End K V) μ)
        (mapsTo_maxGenEigenspace_of_comm
          (Algebra.mul_sub_algebraMap_commutes f μ) μ)) ^ k)) =
      Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ k)) := by
  let hμ := mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ
  exact (LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.val.val, by
        have hx := (coe_restrict_pow_apply hμ k x.val).symm.trans
          (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))
        simpa [Algebra.algebraMap_eq_smul_one] using hx⟩
      invFun := fun y ↦
        ⟨⟨y.val, f.genEigenspace_le_maximal μ k (mem_genEigenspace_nat.mpr y.property)⟩, by
          rw [LinearMap.mem_ker]; apply Subtype.ext
          refine (coe_restrict_pow_apply hμ k _).trans ?_
          have hy := LinearMap.mem_ker.mp y.property; simp [Algebra.algebraMap_eq_smul_one, hy]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl })

private lemma finrank_ker_pow_eq_sum_jordanPartitionAt (f : End K V) (μ : K) (k : ℕ) :
    Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ k)) =
      ((f.jordanPartitionAt μ).map (min k)).sum := by
  rw [← finrank_ker_pow_restrict_maxGen f μ k, jordanPartitionAt_eq_parts]
  exact finrank_ker_pow_eq_sum_jordanPartition _
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) k

private lemma card_filter_jordanPartitionAt (f : End K V) (μ : K) (k : ℕ) :
    ((f.jordanPartitionAt μ).filter (k < ·)).card =
      Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ (k + 1))) -
        Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ k)) := by
  rw [← finrank_ker_pow_restrict_maxGen f μ (k + 1),
    ← finrank_ker_pow_restrict_maxGen f μ k, jordanPartitionAt_eq_parts]
  exact card_filter_jordanPartition_parts _
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) k

/-- The multiplicity of `k + 1` in `f.jordanPartitionAt μ` equals the second difference of
kernel dimensions of powers of `f - μ • 1`. -/
theorem count_jordanPartitionAt_succ (f : End K V) (μ : K) (k : ℕ) :
    (f.jordanPartitionAt μ).count (k + 1) =
      (Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ (k + 1))) -
          Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ k))) -
        (Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ (k + 2))) -
          Module.finrank K (LinearMap.ker ((f - μ • (1 : End K V)) ^ (k + 1)))) := by
  rw [← finrank_ker_pow_restrict_maxGen f μ (k + 2),
    ← finrank_ker_pow_restrict_maxGen f μ (k + 1),
    ← finrank_ker_pow_restrict_maxGen f μ k, jordanPartitionAt_eq_parts]
  exact count_jordanPartition_parts_succ _
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) k

/-- `f.jordanPartitionAt μ` vanishes if and only if `μ` is not an eigenvalue of `f`. -/
theorem jordanPartitionAt_eq_zero_iff (f : End K V) (μ : K) :
    f.jordanPartitionAt μ = 0 ↔ ¬ f.HasEigenvalue μ := by
  refine ⟨fun h0 hμ ↦ ?_, jordanPartitionAt_of_not_hasEigenvalue⟩
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have : Nontrivial (f.maxGenEigenspace μ) :=
    ⟨⟨⟨v, eigenspace_le_maxGenEigenspace hv⟩, 0, by simp [hv0]⟩⟩
  have hpos : 0 < Module.finrank K (f.maxGenEigenspace μ) := Module.finrank_pos
  rw [← sum_jordanPartitionAt f μ, h0, Multiset.sum_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- The canonical Jordan block multiset of `f : End K V`, collecting `(μ, m)` across all
eigenvalues `μ` of `f` with multiplicity `(f.jordanPartitionAt μ).count m`. -/
noncomputable def jordanBlocks (f : End K V) : Multiset (K × ℕ) :=
  ∑ μ ∈ f.finite_hasEigenvalue.toFinset, (f.jordanPartitionAt μ).map (μ, ·)

/-- Definitional expansion of `Module.End.jordanBlocks`. -/
theorem jordanBlocks_def (f : End K V) :
    f.jordanBlocks =
      ∑ μ ∈ f.finite_hasEigenvalue.toFinset, (f.jordanPartitionAt μ).map (μ, ·) := rfl

private lemma count_finset_sum {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (g : ι → Multiset α) (a : α) : (∑ i ∈ s, g i).count a = ∑ i ∈ s, (g i).count a := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma map_finset_sum {α β ι : Type*} (s : Finset ι) (g : ι → Multiset α) (h : α → β) :
    (∑ i ∈ s, g i).map h = ∑ i ∈ s, (g i).map h := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma sum_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Multiset ℕ) :
    (∑ i ∈ s, g i).sum = ∑ i ∈ s, (g i).sum := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma prod_finset_sum {M ι : Type*} [CommMonoid M] (s : Finset ι) (g : ι → Multiset M) :
    (∑ i ∈ s, g i).prod = ∏ i ∈ s, (g i).prod := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- The multiplicity of `(μ, m)` in `f.jordanBlocks` equals `(f.jordanPartitionAt μ).count m`. -/
@[simp, grind =]
theorem count_jordanBlocks [DecidableEq K] (f : End K V) (μ : K) (m : ℕ) :
    f.jordanBlocks.count (μ, m) = (f.jordanPartitionAt μ).count m := by
  rw [jordanBlocks_def, count_finset_sum]
  by_cases hμ : f.HasEigenvalue μ
  · rw [Finset.sum_eq_single_of_mem μ (f.finite_hasEigenvalue.mem_toFinset.mpr hμ)]
    · exact Multiset.count_map_eq_count' (Prod.mk μ) _ (fun _ _ h ↦ (Prod.mk.inj h).2) m
    · intro ν _ hne; rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨a, -, ha⟩; exact hne (Prod.mk.inj ha).1
  · rw [jordanPartitionAt_of_not_hasEigenvalue hμ, Multiset.count_zero]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨a, -, ha⟩
    exact hμ ((Prod.mk.inj ha).1 ▸ f.finite_hasEigenvalue.mem_toFinset.mp hν)

/-- Membership in `f.jordanBlocks` is equivalent to membership of `p.2` in
`f.jordanPartitionAt p.1`. -/
@[simp, grind =]
theorem mem_jordanBlocks_iff {f : End K V} {p : K × ℕ} :
    p ∈ f.jordanBlocks ↔ p.2 ∈ f.jordanPartitionAt p.1 := by
  classical
  rw [← Multiset.count_pos, ← Multiset.count_pos, ← Prod.eta p, count_jordanBlocks]

/-- If `p ∈ f.jordanBlocks`, then `p.1` is an eigenvalue of `f`. -/
theorem hasEigenvalue_of_mem_jordanBlocks {f : End K V} {p : K × ℕ} (hp : p ∈ f.jordanBlocks) :
    f.HasEigenvalue p.1 := by
  rw [mem_jordanBlocks_iff] at hp
  by_contra hμ
  rw [jordanPartitionAt_of_not_hasEigenvalue hμ] at hp
  exact Multiset.notMem_zero _ hp

/-- Every block in `f.jordanBlocks` has strictly positive size. -/
theorem pos_of_mem_jordanBlocks {f : End K V} {p : K × ℕ} (hp : p ∈ f.jordanBlocks) : 0 < p.2 :=
  jordanPartitionAt_pos (mem_jordanBlocks_iff.mp hp)

private lemma isInternal_maxGenEigenspace [DecidableEq K] {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (S : Finset K)
    (hS : ∀ μ : K, f.HasEigenvalue μ → μ ∈ S) :
    DirectSum.IsInternal (fun μ : S ↦ f.maxGenEigenspace μ.val) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (f.independent_maxGenEigenspace.comp Subtype.val_injective) ?_
  rw [eq_top_iff, ← hf]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : f.HasEigenvalue μ
  · exact le_iSup (fun ν : S ↦ f.maxGenEigenspace ν.val) ⟨μ, hS μ hμ⟩
  · rw [maxGenEigenspace_eq_bot_of_not_hasEigenvalue hμ]; exact bot_le

/-- For a split endomorphism `f`, the block sizes in `f.jordanBlocks` sum to `finrank K V`. -/
theorem sum_snd_jordanBlocks_eq_finrank {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    (f.jordanBlocks.map Prod.snd).sum = Module.finrank K V := by
  classical
  let S := f.finite_hasEigenvalue.toFinset
  have hInt := isInternal_maxGenEigenspace hf S fun μ hμ ↦
    f.finite_hasEigenvalue.mem_toFinset.mpr hμ
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hInt
  have hfin : Module.finrank K V = ∑ μ ∈ S, Module.finrank K (f.maxGenEigenspace μ) := by
    rw [← e.finrank_eq, (DirectSum.linearEquivFunOnFintype K S _).finrank_eq,
      Module.finrank_pi_fintype, ← Finset.sum_coe_sort S]
  rw [hfin, jordanBlocks_def, map_finset_sum, sum_finset_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp [Multiset.map_map]

end PartitionAndMultiset

/-! ### 2. Conjugacy invariance and completeness -/

section ConjugacyCompleteness

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private lemma conj_genEigenspaceConjEquiv_restrict {e : V ≃ₗ[K] W} (f : End K V) (μ : K) :
    (genEigenspaceConjEquiv e f μ ⊤).conj
        (LinearMap.restrict (f - algebraMap K (End K V) μ)
          (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ)) =
      LinearMap.restrict (e.conj f - algebraMap K (End K W) μ)
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes (e.conj f) μ) μ) := by
  refine LinearMap.ext fun y ↦ Subtype.ext ?_
  rw [LinearEquiv.conj_apply_apply]; simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugation by a linear equivalence preserves `jordanPartitionAt` at every scalar `μ`. -/
@[simp]
theorem jordanPartitionAt_conj (e : V ≃ₗ[K] W) (f : End K V) (μ : K) :
    (e.conj f).jordanPartitionAt μ = f.jordanPartitionAt μ := by
  rw [jordanPartitionAt_eq_parts, jordanPartitionAt_eq_parts]
  exact ((exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)
    ((e.conj f).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)).mp
    ⟨genEigenspaceConjEquiv e f μ ⊤, conj_genEigenspaceConjEquiv_restrict f μ⟩).symm

/-- Conjugation by a linear equivalence preserves the canonical Jordan block multiset
`jordanBlocks`. -/
@[simp]
theorem jordanBlocks_conj (e : V ≃ₗ[K] W) (f : End K V) :
    (e.conj f).jordanBlocks = f.jordanBlocks := by
  classical
  refine Multiset.ext.mpr fun ⟨μ, m⟩ ↦ ?_
  rw [count_jordanBlocks, count_jordanBlocks, jordanPartitionAt_conj]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private lemma conj_restrict_of_conj_sub {f : End K V} {g : End K W} {μ : K}
    (eμ : f.maxGenEigenspace μ ≃ₗ[K] g.maxGenEigenspace μ)
    (heμ : eμ.conj
        (LinearMap.restrict (f - algebraMap K (End K V) μ)
          (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ)) =
      LinearMap.restrict (g - algebraMap K (End K W) μ)
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes g μ) μ)) :
    eμ.conj (LinearMap.restrict f (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ)) =
      LinearMap.restrict g (mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ) := by
  have hadd := congrArg (· + μ • (1 : End K (g.maxGenEigenspace μ))) heμ
  have hL : eμ.conj (LinearMap.restrict (f - algebraMap K (End K V) μ)
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ)) +
      μ • (1 : End K (g.maxGenEigenspace μ)) =
      eμ.conj (LinearMap.restrict f (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ)) := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.add_apply, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      LinearMap.smul_apply, one_apply_eq_self]
    conv_lhs => rhs; rw [← eμ.apply_symm_apply y, ← map_smul]
    rw [← map_add]; refine congrArg eμ (Subtype.ext ?_)
    simp [Algebra.algebraMap_eq_smul_one]; rfl
  have hR : LinearMap.restrict (g - algebraMap K (End K W) μ)
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes g μ) μ) +
      μ • (1 : End K (g.maxGenEigenspace μ)) =
      LinearMap.restrict g (mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ) := by
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    simp [Algebra.algebraMap_eq_smul_one]; rfl
  rwa [hL, hR] at hadd

omit [FiniteDimensional K V] in
private lemma ofBijective_coeLinearMap_conj_maxGen {ι : Type*} [DecidableEq ι]
    {ℳ : ι → Submodule K V} (hℳ : DirectSum.IsInternal ℳ) (f : End K V)
    (hf : ∀ i, ∀ x ∈ ℳ i, f x ∈ ℳ i) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ).conj
        (DirectSum.lmap fun i ↦ f.restrict (hf i)) = f := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  suffices e.conj (DirectSum.lmap fun i ↦ f.restrict (hf i)) ∘ₗ e.toLinearMap =
      f ∘ₗ e.toLinearMap by
    exact LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun this (e.symm x)
  refine DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun x ↦ ?_
  have he_lof : ∀ j (y : ℳ j), e (DirectSum.lof K ι (fun k ↦ ℳ k) j y) = (y : V) :=
    fun j y ↦ by change DirectSum.coeLinearMap ℳ (DirectSum.lof K ι _ j y) = _; simp
  have hsymm_lof : e.symm (x : V) = DirectSum.lof K ι (fun k ↦ ℳ k) i x :=
    e.injective (by rw [e.apply_symm_apply, he_lof])
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap, he_lof,
    hsymm_lof, DirectSum.lmap_lof, LinearMap.restrict_apply]

/-- **Conjugacy invariance and completeness**: two split endomorphisms `f : End K V` and
`g : End K W` are conjugate by a linear equivalence `V ≃ₗ[K] W` if and only if they have the exact
same canonical Jordan block multiset `f.jordanBlocks = g.jordanBlocks`. -/
theorem exists_linearEquiv_conj_eq_iff_jordanBlocks_eq {f : End K V} {g : End K W}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤)
    (hg : ⨆ μ : K, g.maxGenEigenspace μ = ⊤) :
    (∃ e : V ≃ₗ[K] W, e.conj f = g) ↔ f.jordanBlocks = g.jordanBlocks := by
  classical
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ (jordanBlocks_conj e f).symm, fun hjb ↦ ?_⟩
  have hpart : ∀ μ : K, f.jordanPartitionAt μ = g.jordanPartitionAt μ := fun μ ↦
    Multiset.ext.mpr fun m ↦ by rw [← count_jordanBlocks f, ← count_jordanBlocks g, hjb]
  have heig : ∀ μ : K, f.HasEigenvalue μ ↔ g.HasEigenvalue μ := fun μ ↦ by
    rw [← not_iff_not, ← jordanPartitionAt_eq_zero_iff f, ← jordanPartitionAt_eq_zero_iff g, hpart]
  let S := f.finite_hasEigenvalue.toFinset
  have hSf : ∀ μ, f.HasEigenvalue μ → μ ∈ S := fun μ hμ ↦
    f.finite_hasEigenvalue.mem_toFinset.mpr hμ
  have hIntF := isInternal_maxGenEigenspace hf S hSf
  have hIntG := isInternal_maxGenEigenspace hg S fun μ hμ ↦ hSf μ ((heig μ).mpr hμ)
  have hex : ∀ μ : S, ∃ eμ : f.maxGenEigenspace μ.val ≃ₗ[K] g.maxGenEigenspace μ.val,
      eμ.conj (f.restrict (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.val)) =
        g.restrict (mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ.val) := fun μ ↦ by
    have hparts_eq :
        (Module.End.jordanPartition ((f - algebraMap K (End K V) μ.val).restrict
            (mapsTo_maxGenEigenspace_of_comm
              (Algebra.mul_sub_algebraMap_commutes f μ.val) μ.val))
            (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val)).parts =
          (Module.End.jordanPartition ((g - algebraMap K (End K W) μ.val).restrict
            (mapsTo_maxGenEigenspace_of_comm
              (Algebra.mul_sub_algebraMap_commutes g μ.val) μ.val))
            (g.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val)).parts := by
      rw [← jordanPartitionAt_eq_parts f μ.val, ← jordanPartitionAt_eq_parts g μ.val, hpart μ.val]
    obtain ⟨eμ, heμ⟩ := (exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val)
      (g.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val)).mpr hparts_eq
    exact ⟨eμ, conj_restrict_of_conj_sub eμ heμ⟩
  choose eμ heμ using hex
  let eF := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hIntF
  let eG := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hIntG
  let eM := DirectSum.congrLinearEquiv eμ
  let Lf := DirectSum.lmap fun μ : S ↦
    f.restrict (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.val)
  let Lg := DirectSum.lmap fun μ : S ↦
    g.restrict (mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ.val)
  have hconjM : eM.conj Lf = Lg := by
    suffices eM.toLinearMap ∘ₗ Lf = Lg ∘ₗ eM.toLinearMap from
      LinearMap.ext fun x ↦ by
        have h := LinearMap.congr_fun this (eM.symm x)
        simpa [LinearEquiv.conj_apply_apply] using h
    refine DirectSum.linearMap_ext K fun μ ↦ LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun (heμ μ) (eμ μ x)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Lf, Lg, eM,
      DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lof_eq_of, DirectSum.lmap_of, h1]
  have hF := ofBijective_coeLinearMap_conj_maxGen hIntF f
    (fun μ ↦ mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.val)
  have hG := ofBijective_coeLinearMap_conj_maxGen hIntG g
    (fun μ ↦ mapsTo_maxGenEigenspace_of_comm (Commute.refl g) μ.val)
  refine ⟨eF.symm.trans (eM.trans eG), LinearMap.ext fun y ↦ ?_⟩
  have hFy : f (eF (eM.symm (eG.symm y))) = eF (Lf (eM.symm (eG.symm y))) := by
    have h := LinearMap.congr_fun hF (eF (eM.symm (eG.symm y)))
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h
    exact h.symm
  have hMy : eM (Lf (eM.symm (eG.symm y))) = Lg (eG.symm y) := by
    have h := LinearMap.congr_fun hconjM (eG.symm y)
    rw [LinearEquiv.conj_apply_apply] at h
    exact h
  have hGy : eG (Lg (eG.symm y)) = g y := LinearMap.congr_fun hG y
  calc
    ((eF.symm.trans (eM.trans eG)).conj f) y
      = eG (eM (eF.symm (f (eF (eM.symm (eG.symm y)))))) := rfl
    _ = eG (eM (Lf (eM.symm (eG.symm y)))) := by rw [hFy, LinearEquiv.symm_apply_apply]
    _ = eG (Lg (eG.symm y)) := by rw [hMy]
    _ = g y := hGy

/-- Over an algebraically closed field `K`, two endomorphisms `f : End K V` and `g : End K W` are
conjugate if and only if `f.jordanBlocks = g.jordanBlocks`. -/
theorem exists_linearEquiv_conj_eq_iff_jordanBlocks_eq_of_isAlgClosed [IsAlgClosed K]
    (f : End K V) (g : End K W) :
    (∃ e : V ≃ₗ[K] W, e.conj f = g) ↔ f.jordanBlocks = g.jordanBlocks :=
  exists_linearEquiv_conj_eq_iff_jordanBlocks_eq
    (iSup_maxGenEigenspace_eq_top f) (iSup_maxGenEigenspace_eq_top g)

end ConjugacyCompleteness

/-! ### 3. Characteristic polynomial, minimal polynomial, and semisimplicity -/

section PolynomialsAndSemisimplicity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A scalar `μ : K` is an eigenvalue of `f` if and only if some block `(μ, m)` appears in
`f.jordanBlocks`. -/
theorem hasEigenvalue_iff_exists_mem_jordanBlocks (f : End K V) (μ : K) :
    f.HasEigenvalue μ ↔ ∃ p ∈ f.jordanBlocks, p.1 = μ := by
  refine ⟨fun hμ ↦ ?_, fun ⟨p, hp, hp1⟩ ↦ hp1 ▸ hasEigenvalue_of_mem_jordanBlocks hp⟩
  have hne : f.jordanPartitionAt μ ≠ 0 := by
    rw [ne_eq, jordanPartitionAt_eq_zero_iff]; exact not_not.mpr hμ
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨(μ, m), mem_jordanBlocks_iff.mpr hm, rfl⟩

private lemma charpoly_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal' M).charmatrix =
      Matrix.blockDiagonal' fun i ↦ (M i).charmatrix := by
    refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
    by_cases hij : i₁ = i₂
    · subst hij
      by_cases hjj : j₁ = j₂
      · subst hjj; simp
      · have hne : (⟨i₁, j₁⟩ : Σ k, m k) ≠ ⟨i₁, j₂⟩ := fun h ↦ hjj (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne, hjj]
    · have hne : (⟨i₁, j₁⟩ : Σ k, m k) ≠ ⟨i₂, j₂⟩ := fun h ↦ hij (Sigma.mk.inj h).1
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hij,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij, map_zero, neg_zero]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal']
  rfl

/-- Characteristic polynomial of a split endomorphism as a product over its eigenvalues. -/
theorem charpoly_eq_prod_hasEigenvalue {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    f.charpoly =
      ∏ μ ∈ f.finite_hasEigenvalue.toFinset,
        (X - C μ) ^ Module.finrank K (f.maxGenEigenspace μ) := by
  classical
  let S := f.finite_hasEigenvalue.toFinset
  have hInt := isInternal_maxGenEigenspace hf S fun μ hμ ↦
    f.finite_hasEigenvalue.mem_toFinset.mpr hμ
  let b : (μ : S) → Module.Basis _ K (f.maxGenEigenspace μ.val) :=
    fun μ ↦ Module.Free.chooseBasis K (f.maxGenEigenspace μ.val)
  have hinv : ∀ μ : S, Set.MapsTo f ↑(f.maxGenEigenspace μ.val) ↑(f.maxGenEigenspace μ.val) :=
    fun μ ↦ mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ.val
  rw [← LinearMap.charpoly_toMatrix f (hInt.collectedBasis b),
    LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal' hInt hInt b b hinv,
    charpoly_blockDiagonal', ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [LinearMap.charpoly_toMatrix]
  have heq : f.restrict (hinv μ) - μ.val • 1 =
      (f - algebraMap K (End K V) μ.val).restrict
        (mapsTo_maxGenEigenspace_of_comm
          (Algebra.mul_sub_algebraMap_commutes f μ.val) μ.val) := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  exact LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ μ.val
    (heq ▸ f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ.val)

/-- The characteristic polynomial of a split endomorphism `f` equals
`∏ p ∈ f.jordanBlocks, (X - C p.1) ^ p.2`. -/
theorem charpoly_eq_prod_jordanBlocks {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    f.charpoly = (f.jordanBlocks.map fun p : K × ℕ ↦ (X - C p.1) ^ p.2).prod := by
  rw [charpoly_eq_prod_hasEigenvalue hf, jordanBlocks_def, map_finset_sum, prod_finset_sum]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Multiset.map_map, ← sum_jordanPartitionAt f μ]
  clear hf
  induction f.jordanPartitionAt μ using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

private lemma sum_map_min_eq_sum_iff {s : Multiset ℕ} (k : ℕ) :
    (s.map (min k)).sum = s.sum ↔ ∀ m ∈ s, m ≤ k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons, forall_eq_or_imp]
    refine ⟨fun heq ↦ ?_, fun ⟨ha, hs⟩ ↦ by rw [min_eq_right ha, ih.mpr hs]⟩
    have hle_s : (s.map (min k)).sum ≤ (s.map id).sum :=
      Multiset.sum_map_le_sum_map (min k) id fun x _ ↦ min_le_right k x
    rw [Multiset.map_id] at hle_s
    have hle_a : min k a ≤ a := min_le_right k a
    exact ⟨min_eq_right_iff.mp (by omega), ih.mp (by omega)⟩

private lemma fold_max_le_iff {s : Multiset ℕ} {k : ℕ} :
    s.fold max 0 ≤ k ↔ ∀ m ∈ s, m ≤ k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.fold_cons_left, max_le_iff, Multiset.mem_cons,
      forall_eq_or_imp, ih]

private lemma fold_max_mem_of_ne_zero {s : Multiset ℕ} (hs : s ≠ 0) : s.fold max 0 ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    rw [Multiset.fold_cons_left]
    by_cases hs0 : s = 0
    · subst hs0; simp
    · rcases le_total a (s.fold max 0) with h | h
      · rw [max_eq_right h]; exact Multiset.mem_cons_of_mem (ih hs0)
      · rw [max_eq_left h]; exact Multiset.mem_cons_self a s

private lemma genEigenspace_eq_maxGenEigenspace_of_rootMultiplicity_le (f : End K V) (μ : K) :
    f.maxGenEigenspace μ ≤ f.genEigenspace μ (rootMultiplicity μ (minpoly K f)) := by
  obtain ⟨q, hq_eq, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly K f) (minpoly.ne_zero (LinearMap.isIntegral f)) μ
  intro x hx
  obtain ⟨s, hs⟩ := (f.mem_maxGenEigenspace μ x).mp hx
  obtain ⟨u, v, huv⟩ := ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr
    hq_ndvd).pow_left (m := s)
  have hX : aeval f (X - C μ) = f - μ • (1 : End K V) := by simp [Algebra.algebraMap_eq_smul_one]
  have hx_eq : x = (aeval f v * aeval f q) x := by
    have h1 := LinearMap.congr_fun (congrArg (aeval f) huv) x
    simp only [map_add, map_mul, map_pow, map_one, hX, LinearMap.add_apply,
      mul_apply_eq_comp, hs, map_zero, zero_add, one_apply_eq_self] at h1
    exact h1.symm
  rw [mem_genEigenspace_nat, LinearMap.mem_ker, hx_eq]
  have hc : Commute (aeval f v) (aeval f ((X - C μ) ^ rootMultiplicity μ (minpoly K f))) := by
    rw [Commute, SemiconjBy, ← map_mul, mul_comm, map_mul]
  have hcomm : (f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) *
      (aeval f v * aeval f q) = aeval f v * aeval f (minpoly K f) := by
    conv_rhs => rw [hq_eq, map_mul, map_pow, hX]
    rw [← mul_assoc, ← mul_assoc, show (f - μ • (1 : End K V)) ^
      rootMultiplicity μ (minpoly K f) * aeval f v = aeval f v *
      (f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) from by
        simpa [map_pow, hX] using hc.eq.symm]
  change ((f - μ • (1 : End K V)) ^ rootMultiplicity μ (minpoly K f) *
      (aeval f v * aeval f q)) x = 0
  rw [hcomm, minpoly.aeval, mul_zero, LinearMap.zero_apply]

/-- For any endomorphism `f` and scalar `μ`, the multiplicity of `μ` as a root of `minpoly K f`
equals the maximum part `(f.jordanPartitionAt μ).fold max 0` in `f.jordanPartitionAt μ`. -/
theorem rootMultiplicity_minpoly_eq_fold_max (f : End K V) (μ : K) :
    rootMultiplicity μ (minpoly K f) = (f.jordanPartitionAt μ).fold max 0 := by
  set r := rootMultiplicity μ (minpoly K f)
  set m := (f.jordanPartitionAt μ).fold max 0
  have hgen_le : ∀ k : ℕ, f.genEigenspace μ k = f.maxGenEigenspace μ ↔ m ≤ k := fun k ↦ by
    have heq_dim : f.genEigenspace μ k = f.maxGenEigenspace μ ↔
        Module.finrank K (f.genEigenspace μ k) = Module.finrank K (f.maxGenEigenspace μ) :=
      ⟨fun h ↦ by rw [h], fun hdim ↦
        Submodule.eq_of_le_of_finrank_eq (f.genEigenspace_le_maximal μ k) hdim⟩
    rw [heq_dim, genEigenspace_nat, finrank_ker_pow_eq_sum_jordanPartitionAt,
      ← sum_jordanPartitionAt, sum_map_min_eq_sum_iff, ← fold_max_le_iff]
  have hm_le_r : m ≤ r := (hgen_le r).mp (le_antisymm (f.genEigenspace_le_maximal μ r)
    (genEigenspace_eq_maxGenEigenspace_of_rootMultiplicity_le f μ))
  refine le_antisymm ?_ hm_le_r
  by_contra! hlt
  have hmon : (minpoly K f).Monic := minpoly.monic (LinearMap.isIntegral f)
  obtain ⟨q, hq_eq, -⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K f) hmon.ne_zero μ
  let p : K[X] := (X - C μ) ^ m * q
  have hq_mon : q.Monic := ((monic_X_sub_C μ).pow r).of_mul_monic_left (hq_eq ▸ hmon)
  have hp_mon : p.Monic := ((monic_X_sub_C μ).pow m).mul hq_mon
  have hp_aeval : aeval f p = 0 := by
    ext z
    have hmin_z : aeval f (minpoly K f) z = 0 := by rw [minpoly.aeval]; rfl
    rw [hq_eq, map_mul, map_pow] at hmin_z
    have hz_r : aeval f q z ∈ f.genEigenspace μ r := by
      rw [mem_genEigenspace_nat, LinearMap.mem_ker]
      simpa [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] using hmin_z
    have hz_m : aeval f q z ∈ f.genEigenspace μ m := by
      rw [(hgen_le m).mpr le_rfl]; exact f.genEigenspace_le_maximal μ r hz_r
    rw [mem_genEigenspace_nat, LinearMap.mem_ker] at hz_m
    dsimp [p]; rw [map_mul, map_pow, mul_apply_eq_comp]
    simpa [Algebra.algebraMap_eq_smul_one] using hz_m
  have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd K f hp_aeval) hp_mon.ne_zero
  have hdeg1 : (minpoly K f).natDegree = r + q.natDegree := by
    conv_lhs => rw [hq_eq]
    rw [((monic_X_sub_C μ).pow r).natDegree_mul' hq_mon.ne_zero, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hdeg2 : p.natDegree = m + q.natDegree := by
    dsimp [p]; rw [((monic_X_sub_C μ).pow m).natDegree_mul' hq_mon.ne_zero, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  omega

private lemma isCoprime_X_sub_C_pow_of_ne {μ ν : K} (hne : μ ≠ ν) (a b : ℕ) :
    IsCoprime ((X - C μ) ^ a) ((X - C ν) ^ b) :=
  ((irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr fun ⟨w, hw⟩ ↦ by
    have hrt := congrArg (eval μ) hw
    simp only [eval_sub, eval_X, eval_C, sub_self, eval_mul, zero_mul] at hrt
    exact hne (sub_eq_zero.mp hrt)).pow_left.pow_right

/-- Minimal polynomial of a split endomorphism `f` as a product of `(X - C μ) ^ e_μ` over its
eigenvalues `μ`, where `e_μ = (f.jordanPartitionAt μ).fold max 0`. -/
theorem minpoly_eq_prod_hasEigenvalue {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    minpoly K f =
      ∏ μ ∈ f.finite_hasEigenvalue.toFinset,
        (X - C μ) ^ (f.jordanPartitionAt μ).fold max 0 := by
  classical
  let S := f.finite_hasEigenvalue.toFinset
  let q : K[X] := ∏ μ ∈ S, (X - C μ) ^ (f.jordanPartitionAt μ).fold max 0
  have hmin_dvd_q : minpoly K f ∣ q := by
    refine minpoly.dvd K f (LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ ⨆ μ : K, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem μ x hx =>
      by_cases hμ : f.HasEigenvalue μ
      · obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem
          (fun c ↦ (X - C c) ^ (f.jordanPartitionAt c).fold max 0)
          (f.finite_hasEigenvalue.mem_toFinset.mpr hμ)
        have hx' : x ∈ f.genEigenspace μ (((f.jordanPartitionAt μ).fold max 0 : ℕ) : ℕ∞) := by
          rw [← rootMultiplicity_minpoly_eq_fold_max]
          exact genEigenspace_eq_maxGenEigenspace_of_rootMultiplicity_le f μ hx
        rw [mem_genEigenspace_nat, LinearMap.mem_ker] at hx'
        change aeval f q x = 0
        dsimp only [q]
        rw [hw, mul_comm, map_mul, map_pow, mul_apply_eq_comp]
        have hX : aeval f (X - C μ) = f - μ • (1 : End K V) := by
          simp [Algebra.algebraMap_eq_smul_one]
        rw [hX, hx', map_zero]
      · rw [maxGenEigenspace_eq_bot_of_not_hasEigenvalue hμ, Submodule.mem_bot] at hx; simp [hx]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  have hq_dvd_min : q ∣ minpoly K f := Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hne ↦ isCoprime_X_sub_C_pow_of_ne hne _ _) fun μ _ ↦ by
      rw [← rootMultiplicity_minpoly_eq_fold_max]; exact pow_rootMultiplicity_dvd _ μ
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral f))
    (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _)
    (associated_of_dvd_dvd hmin_dvd_q hq_dvd_min)

/-- For a split endomorphism `f`, `minpoly K f ∣ q` if and only if `(X - C p.1) ^ p.2 ∣ q` for
every Jordan block `p ∈ f.jordanBlocks`. -/
theorem minpoly_dvd_iff_of_iSup_maxGenEigenspace_eq_top {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) (q : K[X]) :
    minpoly K f ∣ q ↔ ∀ p ∈ f.jordanBlocks, (X - C p.1) ^ p.2 ∣ q := by
  classical
  refine ⟨fun hdvd p hp ↦ ?_, fun hblocks ↦ ?_⟩
  · have hle : p.2 ≤ (f.jordanPartitionAt p.1).fold max 0 :=
      fold_max_le_iff.mp le_rfl p.2 (mem_jordanBlocks_iff.mp hp)
    rw [← rootMultiplicity_minpoly_eq_fold_max] at hle
    exact ((pow_dvd_pow (X - C p.1) hle).trans (pow_rootMultiplicity_dvd _ p.1)).trans hdvd
  · rw [minpoly_eq_prod_hasEigenvalue hf]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hne ↦ isCoprime_X_sub_C_pow_of_ne hne _ _)
      fun μ hμ ↦ ?_
    have hne : f.jordanPartitionAt μ ≠ 0 := by
      rw [ne_eq, jordanPartitionAt_eq_zero_iff, not_not]
      exact f.finite_hasEigenvalue.mem_toFinset.mp hμ
    exact hblocks (μ, (f.jordanPartitionAt μ).fold max 0)
      (mem_jordanBlocks_iff.mpr (fold_max_mem_of_ne_zero hne))

/-- A split endomorphism `f` is semisimple if and only if every Jordan block in `f.jordanBlocks`
has size `1`. -/
theorem isSemisimple_iff_forall_mem_jordanBlocks_eq_one {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    f.IsSemisimple ↔ ∀ p ∈ f.jordanBlocks, p.2 = 1 := by
  have hss_sq : f.IsSemisimple ↔ Squarefree (minpoly K f) :=
    ⟨IsSemisimple.minpoly_squarefree, fun hsq ↦
      isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval K f)⟩
  rw [hss_sq]
  refine ⟨fun hsq p hp ↦ ?_, fun hones ↦ ?_⟩
  · have hmul_le : rootMultiplicity p.1 (minpoly K f) ≤ 1 := by
      by_contra! hgt
      have hsq_dvd : (X - C p.1) * (X - C p.1) ∣ minpoly K f := by
        rw [← sq]; exact (pow_dvd_pow (X - C p.1) hgt).trans (pow_rootMultiplicity_dvd _ p.1)
      exact (irreducible_X_sub_C p.1).not_isUnit (hsq _ hsq_dvd)
    rw [rootMultiplicity_minpoly_eq_fold_max] at hmul_le
    have hle : p.2 ≤ 1 := (fold_max_le_iff.mp hmul_le) p.2 (mem_jordanBlocks_iff.mp hp)
    have hpos : 0 < p.2 := pos_of_mem_jordanBlocks hp
    omega
  · rw [minpoly_eq_prod_hasEigenvalue hf]
    have hprod_eq :
        ∏ μ ∈ f.finite_hasEigenvalue.toFinset, (X - C μ) ^ (f.jordanPartitionAt μ).fold max 0 =
          ∏ μ ∈ f.finite_hasEigenvalue.toFinset, (X - C μ) := by
      refine Finset.prod_congr rfl fun μ hμ ↦ ?_
      have hne : f.jordanPartitionAt μ ≠ 0 := by
        rw [ne_eq, jordanPartitionAt_eq_zero_iff, not_not]
        exact f.finite_hasEigenvalue.mem_toFinset.mp hμ
      have h1 := hones (μ, (f.jordanPartitionAt μ).fold max 0)
        (mem_jordanBlocks_iff.mpr (fold_max_mem_of_ne_zero hne))
      dsimp at h1; rw [h1, pow_one]
    rw [hprod_eq]
    exact (separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ ↦ id).squarefree

/-- Four-way characterization of semisimplicity for a split endomorphism `f`:
diagonalizability (`⨆ μ, f.eigenspace μ = ⊤`), semisimplicity (`f.IsSemisimple`),
squarefreeness of `minpoly K f`, and all Jordan blocks in `f.jordanBlocks` having size `1`. -/
theorem isSemisimple_tfae_of_iSup_maxGenEigenspace_eq_top {f : End K V}
    (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤) :
    List.TFAE
      [⨆ μ : K, f.eigenspace μ = ⊤,
       f.IsSemisimple,
       Squarefree (minpoly K f),
       ∀ p ∈ f.jordanBlocks, p.2 = 1] := by
  tfae_have 1 → 2 := fun hdiag ↦ TauCeti.isSemisimple_of_iSup_eigenspace_eq_top hdiag
  tfae_have 2 → 1 := fun hss ↦ hss.iSup_maxGenEigenspace_eq_top_iff.mp hf
  tfae_have 2 ↔ 3 :=
    ⟨IsSemisimple.minpoly_squarefree, fun hsq ↦
      isSemisimple_of_squarefree_aeval_eq_zero hsq (minpoly.aeval K f)⟩
  tfae_have 2 ↔ 4 := isSemisimple_iff_forall_mem_jordanBlocks_eq_one hf
  tfae_finish

end PolynomialsAndSemisimplicity

end Module.End

/-! ### 4. Block-diagonal additivity, Jordan bases, and matrix canonical form -/

section DirectSumAndBlockDiagonal

variable {K : Type*} [Field K]

namespace Module.End

/-- `jordanPartitionAt` is additive across finite external direct sums `DirectSum.lmap f`. -/
theorem jordanPartitionAt_lmap {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, End K (M i)) (μ : K) :
    jordanPartitionAt (DirectSum.lmap f) μ = ∑ i, (f i).jordanPartitionAt μ := by
  classical
  have hfin_ker : ∀ k : ℕ,
      Module.finrank K (LinearMap.ker ((DirectSum.lmap f - μ • 1) ^ k)) =
        ∑ i, Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ k)) := fun k ↦ by
    have heq := (genEigenspaceDirectSumEquiv f μ k).finrank_eq
    rw [(DirectSum.linearEquivFunOnFintype K ι _).finrank_eq, Module.finrank_pi_fintype] at heq
    have hL : genEigenspace (DirectSum.lmap f) μ (k : ℕ) =
        LinearMap.ker ((DirectSum.lmap f - μ • 1) ^ k) :=
      genEigenspace_nat
    change Module.finrank K ↥(genEigenspace (DirectSum.lmap f) μ (k : ℕ)) =
        ∑ i, Module.finrank K ↥((f i).genEigenspace μ (k : ℕ)) at heq
    rw [hL] at heq
    refine heq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [genEigenspace_nat]
  refine Multiset.ext.mpr fun m ↦ ?_
  rcases m with _ | k
  · have hg0 : (jordanPartitionAt (DirectSum.lmap f) μ).count 0 = 0 :=
      Multiset.count_eq_zero.mpr fun h ↦ (jordanPartitionAt_pos h).ne' rfl
    have hsum0 : (∑ i, (f i).jordanPartitionAt μ).count 0 = 0 := by
      rw [count_finset_sum]
      exact Finset.sum_eq_zero fun i _ ↦
        Multiset.count_eq_zero.mpr fun h ↦ (jordanPartitionAt_pos h).ne' rfl
    rw [hg0, hsum0]
  · have hle1 (i : ι) (n : ℕ) :
        Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ n)) ≤
          Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ (n + 1))) :=
      Submodule.finrank_mono ((f i - μ • 1).iterateKer.monotone (Nat.le_succ n))
    have hdiff_eq (n : ℕ) :
        Module.finrank K (LinearMap.ker ((DirectSum.lmap f - μ • 1) ^ (n + 1))) -
            Module.finrank K (LinearMap.ker ((DirectSum.lmap f - μ • 1) ^ n)) =
          ∑ i, (Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ (n + 1))) -
            Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ n))) := by
      rw [hfin_ker (n + 1), hfin_ker n]
      exact (Finset.sum_tsub_distrib _ (fun i _ ↦ hle1 i n)).symm
    have hdiff_anti (i : ι) :
        Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ (k + 2))) -
            Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ (k + 1))) ≤
          Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ (k + 1))) -
            Module.finrank K (LinearMap.ker ((f i - μ • (1 : End K (M i))) ^ k)) := by
      rw [← card_filter_jordanPartitionAt (f i) μ (k + 1),
        ← card_filter_jordanPartitionAt (f i) μ k]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x hx ↦ by omega)
    rw [count_finset_sum, count_jordanPartitionAt_succ, hdiff_eq k, hdiff_eq (k + 1),
      show k + 1 + 1 = k + 2 from rfl, ← Finset.sum_tsub_distrib _ (fun i _ ↦ hdiff_anti i)]
    exact Finset.sum_congr rfl fun i _ ↦ (count_jordanPartitionAt_succ (f i) μ k).symm

/-- `jordanBlocks` is additive across finite external direct sums `DirectSum.lmap f`. -/
theorem jordanBlocks_lmap {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (f : ∀ i, End K (M i)) :
    jordanBlocks (DirectSum.lmap f) = ∑ i, (f i).jordanBlocks := by
  classical
  refine Multiset.ext.mpr fun ⟨μ, m⟩ ↦ ?_
  rw [count_finset_sum, count_jordanBlocks, jordanPartitionAt_lmap, count_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (count_jordanBlocks (f i) μ m).symm

end Module.End

namespace Matrix

private def directSumFunEquivPiSigma {o : Type*} (m : o → Type*) [Fintype o] :
    (⨁ i : o, m i → K) ≃ₗ[K] ((Σ i : o, m i) → K) :=
  (DirectSum.linearEquivFunOnFintype K o fun i ↦ m i → K).trans
    { toFun := fun x p ↦ x p.1 p.2
      invFun := fun y i a ↦ y ⟨i, a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma directSumFunEquivPiSigma_conj_lmap {o : Type*} {m : o → Type*} [Fintype o]
    [DecidableEq o] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i : o, Matrix (m i) (m i) K) :
    (directSumFunEquivPiSigma m).conj (DirectSum.lmap fun i ↦ toLin' (B i)) =
      toLin' (Matrix.blockDiagonal' B) := by
  classical
  refine LinearMap.ext fun y ↦ funext fun ⟨i, a⟩ ↦ ?_
  simp only [LinearEquiv.conj_apply, directSumFunEquivPiSigma, Matrix.toLin'_apply',
    Matrix.mulVecLin_apply]
  have hsum : (Matrix.blockDiagonal' B *ᵥ y) ⟨i, a⟩ = ∑ b : m i, B i a b * y ⟨i, b⟩ := by
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.blockDiagonal'_apply_eq]
    · intro j _ hji; exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hsum]; rfl

/-- `jordanPartitionAt` is additive over dependent block-diagonal matrices
`Matrix.blockDiagonal' B`. -/
theorem jordanPartitionAt_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (B : ∀ i : o, Matrix (m i) (m i) K) (μ : K) :
    Module.End.jordanPartitionAt (toLin' (Matrix.blockDiagonal' B)) μ =
      ∑ i, Module.End.jordanPartitionAt (toLin' (B i)) μ := by
  rw [← directSumFunEquivPiSigma_conj_lmap B, Module.End.jordanPartitionAt_conj,
    Module.End.jordanPartitionAt_lmap]

/-- `jordanBlocks` is additive over dependent block-diagonal matrices
`Matrix.blockDiagonal' B`. -/
theorem jordanBlocks_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (B : ∀ i : o, Matrix (m i) (m i) K) :
    Module.End.jordanBlocks (toLin' (Matrix.blockDiagonal' B)) =
      ∑ i, Module.End.jordanBlocks (toLin' (B i)) := by
  rw [← directSumFunEquivPiSigma_conj_lmap B, Module.End.jordanBlocks_conj,
    Module.End.jordanBlocks_lmap]

private lemma toLin'_reindex_eq_conj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix m m K) :
    toLin' (M.reindex e e) = (LinearEquiv.funCongrLeft K K e.symm).conj (toLin' M) := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_reindex]; ext x i; rfl

private lemma jordanBlocks_of_single_eigenvalue {m : ℕ} {A : Matrix (Fin m) (Fin m) K}
    {μ : K} (hm : 0 < m) (hchar : A.charpoly = (X - C μ) ^ m)
    (hpart : ∀ (hf : IsNilpotent (toLin' (A - μ • 1))),
      (Module.End.jordanPartition (toLin' (A - μ • 1)) hf).parts = {m}) :
    Module.End.jordanBlocks (toLin' A) = {(μ, m)} := by
  classical
  let f : Module.End K (Fin m → K) := toLin' A
  have hf_char : f.charpoly = (X - C μ) ^ m := (Matrix.charpoly_mulVecLin A).trans hchar
  have heig : ∀ ν : K, f.HasEigenvalue ν ↔ ν = μ := fun ν ↦ by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hf_char, IsRoot.def, eval_pow, eval_sub,
      eval_X, eval_C, pow_eq_zero_iff hm.ne', sub_eq_zero]
  have hnil_mat : IsNilpotent (toLin' (A - μ • 1)) := by
    have haeval : aeval f ((X - C μ) ^ m) = 0 := hf_char ▸ LinearMap.aeval_self_charpoly f
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at haeval
    exact ⟨m, by simpa [f, map_sub, map_smul, Module.End.one_eq_id] using haeval⟩
  have hmax : f.maxGenEigenspace μ = ⊤ := by
    rw [eq_top_iff]; intro x _; obtain ⟨N, hN⟩ := hnil_mat
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨N, by
      simpa [f, map_sub, map_smul, Module.End.one_eq_id] using LinearMap.congr_fun hN x⟩
  let eTop : f.maxGenEigenspace μ ≃ₗ[K] (Fin m → K) := LinearEquiv.ofTop (f.maxGenEigenspace μ) hmax
  have hconj :
      eTop.conj (LinearMap.restrict (f - algebraMap K (Module.End K (Fin m → K)) μ)
        (Module.End.mapsTo_maxGenEigenspace_of_comm
          (Algebra.mul_sub_algebraMap_commutes f μ) μ)) = toLin' (A - μ • 1) := by
    refine LinearMap.ext fun v ↦ ?_
    change (f - algebraMap K (Module.End K (Fin m → K)) μ) v = toLin' (A - μ • 1) v
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, Matrix.toLin'_apply' 1,
      Matrix.mulVecLin_one]
    rfl
  have hpart_μ : f.jordanPartitionAt μ = {m} := by
    rw [Module.End.jordanPartitionAt_eq_parts]
    have heq := (Module.End.exists_linearEquiv_conj_eq_iff_jordanPartition_parts_eq _ _
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ) hnil_mat).mp ⟨eTop, hconj⟩
    rw [heq, hpart hnil_mat]
  have hfin : f.finite_hasEigenvalue.toFinset = {μ} := by ext ν; simp [heig]
  change f.jordanBlocks = _
  rw [Module.End.jordanBlocks_def, hfin, Finset.sum_singleton, hpart_μ, Multiset.map_singleton]

/-- The canonical Jordan block multiset of `toLin' (jordanFormBlock μ m)` is `{(μ, m)}` when `0 < m`
and `0` when `m = 0`. -/
theorem jordanBlocks_toLin'_jordanFormBlock (μ : K) (m : ℕ) :
    Module.End.jordanBlocks (toLin' (jordanFormBlock μ m)) = if m = 0 then 0 else {(μ, m)} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_left rfl]
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨v, -, hv0⟩ := (Module.End.hasEigenvalue_of_mem_jordanBlocks hp).exists_hasEigenvector
    exact hv0 (Subsingleton.elim v 0)
  · rw [ite_eq_right hm.ne']
    refine jordanBlocks_of_single_eigenvalue hm (charpoly_jordanFormBlock μ m) fun hf ↦ ?_
    rw [jordanPartition_toLin'_jordanFormBlock_sub_smul μ m hf, ite_eq_right hm.ne']

/-- For `0 < m`, `Module.End.jordanBlocks (toLin' (jordanFormBlock μ m)) = {(μ, m)}`. -/
theorem jordanBlocks_toLin'_jordanFormBlock_of_pos (μ : K) {m : ℕ} (hm : 0 < m) :
    Module.End.jordanBlocks (toLin' (jordanFormBlock μ m)) = {(μ, m)} := by
  rw [jordanBlocks_toLin'_jordanFormBlock, ite_eq_right hm.ne']

/-- For `m = 0`, `Module.End.jordanBlocks (toLin' (jordanFormBlock μ 0)) = 0`. -/
@[simp]
theorem jordanBlocks_toLin'_jordanFormBlock_zero (μ : K) :
    Module.End.jordanBlocks (toLin' (jordanFormBlock μ 0)) = 0 := by
  rw [jordanBlocks_toLin'_jordanFormBlock, ite_eq_left rfl]

/-- For `μ ≠ 0`, the canonical Jordan block multiset of `toLin' ((jordanFormBlock μ m)⁻¹)` is
`{(μ⁻¹, m)}` when `0 < m` and `0` when `m = 0`. -/
theorem jordanBlocks_toLin'_inv_jordanFormBlock {μ : K} (hμ : μ ≠ 0) (m : ℕ) :
    Module.End.jordanBlocks (toLin' ((jordanFormBlock μ m)⁻¹)) =
      if m = 0 then 0 else {(μ⁻¹, m)} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ite_eq_left rfl]
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨v, -, hv0⟩ := (Module.End.hasEigenvalue_of_mem_jordanBlocks hp).exists_hasEigenvector
    exact hv0 (Subsingleton.elim v 0)
  · rw [ite_eq_right hm.ne']
    have hdet : IsUnit (jordanFormBlock μ m).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jordanFormBlock_of_isUnit hμ.isUnit m)
    let _ : Invertible (jordanFormBlock μ m) := invertibleOfIsUnitDet _ hdet
    have htri : ((jordanFormBlock μ m)⁻¹).IsUpperTriangular :=
      blockTriangular_inv_of_blockTriangular (blockTriangular_jordanFormBlock μ m)
    have hchar : ((jordanFormBlock μ m)⁻¹).charpoly = (X - C μ⁻¹) ^ m := by
      rw [Matrix.charpoly_of_isUpperTriangular _ htri]
      have hdiag : ∀ i : Fin m, (jordanFormBlock μ m)⁻¹ i i = μ⁻¹ := fun i ↦ by
        simp [inv_jordanFormBlock_apply hμ]
      simp [hdiag, Finset.prod_const]
    refine jordanBlocks_of_single_eigenvalue hm hchar fun hf ↦ ?_
    rw [jordanPartition_toLin'_inv_jordanFormBlock_sub_smul_inv hμ m hf, ite_eq_right hm.ne']

/-- Every Jordan block direct sum `toLin' (jordanBlockDirectSum blocks)` is split over `K`. -/
theorem iSup_maxGenEigenspace_toLin'_jordanBlockDirectSum_eq_top (blocks : List (K × ℕ)) :
    ⨆ μ : K, Module.End.maxGenEigenspace (toLin' (jordanBlockDirectSum blocks)) μ = ⊤ := by
  rw [jordanBlockDirectSum_def, toLin'_reindex_eq_conj, ← directSumFunEquivPiSigma_conj_lmap]
  simp only [Module.End.maxGenEigenspace_conj]
  suffices hds : ⨆ μ : K, Module.End.maxGenEigenspace
      (DirectSum.lmap fun k : Fin blocks.length ↦
        toLin' (jordanFormBlock (blocks[k]).1 (blocks[k]).2)) μ = ⊤ by
    have h1 : ⨆ μ : K, ((Module.End.maxGenEigenspace
        (DirectSum.lmap fun k : Fin blocks.length ↦
          toLin' (jordanFormBlock (blocks[k]).1 (blocks[k]).2)) μ).map
        (directSumFunEquivPiSigma _).toLinearMap) = ⊤ := by
      rw [← Submodule.map_iSup, hds, Submodule.map_top, LinearEquiv.range]
    have h2 := congrArg
      (Submodule.map (LinearEquiv.funCongrLeft K K (jordanListEquiv blocks).symm).toLinearMap) h1
    simpa [Submodule.map_iSup, LinearEquiv.range] using h2
  rw [eq_top_iff]; rintro x -
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of k v =>
    refine Submodule.mem_iSup_of_mem (blocks[k]).1 ?_
    refine Module.End.of_mem_genEigenspace_directSum_lmap
      (fun j : Fin blocks.length ↦ toLin' (jordanFormBlock (blocks[j]).1 (blocks[j]).2))
      (blocks[k]).1 ⊤ k ⟨v, ?_⟩
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨(blocks[k]).2, ?_⟩
    have hnil : (toLin' (jordanFormBlock (blocks[k]).1 (blocks[k]).2 -
        (blocks[k]).1 • (1 : Matrix (Fin (blocks[k]).2) (Fin (blocks[k]).2) K))) ^
        (blocks[k]).2 = 0 := by
      rw [jordanFormBlock_sub_smul, Matrix.toLin'_apply', ← Matrix.mulVecLin_pow,
        PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, Matrix.mulVecLin_zero]
    simpa [map_sub, map_smul, Module.End.one_eq_id] using LinearMap.congr_fun hnil v
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private lemma sum_fin_singleton {β : Type*} : ∀ (n : ℕ) (g : Fin n → β),
    (∑ k : Fin n, ({g k} : Multiset β)) = (List.ofFn g : Multiset β)
  | 0, _ => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, ← Multiset.cons_coe, sum_fin_singleton n,
      Multiset.singleton_add]

private lemma sum_fin_length_singleton_map {α β : Type*} (l : List α) (f : α → β) :
    (∑ k : Fin l.length, ({f l[k]} : Multiset β)) = (l.map f : Multiset β) := by
  rw [sum_fin_singleton, show List.ofFn (fun k : Fin l.length ↦ f l[k]) = l.map f from
    List.ext_getElem (by simp) (by simp)]

/-- When every block in `blocks` has positive size, `toLin' (jordanBlockDirectSum blocks)` has
canonical Jordan block multiset `(blocks : Multiset (K × ℕ))`. -/
theorem jordanBlocks_toLin'_jordanBlockDirectSum {blocks : List (K × ℕ)}
    (hpos : ∀ p ∈ blocks, 0 < p.2) :
    Module.End.jordanBlocks (toLin' (jordanBlockDirectSum blocks)) =
      (blocks : Multiset (K × ℕ)) := by
  rw [jordanBlockDirectSum_def, toLin'_reindex_eq_conj, Module.End.jordanBlocks_conj,
    jordanBlocks_blockDiagonal']
  have hblk :
      (∑ k : Fin blocks.length,
          Module.End.jordanBlocks (toLin' (jordanFormBlock (blocks[k]).1 (blocks[k]).2))) =
        ∑ k : Fin blocks.length, ({blocks[k]} : Multiset (K × ℕ)) :=
    Finset.sum_congr rfl fun k _ ↦
      jordanBlocks_toLin'_jordanFormBlock_of_pos (blocks[k]).1
        (hpos blocks[k] (List.getElem_mem k.isLt))
  rw [hblk]; simpa using sum_fin_length_singleton_map blocks id

end Matrix

namespace Module.End

/-- **Jordan block basis existence for split endomorphisms**: if `f : End K V` is split over `K`
and `blocks : List (K × ℕ)` enumerates `f.jordanBlocks`, there exists a `K`-basis `b` of `V`
indexed by `Fin (blocks.map Prod.snd).sum` in which the matrix of `f` is
`Matrix.jordanBlockDirectSum blocks`. -/
theorem exists_basis_toMatrix_eq_jordanBlockDirectSum {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : End K V} (hf : ⨆ μ : K, f.maxGenEigenspace μ = ⊤)
    (blocks : List (K × ℕ)) (hblocks : (blocks : Multiset (K × ℕ)) = f.jordanBlocks) :
    ∃ b : Module.Basis (Fin (blocks.map Prod.snd).sum) K V,
      LinearMap.toMatrix b b f = Matrix.jordanBlockDirectSum blocks := by
  have hpos : ∀ p ∈ blocks, 0 < p.2 := fun p hp ↦
    pos_of_mem_jordanBlocks (hblocks ▸ Multiset.mem_coe.mpr hp)
  let g : End K (Fin (blocks.map Prod.snd).sum → K) :=
    Matrix.toLin' (Matrix.jordanBlockDirectSum blocks)
  have hg_split := Matrix.iSup_maxGenEigenspace_toLin'_jordanBlockDirectSum_eq_top blocks
  have hjb : g.jordanBlocks = f.jordanBlocks :=
    (Matrix.jordanBlocks_toLin'_jordanBlockDirectSum hpos).trans hblocks
  obtain ⟨e, he⟩ := (exists_linearEquiv_conj_eq_iff_jordanBlocks_eq hg_split hf).mpr hjb
  refine ⟨(Pi.basisFun K (Fin (blocks.map Prod.snd).sum)).map e, ?_⟩
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, ← he]
  have hcomp : e.symm.toLinearMap ∘ₗ e.conj g ∘ₗ e.toLinearMap = g := by
    ext x; simp [LinearEquiv.conj_apply]
  rw [hcomp, LinearMap.toMatrix_eq_toMatrix']
  exact Matrix.toMatrix'_mulVecLin _

end Module.End

namespace Matrix

/-- For a split matrix `A : Matrix (Fin n) (Fin n) K`, there exists a list `blocks : List (K × ℕ)`
of positive-size blocks representing `Module.End.jordanBlocks (toLin' A)` with total size `n`, and
`g : GL (Fin n) K`, such that `g * A * g⁻¹` is the reindexed `jordanBlockDirectSum blocks`. -/
theorem exists_jordanBlockDirectSum_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hsplit : ⨆ μ : K, Module.End.maxGenEigenspace (toLin' A) μ = ⊤) :
    ∃ blocks : List (K × ℕ),
      (∀ p ∈ blocks, 0 < p.2) ∧
      (blocks : Multiset (K × ℕ)) = Module.End.jordanBlocks (toLin' A) ∧
      ∃ hsum : (blocks.map Prod.snd).sum = n,
      ∃ g : GL (Fin n) K,
        (g : Matrix (Fin n) (Fin n) K) * A * (g⁻¹ : Matrix (Fin n) (Fin n) K) =
          (jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum) := by
  let blocks : List (K × ℕ) := (Module.End.jordanBlocks (toLin' A)).toList
  have hcoe : (blocks : Multiset (K × ℕ)) = Module.End.jordanBlocks (toLin' A) :=
    Multiset.coe_toList _
  have hpos : ∀ p ∈ blocks, 0 < p.2 := fun p hp ↦
    Module.End.pos_of_mem_jordanBlocks (hcoe ▸ Multiset.mem_coe.mpr hp)
  have hsum : (blocks.map Prod.snd).sum = n := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe,
      Module.End.sum_snd_jordanBlocks_eq_finrank hsplit, Module.finrank_fin_fun]
  let D := (jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum)
  have hD_split : ⨆ μ : K, Module.End.maxGenEigenspace (toLin' D) μ = ⊤ := by
    rw [toLin'_reindex_eq_conj (finCongr hsum)]
    simp only [Module.End.maxGenEigenspace_conj]
    rw [← Submodule.map_iSup, iSup_maxGenEigenspace_toLin'_jordanBlockDirectSum_eq_top,
      Submodule.map_top, LinearEquiv.range]
  have hD_jb : Module.End.jordanBlocks (toLin' D) = Module.End.jordanBlocks (toLin' A) := by
    rw [toLin'_reindex_eq_conj, Module.End.jordanBlocks_conj,
      jordanBlocks_toLin'_jordanBlockDirectSum hpos, hcoe]
  obtain ⟨e, he⟩ :=
    (Module.End.exists_linearEquiv_conj_eq_iff_jordanBlocks_eq hsplit hD_split).mpr hD_jb.symm
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
    (mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr ⟨e, he⟩ :
      D ∈ MulAction.orbit (ConjAct (GL (Fin n) K)) A)
  obtain ⟨g, rfl⟩ := ConjAct.toConjAct.surjective u
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hu
  exact ⟨blocks, hpos, hcoe, hsum, g, by rwa [← GeneralLinearGroup.coe_inv]⟩

/-- Over an algebraically closed field `K`, every matrix `A : Matrix (Fin n) (Fin n) K` is
`GL (Fin n) K`-conjugate to a reindexed `jordanBlockDirectSum blocks` representing
`Module.End.jordanBlocks (toLin' A)`. -/
theorem exists_jordanBlockDirectSum_conj_of_isAlgClosed [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ blocks : List (K × ℕ),
      (∀ p ∈ blocks, 0 < p.2) ∧
      (blocks : Multiset (K × ℕ)) = Module.End.jordanBlocks (toLin' A) ∧
      ∃ hsum : (blocks.map Prod.snd).sum = n,
      ∃ g : GL (Fin n) K,
        (g : Matrix (Fin n) (Fin n) K) * A * (g⁻¹ : Matrix (Fin n) (Fin n) K) =
          (jordanBlockDirectSum blocks).reindex (finCongr hsum) (finCongr hsum) :=
  exists_jordanBlockDirectSum_conj A (Module.End.iSup_maxGenEigenspace_eq_top _)

end Matrix

end DirectSumAndBlockDiagonal

/-! ### 5. `SL(n, K)` vs `GL(n, K)` conjugacy orbits over algebraically closed fields -/

section SLOrbits

namespace Matrix

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field `K`, two square matrices lie in the same `GL`-conjugacy
orbit if and only if they have the same canonical Jordan block multiset. -/
theorem mem_orbit_gl_iff_jordanBlocks_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι K} :
    B ∈ MulAction.orbit (ConjAct (GL ι K)) A ↔
      Module.End.jordanBlocks (toLin' A) = Module.End.jordanBlocks (toLin' B) := by
  rw [mem_orbit_conjAct_iff_exists_linearEquiv_conj,
    Module.End.exists_linearEquiv_conj_eq_iff_jordanBlocks_eq_of_isAlgClosed]

/-- Over an algebraically closed field `K`, the `SL(n, K)`- and `GL(n, K)`-conjugacy orbits of
any `n × n` matrix coincide. -/
theorem mem_orbit_sl_iff_mem_orbit_gl {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} :
    B ∈ MulAction.orbit (ConjAct (SL(n, K))) A ↔
      B ∈ MulAction.orbit (ConjAct (GL (Fin n) K)) A := by
  refine ⟨fun h ↦ GeneralLinearGroup.orbit_conjAct_specialLinearGroup_subset A h, fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp h
  obtain ⟨g, rfl⟩ := ConjAct.toConjAct.surjective u
  rw [GeneralLinearGroup.toConjAct_smul_mem_orbit_specialLinearGroup_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Subsingleton.elim _ _,
      congrArg GeneralLinearGroup.det (Units.ext (Subsingleton.elim _ _))⟩
  · obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq (g.det : K) hn
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
      g.det.ne_zero (by rw [h0, zero_pow hn.ne'] at hc₀; exact hc₀.symm)
    let u₀ : Kˣ := Units.mk0 c₀ hc₀_ne
    refine ⟨GeneralLinearGroup.scalar (Fin n) u₀, ?_, ?_⟩
    · rw [GeneralLinearGroup.coe_scalar, Units.val_mk0]
      exact scalar_commute c₀ (Commute.all c₀) A
    · ext; rw [GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, Fintype.card_fin]; exact hc₀

/-- Over an algebraically closed field `K`, `B` lies in the `SL(n, K)`-conjugacy orbit of `A` if
and only if `Module.End.jordanBlocks (toLin' A) = Module.End.jordanBlocks (toLin' B)`. -/
theorem mem_orbit_sl_iff_jordanBlocks_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} :
    B ∈ MulAction.orbit (ConjAct (SL(n, K))) A ↔
      Module.End.jordanBlocks (toLin' A) = Module.End.jordanBlocks (toLin' B) :=
  mem_orbit_sl_iff_mem_orbit_gl.trans mem_orbit_gl_iff_jordanBlocks_eq

/-- Over an algebraically closed field `K`, two `n × n` matrices `A` and `B` are
`SL(n, K)`-conjugate if and only if
`Module.End.jordanBlocks (toLin' A) = Module.End.jordanBlocks (toLin' B)`. -/
theorem exists_sl_conj_eq_iff_jordanBlocks_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} :
    (∃ Q : SL(n, K),
        (Q : Matrix (Fin n) (Fin n) K) * A * ((Q⁻¹ : SL(n, K)) : Matrix (Fin n) (Fin n) K) = B) ↔
      Module.End.jordanBlocks (toLin' A) = Module.End.jordanBlocks (toLin' B) := by
  rw [← mem_orbit_sl_iff_jordanBlocks_eq, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨ConjAct.toConjAct Q, by simpa [ConjAct.specialLinearGroup_smul_def]⟩,
    fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := ConjAct.toConjAct.surjective u
  exact ⟨Q, by simpa [ConjAct.specialLinearGroup_smul_def] using hu⟩

end Matrix

end SLOrbits

/-! ### 6. Complex conjugate-inverse Jordan blocks -/

section ComplexConjInv

namespace Module.End

/-- Every Jordan block of an invertible endomorphism has a nonzero eigenvalue parameter. -/
theorem ne_zero_of_isUnit_of_mem_jordanBlocks {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : End K V} (hf : IsUnit f) {p : K × ℕ}
    (hp : p ∈ f.jordanBlocks) : p.1 ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := (hasEigenvalue_of_mem_jordanBlocks hp).exists_hasEigenvector
  obtain ⟨u, hu⟩ := hf
  intro h0
  rw [h0, mem_eigenspace_iff, zero_smul] at hv
  have hv' : ((u⁻¹ : (End K V)ˣ).val * f) v = v := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rfl
  rw [mul_apply_eq_comp, hv, map_zero] at hv'
  exact hv0 hv'.symm

end Module.End

namespace Matrix

/-- Every Jordan block of a matrix with unit determinant has a nonzero eigenvalue parameter. -/
theorem ne_zero_of_isUnit_det_of_mem_jordanBlocks {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} (hdet : IsUnit A.det) {p : K × ℕ}
    (hp : p ∈ Module.End.jordanBlocks (toLin' A)) : p.1 ≠ 0 :=
  Module.End.ne_zero_of_isUnit_of_mem_jordanBlocks
    (Matrix.isUnit_mulVecLin_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hdet)) hp

private lemma conj_inv_eq_inv_of_conj_eq {n : ℕ} {P : GL (Fin n) ℂ}
    {M N : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    (hconj : (P : Matrix (Fin n) (Fin n) ℂ) * M *
      ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = N) :
    (P : Matrix (Fin n) (Fin n) ℂ) * M⁻¹ *
      ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = N⁻¹ := by
  symm; refine Matrix.inv_eq_right_inv ?_; rw [← hconj]
  have hP : ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (P : Matrix (Fin n) (Fin n) ℂ) = 1 := congrArg Units.val (inv_mul_cancel P)
  have hP' : (P : Matrix (Fin n) (Fin n) ℂ) *
      ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := congrArg Units.val (mul_inv_cancel P)
  calc ((P : Matrix (Fin n) (Fin n) ℂ) * M * ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
        ((P : Matrix (Fin n) (Fin n) ℂ) * M⁻¹ * ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
      = (P : Matrix (Fin n) (Fin n) ℂ) * M *
          (((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (P : Matrix (Fin n) (Fin n) ℂ)) *
          M⁻¹ * ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by simp only [Matrix.mul_assoc]
    _ = (P : Matrix (Fin n) (Fin n) ℂ) * (M * M⁻¹) *
          ((P⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one, hP']

private lemma reindex_inv {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (e : m ≃ k) {M : Matrix m m ℂ} (hM : IsUnit M.det) :
    (M.reindex e e)⁻¹ = M⁻¹.reindex e e := by
  refine Matrix.inv_eq_right_inv ?_
  change Matrix.reindexRingEquiv ℂ e M * Matrix.reindexRingEquiv ℂ e M⁻¹ = 1
  rw [← map_mul, Matrix.mul_nonsing_inv M hM, map_one]

/-- **Complex conjugate-inverse Jordan block law**: for an invertible complex matrix
`A : Matrix (Fin n) (Fin n) ℂ`, the canonical Jordan block multiset of `(A.map star)⁻¹` is
obtained by mapping each `(μ, m)` in `Module.End.jordanBlocks (toLin' A)` to
`((star μ)⁻¹, m)`. -/
theorem jordanBlocks_toLin'_inv_star_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : IsUnit A.det) :
    Module.End.jordanBlocks (toLin' ((A.map star)⁻¹)) =
      (Module.End.jordanBlocks (toLin' A)).map fun p ↦ ((star p.1)⁻¹, p.2) := by
  obtain ⟨blocks, hpos, hjb, hsum, g, hconj⟩ := exists_jordanBlockDirectSum_conj_of_isAlgClosed A
  have hblocks_ne : ∀ b ∈ blocks, b.1 ≠ 0 := fun b hb ↦
    ne_zero_of_isUnit_det_of_mem_jordanBlocks hdet (hjb ▸ Multiset.mem_coe.mpr hb)
  let eSum : Fin (blocks.map Prod.snd).sum ≃ Fin n := finCongr hsum
  let D := (jordanBlockDirectSum blocks).reindex eSum eSum
  let gbar : GL (Fin n) ℂ := GeneralLinearGroup.map (starRingEnd ℂ) g
  have hAbar_conj :
      (gbar : Matrix (Fin n) (Fin n) ℂ) * (A.map star) *
          ((gbar⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = D.map star := by
    have hA_conj :
        (g : Matrix (Fin n) (Fin n) ℂ) * A *
          ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = D := by
      simpa [D, eSum, GeneralLinearGroup.coe_inv] using hconj
    have hmap := congrArg ((starRingEnd ℂ).mapMatrix) hA_conj
    simp only [map_mul] at hmap
    have h2 : (starRingEnd ℂ).mapMatrix ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        ((gbar⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← map_inv (GeneralLinearGroup.map (starRingEnd ℂ)) g]; rfl
    rwa [h2] at hmap
  have hAbar_det : IsUnit (A.map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix A).det
    rw [← RingHom.map_det]; exact hdet.map (starRingEnd ℂ)
  have horbit : (D.map star)⁻¹ ∈ MulAction.orbit (ConjAct (GL (Fin n) ℂ)) (A.map star)⁻¹ :=
    MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct gbar, by
      simpa [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using
        conj_inv_eq_inv_of_conj_eq hAbar_det hAbar_conj⟩
  let blocks' : List (ℂ × ℕ) := blocks.map fun b ↦ (star b.1, b.2)
  let e' : Fin (blocks'.map Prod.snd).sum ≃ Fin (blocks.map Prod.snd).sum :=
    finCongr (by simp [blocks', Function.comp_def])
  have hDstar : D.map star = ((jordanBlockDirectSum blocks').reindex e' e').reindex eSum eSum := by
    have hDs : D.map star = ((jordanBlockDirectSum blocks).map star).reindex eSum eSum := rfl
    rw [hDs, jordanBlockDirectSum_map_star blocks]
  have hblocks'_ne : ∀ b ∈ blocks', 0 < b.2 → b.1 ≠ 0 := fun b hb _ ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact star_ne_zero.mpr (hblocks_ne a ha)
  have hDstar_unit : IsUnit (jordanBlockDirectSum blocks').det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_jordanBlockDirectSum_iff blocks').mpr fun b hb hm ↦ (hblocks'_ne b hb hm).isUnit)
  have hDstar_inv : (D.map star)⁻¹ =
      (((jordanBlockDirectSum blocks')⁻¹).reindex e' e').reindex eSum eSum := by
    rw [hDstar, reindex_inv eSum (by rwa [Matrix.det_reindex_self]), reindex_inv e' hDstar_unit]
  have hblk_eq : (fun k : Fin blocks'.length ↦
      (blocks'[k]).1⁻¹ •
        PaperLib.Matrix.superdiagonalShiftInv (blocks'[k]).2 (blocks'[k]).1⁻¹) =
      fun k : Fin blocks'.length ↦ (jordanFormBlock (blocks'[k]).1 (blocks'[k]).2)⁻¹ := by
    funext k
    have hk_mem := List.getElem_mem k.isLt
    obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hk_mem
    have hpos_k : 0 < (blocks'[k]).2 := (congrArg Prod.snd ha_eq.symm) ▸ hpos a ha
    rw [← inv_jordanFormBlock (hblocks'_ne blocks'[k] hk_mem hpos_k) (blocks'[k]).2]
  rw [mem_orbit_gl_iff_jordanBlocks_eq.mp horbit, hDstar_inv, toLin'_reindex_eq_conj eSum,
    Module.End.jordanBlocks_conj, toLin'_reindex_eq_conj e', Module.End.jordanBlocks_conj,
    inv_jordanBlockDirectSum hblocks'_ne, hblk_eq,
    toLin'_reindex_eq_conj (jordanListEquiv blocks'), Module.End.jordanBlocks_conj,
    jordanBlocks_blockDiagonal']
  have hsum_blk :
      (∑ k : Fin blocks'.length,
          Module.End.jordanBlocks (toLin' ((jordanFormBlock (blocks'[k]).1 (blocks'[k]).2)⁻¹))) =
        ∑ k : Fin blocks'.length, ({((blocks'[k]).1⁻¹, (blocks'[k]).2)} : Multiset (ℂ × ℕ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem := List.getElem_mem k.isLt
    obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp hk_mem
    have hpos_k : 0 < (blocks'[k]).2 := (congrArg Prod.snd ha_eq.symm) ▸ hpos a ha
    rw [jordanBlocks_toLin'_inv_jordanFormBlock (hblocks'_ne blocks'[k] hk_mem hpos_k) _,
      ite_eq_right hpos_k.ne']
  rw [hsum_blk, sum_fin_length_singleton_map blocks' fun p ↦ (p.1⁻¹, p.2), ← hjb]
  simp [blocks', Multiset.map_coe, Function.comp_def]

end Matrix

end ComplexConjInv

/-! ### 7. Concrete rational and complex witnesses -/

section Witnesses

namespace Matrix

/-- Concrete `Fin 3` rational witness separating `A := jordanBlockDirectSum [(2, 2), (2, 1)]` and
`B := jordanBlockDirectSum [(2, 3)]`: both split over `ℚ` with characteristic polynomial
`(X - C 2) ^ 3`, yet their canonical Jordan block multisets differ (`{(2, 2), (2, 1)}` vs
`{(2, 3)}`), proving non-conjugacy in `GL (Fin 3) ℚ`, and neither is semisimple whereas
`jordanBlockDirectSum [(2, 1), (2, 1), (2, 1)]` is semisimple. -/
theorem jordanBlocks_fin_three_rat_witness :
    let eA : Fin ([((2 : ℚ), 2), (2, 1)].map Prod.snd).sum ≃ Fin 3 := finCongr (by decide)
    let eB : Fin ([((2 : ℚ), 3)].map Prod.snd).sum ≃ Fin 3 := finCongr (by decide)
    let eS : Fin ([((2 : ℚ), 1), (2, 1), (2, 1)].map Prod.snd).sum ≃ Fin 3 := finCongr (by decide)
    let A : Matrix (Fin 3) (Fin 3) ℚ := (jordanBlockDirectSum [((2 : ℚ), 2), (2, 1)]).reindex eA eA
    let B : Matrix (Fin 3) (Fin 3) ℚ := (jordanBlockDirectSum [((2 : ℚ), 3)]).reindex eB eB
    let S : Matrix (Fin 3) (Fin 3) ℚ :=
      (jordanBlockDirectSum [((2 : ℚ), 1), (2, 1), (2, 1)]).reindex eS eS
    A.charpoly = (X - C 2) ^ 3 ∧
      B.charpoly = (X - C 2) ^ 3 ∧
      Module.End.jordanBlocks (toLin' A) = {(2, 2), (2, 1)} ∧
      Module.End.jordanBlocks (toLin' B) = {(2, 3)} ∧
      Module.End.jordanBlocks (toLin' A) ≠ Module.End.jordanBlocks (toLin' B) ∧
      (¬ ∃ e : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), e.conj (toLin' A) = toLin' B) ∧
      B ∉ MulAction.orbit (ConjAct (GL (Fin 3) ℚ)) A ∧
      ¬ Module.End.IsSemisimple (toLin' A) ∧
      ¬ Module.End.IsSemisimple (toLin' B) ∧
      Module.End.IsSemisimple (toLin' S) := by
  intro eA eB eS A B S
  have hcharA : A.charpoly = (X - C 2) ^ 3 := by
    rw [show A = (jordanBlockDirectSum [((2 : ℚ), 2), (2, 1)]).reindex eA eA from rfl,
      Matrix.charpoly_reindex, charpoly_jordanBlockDirectSum]
    simp; ring
  have hcharB : B.charpoly = (X - C 2) ^ 3 := by
    rw [show B = (jordanBlockDirectSum [((2 : ℚ), 3)]).reindex eB eB from rfl,
      Matrix.charpoly_reindex, charpoly_jordanBlockDirectSum]
    simp
  have hjbA : Module.End.jordanBlocks (toLin' A) = {(2, 2), (2, 1)} := by
    rw [show A = (jordanBlockDirectSum [((2 : ℚ), 2), (2, 1)]).reindex eA eA from rfl,
      toLin'_reindex_eq_conj, Module.End.jordanBlocks_conj,
      jordanBlocks_toLin'_jordanBlockDirectSum (by decide)]
    rfl
  have hjbB : Module.End.jordanBlocks (toLin' B) = {(2, 3)} := by
    rw [show B = (jordanBlockDirectSum [((2 : ℚ), 3)]).reindex eB eB from rfl,
      toLin'_reindex_eq_conj, Module.End.jordanBlocks_conj,
      jordanBlocks_toLin'_jordanBlockDirectSum (by decide)]
    rfl
  have hjbS : Module.End.jordanBlocks (toLin' S) = {(2, 1), (2, 1), (2, 1)} := by
    rw [show S = (jordanBlockDirectSum [((2 : ℚ), 1), (2, 1), (2, 1)]).reindex eS eS from rfl,
      toLin'_reindex_eq_conj, Module.End.jordanBlocks_conj,
      jordanBlocks_toLin'_jordanBlockDirectSum (by decide)]
    rfl
  have hne_jb : Module.End.jordanBlocks (toLin' A) ≠ Module.End.jordanBlocks (toLin' B) := by
    rw [hjbA, hjbB]; intro h; have hcard := congrArg Multiset.card h; simp at hcard
  have hsplit_reidx : ∀ {l : List (ℚ × ℕ)} (e : Fin (l.map Prod.snd).sum ≃ Fin 3),
      ⨆ μ : ℚ, Module.End.maxGenEigenspace (toLin' ((jordanBlockDirectSum l).reindex e e)) μ = ⊤ :=
    fun {l} e ↦ by
      rw [toLin'_reindex_eq_conj e]
      simp only [Module.End.maxGenEigenspace_conj]
      rw [← Submodule.map_iSup, iSup_maxGenEigenspace_toLin'_jordanBlockDirectSum_eq_top,
        Submodule.map_top, LinearEquiv.range]
  have hsplitA : ⨆ μ : ℚ, Module.End.maxGenEigenspace (toLin' A) μ = ⊤ := hsplit_reidx eA
  have hsplitB : ⨆ μ : ℚ, Module.End.maxGenEigenspace (toLin' B) μ = ⊤ := hsplit_reidx eB
  have hsplitS : ⨆ μ : ℚ, Module.End.maxGenEigenspace (toLin' S) μ = ⊤ := hsplit_reidx eS
  have hnconj : ¬ ∃ e : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), e.conj (toLin' A) = toLin' B := by
    rw [Module.End.exists_linearEquiv_conj_eq_iff_jordanBlocks_eq hsplitA hsplitB]; exact hne_jb
  have hnorb : B ∉ MulAction.orbit (ConjAct (GL (Fin 3) ℚ)) A := by
    rw [mem_orbit_conjAct_iff_exists_linearEquiv_conj]; exact hnconj
  have hnssA : ¬ Module.End.IsSemisimple (toLin' A) := by
    rw [Module.End.isSemisimple_iff_forall_mem_jordanBlocks_eq_one hsplitA, hjbA]
    intro h; have h2 : (2 : ℕ) = 1 := h (2, 2) (by simp); omega
  have hnssB : ¬ Module.End.IsSemisimple (toLin' B) := by
    rw [Module.End.isSemisimple_iff_forall_mem_jordanBlocks_eq_one hsplitB, hjbB]
    intro h; have h3 : (3 : ℕ) = 1 := h (2, 3) (by simp); omega
  have hssS : Module.End.IsSemisimple (toLin' S) := by
    rw [Module.End.isSemisimple_iff_forall_mem_jordanBlocks_eq_one hsplitS, hjbS]
    rintro p hp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  exact ⟨hcharA, hcharB, hjbA, hjbB, hne_jb, hnconj, hnorb, hnssA, hnssB, hssS⟩

/-- Concrete `Fin 2` complex witness for `jordanBlocks_toLin'_inv_star_map`: for the invertible
`2 × 2` complex Jordan block `C := jordanFormBlock (1 + Complex.I) 2`,
`Module.End.jordanBlocks (toLin' C) = {(1 + Complex.I, 2)}` and
`Module.End.jordanBlocks (toLin' ((C.map star)⁻¹)) = {((1 + Complex.I) / 2, 2)}`. -/
theorem jordanBlocks_inv_star_fin_two_complex_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ := jordanFormBlock (1 + Complex.I) 2
    IsUnit C.det ∧
      Module.End.jordanBlocks (toLin' C) = {(1 + Complex.I, 2)} ∧
      Module.End.jordanBlocks (toLin' ((C.map star)⁻¹)) = {((1 + Complex.I) / 2, 2)} := by
  intro C
  have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hdet : IsUnit C.det := by rw [det_jordanFormBlock]; exact (pow_ne_zero 2 hne).isUnit
  have hjbC : Module.End.jordanBlocks (toLin' C) = {(1 + Complex.I, 2)} :=
    jordanBlocks_toLin'_jordanFormBlock_of_pos (1 + Complex.I) (by decide)
  have hjb_inv :
      Module.End.jordanBlocks (toLin' ((C.map star)⁻¹)) = {((1 + Complex.I) / 2, 2)} := by
    rw [jordanBlocks_toLin'_inv_star_map hdet, hjbC, Multiset.map_singleton]
    congr 2
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> norm_num
  exact ⟨hdet, hjbC, hjb_inv⟩

end Matrix

end Witnesses
