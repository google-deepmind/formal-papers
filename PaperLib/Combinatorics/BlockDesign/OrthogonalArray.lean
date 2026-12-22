module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange

/-!
# Orthogonal Arrays, Higher-Strength Group Divisible Designs, and Cross-Resolvable Duality

General strength-`s` orthogonal arrays `OA_λ(m, q, s)` (`Matrix.IsOrthogonalArray`), higher-strength
group divisible `t`-designs `t-(m, q, L, λ)` (`BlockDesign.IsTGDD` and `Finset.IsTGDD`), resolvable
and `t`-cross resolvable designs (`BlockDesign.IsResolvableDesign`,
`BlockDesign.IsTCrossResolvable`), and their canonical duality and equivalence.

## Main declarations

- `Matrix.IsOrthogonalArray`, `Matrix.IsOrthogonalArray.reindex`,
  `Matrix.IsOrthogonalArray.card_rows`, `Matrix.IsOrthogonalArray.of_le`,
  `Matrix.IsOrthogonalArray.card_filter_col_eq`: strength-`s` orthogonal arrays and basic API.
- `Matrix.fullCartesianOA`, `Matrix.zeroSumOA`, `Matrix.polyEvalOA`,
  `Matrix.exists_isOrthogonalArray_of_isPrimePow`, `Matrix.oaFourThreeTwo`: constructive orthogonal
  array constructions and concrete `[Nontrivial]` witnesses.
- `BlockDesign.IsTGDD`, `Finset.IsTGDD`, `BlockDesign.card_transverse_subsets`,
  `BlockDesign.IsTGDD.card_filter_subset_mul_choose_eq`, `BlockDesign.IsTGDD.card_blocks_eq`,
  `BlockDesign.IsTGDD.of_le`, `BlockDesign.choose_mul_pow_le_choose_mul`,
  `Finset.isTGDD_one_id_iff`, `BlockDesign.completeTransverseBlocks`: `t`-GDDs and identities.
- `BlockDesign.dualBlocks`, `BlockDesign.IsResolvableDesign`, `BlockDesign.IsTCrossResolvable`,
  `BlockDesign.IsTCrossResolvable.isTGDD_dualBlocks`, `BlockDesign.oaToBlocks`,
  `BlockDesign.blocksToOA`, `BlockDesign.crossResolvableEquivOA`: cross-resolvable duality and
  equivalence with orthogonal arrays.

## References

* Minquan Cheng, Kai Wan, Petros Elia, Giuseppe Caire, *Coded Caching Schemes for Multiaccess
  Topologies via Combinatorial Design*, arXiv:2310.20239 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

section OrthogonalArrayDefs

variable {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]

/-- A matrix `A : Matrix ρ col α` is an *orthogonal array* `OA_lam(m, q, s)` of strength `s`,
index `lam`, `m` columns, and `q` levels (`Matrix.IsOrthogonalArray`) when `Fintype.card col = m`,
`Fintype.card α = q`, `0 < lam`, `2 ≤ q`, `s ≤ m`, and for every `s`-element column subset `S`
every tuple `w : S → α` occurs in exactly `lam` rows of `A(·, S)`. -/
def IsOrthogonalArray (lam m q s : ℕ) (A : Matrix ρ col α) : Prop :=
  Fintype.card col = m ∧ Fintype.card α = q ∧ 0 < lam ∧ 2 ≤ q ∧ s ≤ m ∧
    ∀ S : Finset col, S.card = s → ∀ w : S → α,
      (by classical exact (Finset.univ.filter fun r : ρ ↦ ∀ c : S, A r c.val = w c).card) = lam

/-- Definitional unfolding of `Matrix.IsOrthogonalArray` without `[DecidableEq α]`. -/
lemma isOrthogonalArray_def (lam m q s : ℕ) (A : Matrix ρ col α) :
    A.IsOrthogonalArray lam m q s ↔
      Fintype.card col = m ∧ Fintype.card α = q ∧ 0 < lam ∧ 2 ≤ q ∧ s ≤ m ∧
        ∀ S : Finset col, S.card = s → ∀ w : S → α,
          (by classical exact (Finset.univ.filter fun r : ρ ↦ ∀ c : S, A r c.val = w c).card) =
              lam :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrthogonalArray` using an explicit `[DecidableEq α]`. -/
@[simp, grind =]
lemma isOrthogonalArray_iff [DecidableEq α] {lam m q s : ℕ} {A : Matrix ρ col α} :
    A.IsOrthogonalArray lam m q s ↔
      Fintype.card col = m ∧ Fintype.card α = q ∧ 0 < lam ∧ 2 ≤ q ∧ s ≤ m ∧
        ∀ S : Finset col, S.card = s → ∀ w : S → α,
          (Finset.univ.filter fun r : ρ ↦ ∀ c : S, A r c.val = w c).card = lam := by
  rw [isOrthogonalArray_def]; congr!

section Projections
variable {lam m q s : ℕ} {A : Matrix ρ col α}

/-- The column index type of an `OA_lam(m, q, s)` has cardinality `m`. -/
lemma IsOrthogonalArray.card_cols (hA : A.IsOrthogonalArray lam m q s) :
    Fintype.card col = m := hA.1

/-- The alphabet type of an `OA_lam(m, q, s)` has cardinality `q`. -/
lemma IsOrthogonalArray.card_levels (hA : A.IsOrthogonalArray lam m q s) :
    Fintype.card α = q := hA.2.1

/-- The index `lam` of an orthogonal array is strictly positive. -/
lemma IsOrthogonalArray.pos (hA : A.IsOrthogonalArray lam m q s) : 0 < lam := hA.2.2.1

/-- An orthogonal array has at least two levels (`2 ≤ q`). -/
lemma IsOrthogonalArray.two_le_levels (hA : A.IsOrthogonalArray lam m q s) : 2 ≤ q := hA.2.2.2.1

/-- The number of levels `q` of an orthogonal array is strictly positive. -/
lemma IsOrthogonalArray.pos_levels (hA : A.IsOrthogonalArray lam m q s) : 0 < q :=
  lt_of_lt_of_le (by omega) hA.two_le_levels

/-- The strength `s` of an orthogonal array does not exceed the number of columns `m`. -/
lemma IsOrthogonalArray.le_cols (hA : A.IsOrthogonalArray lam m q s) : s ≤ m := hA.2.2.2.2.1

/-- Every `s`-tuple `w : S → α` on an `s`-column subset `S` appears in `lam` rows. -/
lemma IsOrthogonalArray.card_filter_eq [DecidableEq α] (hA : A.IsOrthogonalArray lam m q s)
    {S : Finset col} (hS : S.card = s) (w : S → α) :
    (Finset.univ.filter fun r : ρ ↦ ∀ c : S, A r c.val = w c).card = lam :=
  (isOrthogonalArray_iff.mp hA).2.2.2.2.2 S hS w

end Projections

end OrthogonalArrayDefs

section OrthogonalArrayProperties

private lemma isOrthogonalArray_reindex_mp {ρ col α ρ' col' α' : Type*}
    [Fintype ρ] [Fintype col] [Fintype α] [Fintype ρ'] [Fintype col'] [Fintype α']
    {lam m q s : ℕ} {A : Matrix ρ col α} (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α')
    (h : (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsOrthogonalArray lam m q s) :
    A.IsOrthogonalArray lam m q s := by
  classical
  rw [isOrthogonalArray_iff] at h ⊢
  rcases h with ⟨hm, hq, hlam, h2, hs, hcount⟩
  refine ⟨by simpa [Fintype.card_congr ecol] using hm, by simpa [Fintype.card_congr eα] using hq,
    hlam, h2, by simpa [Fintype.card_congr ecol] using hs, fun S hS w ↦ ?_⟩
  let S' : Finset col' := S.map ecol.toEmbedding
  let w' : S' → α' := fun c' ↦ eα (w ⟨ecol.symm c'.val, by simpa [S'] using c'.property⟩)
  refine (Finset.card_bij (fun r _ ↦ eρ r) (fun r hr ↦ ?_) (fun _ _ _ _ hrr ↦ eρ.injective hrr)
    (fun r' hr' ↦ ?_)).trans (hcount S' (by simp [S', hS]) w')
  · rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, fun c' ↦ ?_⟩
    simpa [w'] using congrArg eα (hr.2 ⟨ecol.symm c'.val, by simpa [S'] using c'.property⟩)
  · rw [Finset.mem_filter] at hr'
    refine ⟨eρ.symm r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ eα.injective ?_⟩,
      eρ.apply_symm_apply r'⟩
    simpa [w'] using hr'.2 ⟨ecol c.val, Finset.mem_map_of_mem _ c.property⟩

/-- Reindexing rows, columns, and levels along equivalences preserves `Matrix.IsOrthogonalArray`. -/
lemma isOrthogonalArray_reindex_iff {ρ col α ρ' col' α' : Type*}
    [Fintype ρ] [Fintype col] [Fintype α] [Fintype ρ'] [Fintype col'] [Fintype α']
    {lam m q s : ℕ} {A : Matrix ρ col α}
    (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α') :
    (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsOrthogonalArray lam m q s ↔
      A.IsOrthogonalArray lam m q s := by
  refine ⟨isOrthogonalArray_reindex_mp eρ ecol eα, fun hA ↦ ?_⟩
  refine isOrthogonalArray_reindex_mp eρ.symm ecol.symm eα.symm ?_
  convert hA using 2
  ext r c; simp

/-- Reindexing an orthogonal array along equivalences yields an orthogonal array with the same
parameters. -/
lemma IsOrthogonalArray.reindex {ρ col α ρ' col' α' : Type*}
    [Fintype ρ] [Fintype col] [Fintype α] [Fintype ρ'] [Fintype col'] [Fintype α']
    {lam m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam m q s)
    (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α') :
    (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsOrthogonalArray lam m q s :=
  (isOrthogonalArray_reindex_iff eρ ecol eα).mpr hA

/-- Any `OA_lam(m, q, s)` has exactly `lam * q ^ s` rows. -/
theorem IsOrthogonalArray.card_rows {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {lam m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam m q s) :
    Fintype.card ρ = lam * q ^ s := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (by simpa [hA.card_cols] using hA.le_cols :
    s ≤ (Finset.univ : Finset col).card)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset ρ)) (t := (Finset.univ : Finset (S → α)))
    (f := fun r (c : S) ↦ A r c.val) (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ w : S → α,
      ((Finset.univ : Finset ρ).filter fun r ↦ (fun c : S ↦ A r c.val) = w).card = lam := fun w ↦ by
    simpa [funext_iff] using hA.card_filter_eq hS w
  simp_rw [Finset.card_univ, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, hS, hA.card_levels, smul_eq_mul, mul_comm] at hpart
  exact hpart

/-- Strength reduction: any `OA_lam(m, q, s)` is also an `OA_{lam * q ^ (s - s')}(m, q, s')` for
every `s' ≤ s`. -/
theorem IsOrthogonalArray.of_le {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {lam m q s s' : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam m q s) (hs' : s' ≤ s) :
    A.IsOrthogonalArray (lam * q ^ (s - s')) m q s' := by
  classical
  rw [isOrthogonalArray_iff]
  refine ⟨hA.card_cols, hA.card_levels, mul_pos hA.pos (pow_pos hA.pos_levels _),
    hA.two_le_levels, hs'.trans hA.le_cols, fun S' hS' w' ↦ ?_⟩
  have hsub : s - s' ≤ (Finset.univ \ S').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA.card_cols, hS']
    exact Nat.sub_le_sub_right hA.le_cols s'
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsub
  have hdisj : Disjoint S' T :=
    Finset.disjoint_left.mpr fun _ hc hT ↦ (Finset.mem_sdiff.mp (hTsub hT)).2 hc
  let S : Finset col := S' ∪ T
  have hScard : S.card = s := by
    rw [Finset.card_union_of_disjoint hdisj, hS', hTcard, Nat.add_sub_cancel' hs']
  let fib := (Finset.univ : Finset ρ).filter fun r ↦ ∀ c : S', A r c.val = w' c
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := fib) (t := (Finset.univ : Finset (T → α)))
    (f := fun r (t : T) ↦ A r t.val) (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ u : T → α, (fib.filter fun r ↦ (fun t : T ↦ A r t.val) = u).card = lam := by
    intro u
    let w : S → α := fun c ↦
      if hc : c.val ∈ S' then w' ⟨c.val, hc⟩ else u ⟨c.val,
          (Finset.mem_union.mp c.property).resolve_left hc⟩
    rw [← hA.card_filter_eq hScard w]; congr 1; ext r
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    refine ⟨fun ⟨hrS', hrT⟩ ⟨c, hc⟩ ↦ ?_, fun hrS ↦ ⟨fun c ↦ ?_, fun t ↦ ?_⟩⟩
    · by_cases hc' : c ∈ S'
      · simpa [w, hc'] using hrS' ⟨c, hc'⟩
      · simpa [w, hc'] using hrT ⟨c, (Finset.mem_union.mp hc).resolve_left hc'⟩
    · simpa [w, c.property] using hrS ⟨c.val, Finset.mem_union_left _ c.property⟩
    · simpa [w, Finset.disjoint_right.mp hdisj t.property] using hrS ⟨t.val,
        Finset.mem_union_right _ t.property⟩
  rw [hpart]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hTcard,
    hA.card_levels, smul_eq_mul, mul_comm]

/-- In any `OA_lam(m, q, s)` of strength `1 ≤ s`, every level `a : α` appears `lam * q ^ (s - 1)`
times in each column `u : col`. -/
lemma IsOrthogonalArray.card_filter_col_eq {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {lam m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam m q s)
    (hs : 1 ≤ s) (u : col) (a : α) :
    (Finset.univ.filter fun r : ρ ↦ A r u = a).card = lam * q ^ (s - 1) := by
  classical
  rw [← (hA.of_le hs).card_filter_eq (Finset.card_singleton u) (fun _ ↦ a)]
  congr 1; ext r; simp

end OrthogonalArrayProperties

section OrthogonalArrayConstructions

/-- The full Cartesian orthogonal array on `col → α`, listing every `col`-tuple once. -/
def fullCartesianOA (col α : Type*) : Matrix (col → α) col α := Matrix.of fun w c ↦ w c

/-- Definitional unfolding of `Matrix.fullCartesianOA`. -/
lemma fullCartesianOA_def (col α : Type*) :
    fullCartesianOA col α = Matrix.of fun w c ↦ w c := rfl

/-- Entrywise evaluation of `Matrix.fullCartesianOA`. -/
@[simp, grind =]
lemma fullCartesianOA_apply {col α : Type*} (w : col → α) (c : col) :
    fullCartesianOA col α w c = w c := rfl

/-- The full Cartesian array on `col → α` is an `OA_1(|col|, |α|, |col|)` whenever `2 ≤ |α|`. -/
theorem isOrthogonalArray_fullCartesianOA {col α : Type*} [Fintype col] [DecidableEq col]
    [Fintype α] (hq : 2 ≤ Fintype.card α) :
    (fullCartesianOA col α).IsOrthogonalArray 1 (Fintype.card col) (Fintype.card α)
      (Fintype.card col) := by
  classical
  rw [isOrthogonalArray_iff]
  refine ⟨rfl, rfl, Nat.one_pos, hq, le_rfl, fun S hS w ↦ ?_⟩
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
  have hfilt : (Finset.univ.filter fun r : col → α ↦ ∀ c : S, fullCartesianOA col α r c.val = w c) =
      {fun c ↦ w ⟨c, hSu ▸ Finset.mem_univ c⟩} := by
    ext r; rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, funext_iff, fullCartesianOA_apply]
    exact ⟨fun hr c ↦ hr ⟨c, hSu ▸ Finset.mem_univ c⟩, fun hr c ↦ hr c.val⟩
  rw [hfilt, Finset.card_singleton]

/-- For every `m : ℕ` and `2 ≤ q`, there exists an `OA_1(m, q, m)` on
`Fin (q ^ m) × Fin m → Fin q`. -/
theorem exists_isOrthogonalArray_fullCartesian {m q : ℕ} (hq : 2 ≤ q) :
    ∃ A : Matrix (Fin (q ^ m)) (Fin m) (Fin q), A.IsOrthogonalArray 1 m q m := by
  let eρ : (Fin m → Fin q) ≃ Fin (q ^ m) := Fintype.equivFinOfCardEq (by simp)
  have hOA := (isOrthogonalArray_fullCartesianOA (col := Fin m) (α := Fin q)
    (by simpa using hq)).reindex eρ (Equiv.refl _) (Equiv.refl _)
  rw [Fintype.card_fin, Fintype.card_fin] at hOA; exact ⟨_, hOA⟩

/-- The zero-sum modular orthogonal array `OA_1(m, q, m - 1)` of all length-`m` vectors over
`ZMod q` summing to zero. -/
def zeroSumOA (m q : ℕ) : Matrix {v : Fin m → ZMod q // ∑ i, v i = 0} (Fin m) (ZMod q) :=
  Matrix.of fun r c ↦ r.val c

/-- Definitional unfolding of `Matrix.zeroSumOA`. -/
lemma zeroSumOA_def (m q : ℕ) : zeroSumOA m q = Matrix.of fun r c ↦ r.val c := rfl

/-- Entrywise evaluation of `Matrix.zeroSumOA`. -/
@[simp, grind =]
lemma zeroSumOA_apply {m q : ℕ} (r : {v : Fin m → ZMod q // ∑ i, v i = 0}) (c : Fin m) :
    zeroSumOA m q r c = r.val c := rfl

/-- For `1 ≤ m` and `2 ≤ q`, `Matrix.zeroSumOA m q` is an `OA_1(m, q, m - 1)`. -/
theorem isOrthogonalArray_zeroSumOA {m q : ℕ} [NeZero q] (hm : 1 ≤ m) (hq : 2 ≤ q) :
    (zeroSumOA m q).IsOrthogonalArray 1 m q (m - 1) := by
  classical
  rw [isOrthogonalArray_iff]
  refine ⟨Fintype.card_fin m, ZMod.card q, Nat.one_pos, hq, Nat.sub_le m 1, fun S hS w ↦ ?_⟩
  have hdiff : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hdiff
  have hi₀_not : i₀ ∉ S := (Finset.mem_sdiff.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).2
  have h_ins : insert i₀ S = Finset.univ := by
    ext i; simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ S
    · exact Or.inr hi
    · exact Or.inl (by simpa [hi₀] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  let v₀ : Fin m → ZMod q := fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else - ∑ c : S, w c
  have hv₀_sum : ∑ i, v₀ i = 0 := by
    rw [← h_ins, Finset.sum_insert hi₀_not]
    have hsub : ∑ i ∈ S, v₀ i = ∑ c : S, w c := by
      rw [← Finset.sum_attach (s := S) (f := fun i ↦ v₀ i)]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [v₀, c.property]
    rw [hsub]; simp [v₀, hi₀_not]
  have hfilt : (Finset.univ.filter fun r : {v : Fin m → ZMod q // ∑ i, v i = 0} ↦
      ∀ c : S, zeroSumOA m q r c.val = w c) = {⟨v₀, hv₀_sum⟩} := by
    ext ⟨v, hv⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Subtype.mk.injEq, zeroSumOA_apply]
    refine ⟨fun hvc ↦ ?_, fun h c ↦ by subst h; simp [v₀, c.property]⟩
    ext i
    by_cases hi : i ∈ S
    · simpa [v₀, hi] using hvc ⟨i, hi⟩
    · have hieq : i = i₀ := by
        simpa [hi₀] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      subst hieq
      have hvsum := hv
      rw [← h_ins, Finset.sum_insert hi₀_not] at hvsum
      have hSsum : ∑ j ∈ S, v j = ∑ c : S, w c := by
        rw [← Finset.sum_attach (s := S) (f := fun j ↦ v j)]
        exact Finset.sum_congr rfl fun c _ ↦ hvc c
      rw [hSsum] at hvsum
      simpa [v₀, hi₀_not] using eq_neg_of_add_eq_zero_left hvsum
  rw [hfilt, Finset.card_singleton]

/-- For `1 ≤ m` and `2 ≤ q`, there exists an `OA_1(m, q, m - 1)` on
`Fin (q ^ (m - 1)) × Fin m → Fin q`. -/
theorem exists_isOrthogonalArray_zeroSum {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    ∃ A : Matrix (Fin (q ^ (m - 1))) (Fin m) (Fin q), A.IsOrthogonalArray 1 m q (m - 1) := by
  have : NeZero q := ⟨by omega⟩
  have hOA := isOrthogonalArray_zeroSumOA (m := m) (q := q) hm hq
  exact ⟨_, hOA.reindex (Fintype.equivFinOfCardEq (by simpa using hOA.card_rows))
    (Equiv.refl _) (ZMod.finEquiv q).toEquiv.symm⟩

/-- Bush's polynomial-evaluation array over a semiring `F`: rows are coefficient tuples
`a : Fin s → F` (representing polynomials of degree strictly less than `s` via
`(Polynomial.degreeLTEquiv F s).symm a`) and columns are evaluation points `x c : F`. -/
noncomputable def polyEvalOA {col F : Type*} [Semiring F] (x : col → F) (s : ℕ) :
    Matrix (Fin s → F) col F :=
  Matrix.of fun a c ↦ ((Polynomial.degreeLTEquiv F s).symm a).val.eval (x c)

/-- Definitional unfolding of `Matrix.polyEvalOA`. -/
lemma polyEvalOA_def {col F : Type*} [Semiring F] (x : col → F) (s : ℕ) :
    polyEvalOA x s = Matrix.of fun a c ↦ ((Polynomial.degreeLTEquiv F s).symm a).val.eval (x c) :=
  rfl

/-- Entrywise evaluation of `Matrix.polyEvalOA`. -/
@[simp, grind =]
lemma polyEvalOA_apply {col F : Type*} [Semiring F] (x : col → F) (s : ℕ)
    (a : Fin s → F) (c : col) :
    polyEvalOA x s a c = ((Polynomial.degreeLTEquiv F s).symm a).val.eval (x c) := rfl

/-- For any finite field `F`, injective evaluation map `x : col → F`, and `s ≤ |col|`,
`Matrix.polyEvalOA x s` is an `OA_1(|col|, |F|, s)`. -/
theorem isOrthogonalArray_polyEvalOA {col F : Type*} [Fintype col] [Field F] [Fintype F]
    {x : col → F} (hx : Function.Injective x) {s : ℕ} (hs : s ≤ Fintype.card col) :
    (polyEvalOA x s).IsOrthogonalArray 1 (Fintype.card col) (Fintype.card F) s := by
  classical
  rw [isOrthogonalArray_iff]
  refine ⟨rfl, rfl, Nat.one_pos, Fintype.one_lt_card, hs, fun S hS w ↦ ?_⟩
  let g : col → F := fun c ↦ if hc : c ∈ S then w ⟨c, hc⟩ else 0
  let p₀ : Polynomial F := Lagrange.interpolate S x g
  have hp₀_mem : p₀ ∈ Polynomial.degreeLT F s :=
    Polynomial.mem_degreeLT.mpr (hS ▸ Lagrange.degree_interpolate_lt g hx.injOn)
  let a₀ : Fin s → F := Polynomial.degreeLTEquiv F s ⟨p₀, hp₀_mem⟩
  have hfilt : (Finset.univ.filter fun a : Fin s → F ↦
      ∀ c : S, polyEvalOA x s a c.val = w c) = {a₀} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, polyEvalOA_apply]
    refine ⟨fun hpw ↦ ?_, fun h c ↦ ?_⟩
    · set p := (Polynomial.degreeLTEquiv F s).symm a
      have hsub : p.val - p₀ ∈ Polynomial.degreeLT F s := Submodule.sub_mem _ p.property hp₀_mem
      have hdeg : (p.val - p₀).degree < S.card := by
        rw [hS]
        exact Polynomial.mem_degreeLT.mp hsub
      have hp_eq : p = ⟨p₀, hp₀_mem⟩ := Subtype.ext <| sub_eq_zero.mp <|
        Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S hx.injOn hdeg fun c hc ↦ by
          rw [Polynomial.eval_sub, hpw ⟨c, hc⟩, Lagrange.eval_interpolate_at_node g hx.injOn hc]
          simp [g, hc]
      simpa [a₀, p] using congrArg (Polynomial.degreeLTEquiv F s) hp_eq
    · subst h
      rw [LinearEquiv.symm_apply_apply]
      rw [Lagrange.eval_interpolate_at_node g hx.injOn c.property]
      simp [g, c.property]
  rw [hfilt, Finset.card_singleton]

/-- Bush's theorem: for any prime power `q` and integers `s ≤ m ≤ q`, there exists an
`OA_1(m, q, s)` on `Fin (q ^ s) × Fin m → Fin q`. -/
theorem exists_isOrthogonalArray_of_isPrimePow {q m s : ℕ} (hq : IsPrimePow q) (hsm : s ≤ m)
    (hmq : m ≤ q) :
    ∃ A : Matrix (Fin (q ^ s)) (Fin m) (Fin q), A.IsOrthogonalArray 1 m q s := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = p ^ k :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk.ne')
  let eF : F ≃ Fin (p ^ k) := Fintype.equivFinOfCardEq hcardF
  have hOA := isOrthogonalArray_polyEvalOA
    (eF.symm.injective.comp (Fin.castLE_injective hmq)) (by simpa using hsm)
  rw [Fintype.card_fin, hcardF] at hOA
  exact ⟨_, hOA.reindex (Fintype.equivFinOfCardEq (by simpa using hOA.card_rows)) (Equiv.refl _) eF⟩

/-- Explicit `4 × 3` binary orthogonal array `OA_1(3, 2, 2)`. -/
def oaFourThreeTwo : Matrix (Fin 4) (Fin 3) (Fin 2) :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0

/-- Definitional unfolding of `Matrix.oaFourThreeTwo`. -/
lemma oaFourThreeTwo_def :
    oaFourThreeTwo = Matrix.of (fun r c ↦ match r, c with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0) := rfl

/-- Entrywise evaluation of `Matrix.oaFourThreeTwo`. -/
@[simp, grind =]
lemma oaFourThreeTwo_apply (r : Fin 4) (c : Fin 3) :
    oaFourThreeTwo r c = match r, c with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0 := rfl

/-- `Matrix.oaFourThreeTwo` is a concrete `OA_1(3, 2, 2)` orthogonal array. -/
theorem isOrthogonalArray_oaFourThreeTwo : oaFourThreeTwo.IsOrthogonalArray 1 3 2 2 := by
  rw [isOrthogonalArray_iff]; decide

/-- The `4 × 3` all-zero matrix over `Fin 2` is not an `OA_1(3, 2, 2)`. -/
theorem not_isOrthogonalArray_zero_fin_four_three_two :
    ¬ (0 : Matrix (Fin 4) (Fin 3) (Fin 2)).IsOrthogonalArray 1 3 2 2 := by
  rw [isOrthogonalArray_iff]; decide

/-- Non-vacuity witness: there exists a matrix on a `[Nontrivial]` type realizing
`Matrix.IsOrthogonalArray 1 3 2 2`. -/
theorem exists_nontrivial_isOrthogonalArray :
    ∃ (ρ col α : Type) (_ : Fintype ρ) (_ : Fintype col) (_ : Fintype α)
      (_ : Nontrivial ρ) (_ : Nontrivial col) (_ : Nontrivial α)
      (A : Matrix ρ col α), A.IsOrthogonalArray 1 3 2 2 :=
  ⟨Fin 4, Fin 3, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, oaFourThreeTwo, isOrthogonalArray_oaFourThreeTwo⟩

/-- Non-tautology witness: there exists a matrix on a `[Nontrivial]` type failing
`Matrix.IsOrthogonalArray 1 3 2 2`. -/
theorem exists_nontrivial_not_isOrthogonalArray :
    ∃ (ρ col α : Type) (_ : Fintype ρ) (_ : Fintype col) (_ : Fintype α)
      (_ : Nontrivial ρ) (_ : Nontrivial col) (_ : Nontrivial α)
      (A : Matrix ρ col α), ¬ A.IsOrthogonalArray 1 3 2 2 :=
  ⟨Fin 4, Fin 3, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 0, not_isOrthogonalArray_zero_fin_four_three_two⟩

end OrthogonalArrayConstructions

end Matrix

namespace BlockDesign

section TGDDDefs

/-- An indexed family `B : β → Finset X` over a point set `X` partitioned by `g : X → ι` is a
*group divisible `t`-design* `t-(m, q, L, lam)` (`BlockDesign.IsTGDD`) when there are `m` groups
of uniform size `q > 0`, `0 < lam`, `t ≤ L ≤ m`, every block has size `L` and intersects each
group in at most one point (`Set.InjOn g (B j)`), and every transverse `t`-subset is contained
in exactly `lam` blocks. -/
def IsTGDD {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    (t m q L lam : ℕ) (g : X → ι) (B : β → Finset X) : Prop :=
  Fintype.card ι = m ∧
    (∀ i : ι, (by classical exact (Finset.univ.filter fun x : X ↦ g x = i).card) = q) ∧
    0 < q ∧ 0 < lam ∧ t ≤ L ∧ L ≤ m ∧
    (∀ j : β, (B j).card = L ∧ Set.InjOn g (B j)) ∧
    ∀ T : Finset X, T.card = t → Set.InjOn g T →
      (by classical exact (Finset.univ.filter fun j : β ↦ T ⊆ B j).card) = lam

/-- Definitional unfolding of `BlockDesign.IsTGDD`. -/
lemma isTGDD_def {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    (t m q L lam : ℕ) (g : X → ι) (B : β → Finset X) :
    IsTGDD t m q L lam g B ↔
      Fintype.card ι = m ∧
        (∀ i : ι, (by classical exact (Finset.univ.filter fun x : X ↦ g x = i).card) = q) ∧
        0 < q ∧ 0 < lam ∧ t ≤ L ∧ L ≤ m ∧
        (∀ j : β, (B j).card = L ∧ Set.InjOn g (B j)) ∧
        ∀ T : Finset X, T.card = t → Set.InjOn g T →
          (by classical exact (Finset.univ.filter fun j : β ↦ T ⊆ B j).card) = lam :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsTGDD` with explicit decidable equality instances. -/
@[simp, grind =]
lemma isTGDD_iff {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    [DecidableEq X] [DecidableEq ι] {t m q L lam : ℕ} {g : X → ι} {B : β → Finset X} :
    IsTGDD t m q L lam g B ↔
      Fintype.card ι = m ∧
        (∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = q) ∧
        0 < q ∧ 0 < lam ∧ t ≤ L ∧ L ≤ m ∧
        (∀ j : β, (B j).card = L ∧ Set.InjOn g (B j)) ∧
        ∀ T : Finset X, T.card = t → Set.InjOn g T →
          (Finset.univ.filter fun j : β ↦ T ⊆ B j).card = lam := by
  rw [isTGDD_def]; congr!

section Projections
variable {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
  {t m q L lam : ℕ} {g : X → ι} {B : β → Finset X}

/-- The group index type of a `t-(m, q, L, lam)` GDD has cardinality `m`. -/
lemma IsTGDD.card_groups (h : IsTGDD t m q L lam g B) : Fintype.card ι = m := h.1

/-- Every group fiber `g⁻¹(i)` of a `t-(m, q, L, lam)` GDD has cardinality `q`. -/
lemma IsTGDD.card_fiber [DecidableEq ι] (h : IsTGDD t m q L lam g B) (i : ι) :
    (Finset.univ.filter fun x : X ↦ g x = i).card = q := by
  classical rw [isTGDD_def] at h; convert h.2.1 i

/-- The uniform group size `q` of a `t`-GDD is strictly positive. -/
lemma IsTGDD.pos_groupSize (h : IsTGDD t m q L lam g B) : 0 < q := h.2.2.1

/-- The index `lam` of a `t`-GDD is strictly positive. -/
lemma IsTGDD.pos (h : IsTGDD t m q L lam g B) : 0 < lam := h.2.2.2.1

/-- The strength `t` of a `t`-GDD does not exceed the block size `L`. -/
lemma IsTGDD.t_le_L (h : IsTGDD t m q L lam g B) : t ≤ L := h.2.2.2.2.1

/-- The block size `L` of a `t`-GDD does not exceed the number of groups `m`. -/
lemma IsTGDD.L_le_m (h : IsTGDD t m q L lam g B) : L ≤ m := h.2.2.2.2.2.1

/-- Every block of a `t-(m, q, L, lam)` GDD has cardinality `L`. -/
lemma IsTGDD.card_block (h : IsTGDD t m q L lam g B) (j : β) : (B j).card = L :=
  (h.2.2.2.2.2.2.1 j).1

/-- Every block of a `t-(m, q, L, lam)` GDD intersects each group in at most one point. -/
lemma IsTGDD.injOn_block (h : IsTGDD t m q L lam g B) (j : β) : Set.InjOn g (B j) :=
  (h.2.2.2.2.2.2.1 j).2

/-- Every transverse `t`-subset is contained in `lam` blocks of a `t-(m, q, L, lam)` GDD. -/
lemma IsTGDD.card_filter_subset_eq [DecidableEq X] (h : IsTGDD t m q L lam g B) {T : Finset X}
    (hT : T.card = t) (hT_inj : Set.InjOn g T) :
    (Finset.univ.filter fun j : β ↦ T ⊆ B j).card = lam := by
  classical exact (isTGDD_iff.mp h).2.2.2.2.2.2.2 T hT hT_inj

end Projections

end TGDDDefs

end BlockDesign

namespace Finset

private lemma card_filter_subtype_subset {X : Type*} [DecidableEq X]
    (B : Finset (Finset X)) (T : Finset X) :
    (Finset.univ.filter fun j : B ↦ T ⊆ j.val).card = (B.filter (T ⊆ ·)).card := by
  refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
    (fun _ _ _ _ hjj ↦ Subtype.ext hjj) (fun β hβ ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢; exact ⟨j.property, hj.2⟩
  · rw [Finset.mem_filter] at hβ
    exact ⟨⟨β, hβ.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.2⟩, rfl⟩

/-- A simple family `B : Finset (Finset X)` is a *group divisible `t`-design* `t-(m, q, L, lam)`
relative to `g : X → ι` (`Finset.IsTGDD`) when its indexed tautological family `Subtype.val`
satisfies `BlockDesign.IsTGDD`. -/
def IsTGDD {X ι : Type*} [Fintype X] [Fintype ι] (t m q L lam : ℕ) (g : X → ι)
    (B : Finset (Finset X)) : Prop :=
  BlockDesign.IsTGDD t m q L lam g (fun β : B ↦ β.val)

/-- Definitional unfolding of `Finset.IsTGDD`. -/
lemma isTGDD_def {X ι : Type*} [Fintype X] [Fintype ι] {t m q L lam : ℕ} {g : X → ι}
    {B : Finset (Finset X)} :
    B.IsTGDD t m q L lam g ↔ BlockDesign.IsTGDD t m q L lam g (fun β : B ↦ β.val) := Iff.rfl

/-- Characterization of `Finset.IsTGDD` using `B.filter`. -/
@[simp, grind =]
lemma isTGDD_iff {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    {t m q L lam : ℕ} {g : X → ι} {B : Finset (Finset X)} :
    B.IsTGDD t m q L lam g ↔
      Fintype.card ι = m ∧ (∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = q) ∧
        0 < q ∧ 0 < lam ∧ t ≤ L ∧ L ≤ m ∧ (∀ β ∈ B, β.card = L ∧ Set.InjOn g β) ∧
        ∀ T : Finset X, T.card = t → Set.InjOn g T → (B.filter (T ⊆ ·)).card = lam := by
  rw [isTGDD_def, BlockDesign.isTGDD_iff]
  simp only [Subtype.forall]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₃_congr fun T _ _ ↦ ?_
  rw [card_filter_subtype_subset]

/-- The point set of a `t-(m, q, L, lam)` GDD has cardinality `m * q`. -/
lemma IsTGDD.card_points {X ι : Type*} [Fintype X] [Fintype ι] {t m q L lam : ℕ} {g : X → ι}
    {B : Finset (Finset X)} (hB : B.IsTGDD t m q L lam g) : Fintype.card X = m * q := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset ι)) (f := g)
    (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [Finset.card_univ, (BlockDesign.isTGDD_iff.mp hB).2.1, Finset.sum_const,
    Finset.card_univ, (BlockDesign.isTGDD_iff.mp hB).1, smul_eq_mul] at hpart
  exact hpart

/-- `Finset.IsTGDD` with group size `1` and `g = id` agrees with `Finset.IsTDesign` whenever
`t ≤ m`. -/
theorem isTGDD_one_id_iff {X : Type*} [Fintype X] {t m L lam : ℕ}
    (htm : t ≤ m) {B : Finset (Finset X)} :
    B.IsTGDD t m 1 L lam (id : X → X) ↔ B.IsTDesign t m L lam := by
  classical
  rw [Finset.isTGDD_iff]
  have hfib : ∀ i : X, (Finset.univ.filter fun x : X ↦ x = i).card = 1 := fun i ↦
    Finset.card_eq_one.mpr ⟨i, by ext x; simp⟩
  constructor
  · rintro ⟨hm, -, -, hlam, -, -, hB, hT⟩
    rw [Finset.isTDesign_iff]
    exact ⟨hm, hlam, fun β hβ ↦ (hB β hβ).1, fun T hTcard ↦ hT T hTcard (Set.injOn_id _)⟩
  · intro h
    obtain ⟨htL, hLm⟩ := h.le_of_isTDesign htm
    rw [Finset.isTDesign_iff] at h
    rcases h with ⟨hm, hlam, hB, hT⟩
    exact ⟨hm, hfib, Nat.one_pos, hlam, htL, hLm, fun β hβ ↦ ⟨hB β hβ, Set.injOn_id _⟩,
      fun T hTcard _ ↦ hT T hTcard⟩

end Finset

namespace BlockDesign

section TGDDIdentities

/-- The total number of points in any `t-(m, q, L, lam)` GDD is `m * q`. -/
theorem IsTGDD.card_points {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    {t m q L lam : ℕ} {g : X → ι} {B : β → Finset X} (hB : IsTGDD t m q L lam g B) :
    Fintype.card X = m * q := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset ι)) (f := g)
    (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [Finset.card_univ, hB.card_fiber, Finset.sum_const, Finset.card_univ, hB.card_groups,
    smul_eq_mul] at hpart
  exact hpart

/-- Counting transverse `t`-subsets containing a given transverse `i`-subset `S` (`i ≤ t`):
there are `(m - i).choose (t - i) * q ^ (t - i)` such subsets. -/
theorem card_transverse_subsets {X ι : Type*} [Fintype X] [Fintype ι]
    [DecidableEq X] [DecidableEq ι] {g : X → ι} {m q t i : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ k : ι, (Finset.univ.filter fun x : X ↦ g x = k).card = q)
    {S : Finset X} (hS_inj : Set.InjOn g S) (hScard : S.card = i) (hit : i ≤ t) :
    ((Finset.univ.powersetCard t).filter fun T : Finset X ↦ S ⊆ T ∧ Set.InjOn g T).card =
      (m - i).choose (t - i) * q ^ (t - i) := by
  let U := (Finset.univ.powersetCard t).filter fun T : Finset X ↦ S ⊆ T ∧ Set.InjOn g T
  let J₀ : Finset ι := S.image g
  have hJ₀_card : J₀.card = i := (Finset.card_image_of_injOn hS_inj).trans hScard
  let G := (Finset.univ.powersetCard t).filter (J₀ ⊆ ·)
  have hG_card : G.card = (m - i).choose (t - i) := by
    simpa [G, Finset.card_univ, hm, hJ₀_card] using Finset.card_filter_powersetCard_subset
      J₀ (Finset.univ : Finset ι) t (Finset.subset_univ _) (by rw [hJ₀_card]; exact hit)
  have hmap : ∀ T ∈ U, T.image g ∈ G := fun T hT ↦ by
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    exact ⟨⟨Finset.subset_univ _, (Finset.card_image_of_injOn hT.2.2).trans hT.1.2⟩,
      Finset.image_subset_image hT.2.1⟩
  have hpart := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber : ∀ I ∈ G, (U.filter fun T ↦ T.image g = I).card = q ^ (t - i) := by
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    rcases hI with ⟨⟨_, hIcard⟩, hJ₀I⟩
    let Φ : ((k : ↥(I \ J₀)) → {x : X // g x = k.val}) → Finset X :=
      fun f ↦ S ∪ (Finset.univ : Finset ↥(I \ J₀)).image fun k ↦ (f k).val
    have hΦ_img : ∀ f, (Φ f).image g = I := fun f ↦ by
      have himg : ((Finset.univ : Finset ↥(I \ J₀)).image fun k ↦ (f k).val).image g = I \ J₀ := by
        ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨x, ⟨k', hk', hx⟩, hgx⟩ ↦ by rw [← hgx, ← hx, (f ⟨k', hk'⟩).property]; exact hk',
          fun hk ↦ ⟨(f ⟨k, hk⟩).val, ⟨k, hk, rfl⟩, (f ⟨k, hk⟩).property⟩⟩
      simp only [Φ]
      rw [Finset.image_union, himg, Finset.union_sdiff_of_subset hJ₀I]
    have hΦ_injOn : ∀ f, Set.InjOn g (Φ f) := fun f x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx hy
      rcases hx with hxS | ⟨k₁, _, rfl⟩ <;> rcases hy with hyS | ⟨k₂, _, rfl⟩
      · exact hS_inj hxS hyS hxy
      · exact absurd (by rw [← (f k₂).property, ← hxy]; exact Finset.mem_image_of_mem _ hxS)
          (Finset.mem_sdiff.mp k₂.property).2
      · exact absurd (by rw [← (f k₁).property, hxy]; exact Finset.mem_image_of_mem _ hyS)
          (Finset.mem_sdiff.mp k₁.property).2
      · have hk : k₁ = k₂ := Subtype.ext (by rw [← (f k₁).property, ← (f k₂).property, hxy])
        subst hk; rfl
    have hbij : (Finset.univ : Finset ((k : ↥(I \ J₀)) → {x : X // g x = k.val})).card =
        (U.filter fun T ↦ T.image g = I).card := by
      refine Finset.card_bij (fun f _ ↦ Φ f) (fun f _ ↦ ?_) (fun f₁ _ f₂ _ hf ↦ ?_)
        (fun T hT ↦ ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_left, hΦ_injOn f⟩, hΦ_img f⟩
        rw [← Finset.card_image_of_injOn (hΦ_injOn f), hΦ_img f, hIcard]
      · ext k
        have hmem : (f₁ k).val ∈ Φ f₂ :=
          hf ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        rw [Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with hS | ⟨k', _, hk'⟩
        · exact absurd (by rw [← (f₁ k).property]; exact Finset.mem_image_of_mem _ hS)
            (Finset.mem_sdiff.mp k.property).2
        · have hk : k' = k := Subtype.ext (by rw [← (f₂ k').property, ← (f₁ k).property, hk'])
          subst hk; exact hk'.symm
      · rw [Finset.mem_filter] at hT; rcases hT with ⟨hTU, hTimg⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hTU
        rcases hTU with ⟨⟨_, _⟩, hST, hTinj⟩
        have hex : ∀ k : ↥(I \ J₀), ∃ x : X, x ∈ T ∧ g x = k.val := fun k ↦
          Finset.mem_image.mp (hTimg.symm ▸ (Finset.mem_sdiff.mp k.property).1)
        let f : (k : ↥(I \ J₀)) → {x : X // g x = k.val} :=
          fun k ↦ ⟨Classical.choose (hex k), (Classical.choose_spec (hex k)).2⟩
        refine ⟨f, Finset.mem_univ f, ?_⟩
        ext x; rw [Finset.mem_union, Finset.mem_image]
        refine ⟨by rintro (hxS | ⟨k, _, rfl⟩); exacts [hST hxS, (Classical.choose_spec (hex k)).1],
          fun hxT ↦ ?_⟩
        have hgx : g x ∈ I := hTimg ▸ Finset.mem_image_of_mem _ hxT
        by_cases hJ : g x ∈ J₀
        · left; rcases Finset.mem_image.mp hJ with ⟨s, hsS, hgs⟩
          rwa [hTinj (hST hsS) hxT hgs] at hsS
        · right
          let k : ↥(I \ J₀) := ⟨g x, Finset.mem_sdiff.mpr ⟨hgx, hJ⟩⟩
          exact ⟨k, Finset.mem_univ k,
            (hTinj hxT (Classical.choose_spec (hex k)).1 (f k).property.symm).symm⟩
    rw [← hbij, Finset.card_univ, Fintype.card_pi]
    have hcard_fib : ∀ k : ↥(I \ J₀), Fintype.card {x : X // g x = k.val} = q := fun k ↦ by
      rw [Fintype.card_subtype]; exact hfib k.val
    simp_rw [hcard_fib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset hJ₀I, hIcard, hJ₀_card]
  rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hG_card]

/-- Specialization of `BlockDesign.card_transverse_subsets` to `S = ∅`: there are
`m.choose t * q ^ t` transverse `t`-subsets of `X`. -/
theorem card_transverse_subsets_empty {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    {g : X → ι} {m q t : ℕ} (hm : Fintype.card ι = m)
    (hfib : ∀ k : ι, (Finset.univ.filter fun x : X ↦ g x = k).card = q) :
    ((Finset.univ.powersetCard t).filter fun T : Finset X ↦ Set.InjOn g T).card =
      m.choose t * q ^ t := by
  classical
  simpa using card_transverse_subsets hm hfib (S := ∅) (by simp) rfl (Nat.zero_le t)

section TGDDVar
variable {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β] {t m q L lam : ℕ}
  {g : X → ι} {B : β → Finset X}

/-- Double-counting identity on a `t-(m, q, L, lam)` GDD: the number of blocks containing a
transverse `i`-subset `S` (`i ≤ t`) satisfies
`count(S) * (L - i).choose (t - i) = lam * q ^ (t - i) * (m - i).choose (t - i)`. -/
theorem IsTGDD.card_filter_subset_mul_choose_eq [DecidableEq X] (hB : IsTGDD t m q L lam g B)
    {S : Finset X} (hS_inj : Set.InjOn g S) {i : ℕ} (hScard : S.card = i) (hit : i ≤ t) :
    (Finset.univ.filter fun j : β ↦ S ⊆ B j).card * (L - i).choose (t - i) =
      lam * q ^ (t - i) * (m - i).choose (t - i) := by
  classical
  let U := (Finset.univ.powersetCard t).filter fun T : Finset X ↦ S ⊆ T ∧ Set.InjOn g T
  have hUcard : U.card = (m - i).choose (t - i) * q ^ (t - i) :=
    card_transverse_subsets hB.card_groups hB.card_fiber hS_inj hScard hit
  have hLHS : ∑ j : β, (U.filter fun T ↦ T ⊆ B j).card =
      (Finset.univ.filter fun j : β ↦ S ⊆ B j).card * (L - i).choose (t - i) := by
    have hj_term : ∀ j : β, (U.filter fun T ↦ T ⊆ B j).card =
        if S ⊆ B j then (L - i).choose (t - i) else 0 := by
      intro j
      by_cases hj : S ⊆ B j
      · have hfilt : U.filter (· ⊆ B j) = ((B j).powersetCard t).filter (S ⊆ ·) := by
          ext T
          simp only [U, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          exact ⟨fun ⟨⟨hT, hST, _⟩, hTB⟩ ↦ ⟨⟨hTB, hT⟩, hST⟩,
            fun ⟨⟨hTB, hT⟩, hST⟩ ↦ ⟨⟨hT, hST, (hB.injOn_block j).mono hTB⟩, hTB⟩⟩
        rw [hfilt]; simp only [hj, ↓reduceIte]
        simpa [hB.card_block j, hScard] using
          Finset.card_filter_powersetCard_subset S (B j) t hj (hScard ▸ hit)
      · simp only [hj, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hTU hTB; rw [Finset.mem_filter] at hTU; exact hj (hTU.2.1.trans hTB)
    simp_rw [hj_term, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ j : β, (U.filter fun T ↦ T ⊆ B j).card =
      lam * q ^ (t - i) * (m - i).choose (t - i) := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hT_term : ∀ T ∈ U, (∑ j : β, if T ⊆ B j then 1 else 0) = lam := fun T hTU ↦ by
      rw [← Finset.card_filter]; rw [Finset.mem_filter, Finset.mem_powersetCard] at hTU
      exact hB.card_filter_subset_eq hTU.1.2 hTU.2.2
    rw [Finset.sum_congr rfl hT_term, Finset.sum_const, smul_eq_mul, hUcard]; ring
  exact hLHS.symm.trans hRHS

/-- Block count identity for `BlockDesign.IsTGDD`: `|β| * choose L t = lam * choose m t * q ^ t`. -/
theorem IsTGDD.card_blocks_mul_choose_eq (hB : IsTGDD t m q L lam g B) :
    Fintype.card β * L.choose t = lam * m.choose t * q ^ t := by
  classical
  simpa [Finset.empty_subset, mul_right_comm] using
    hB.card_filter_subset_mul_choose_eq (S := ∅) (by simp) rfl (Nat.zero_le t)

/-- Exact block count for `BlockDesign.IsTGDD`: `|β| = lam * choose m t * q ^ t / choose L t`. -/
theorem IsTGDD.card_blocks_eq (hB : IsTGDD t m q L lam g B) :
    Fintype.card β = lam * m.choose t * q ^ t / L.choose t :=
  Nat.eq_div_of_mul_eq_left (Nat.choose_pos hB.t_le_L).ne' hB.card_blocks_mul_choose_eq

/-- Divisibility condition for `t-(m, q, L, lam)` GDDs: for every `i ≤ t`,
`(L - i).choose (t - i) ∣ lam * q ^ (t - i) * (m - i).choose (t - i)`. -/
theorem IsTGDD.choose_dvd_pow_mul_choose (hB : IsTGDD t m q L lam g B) {i : ℕ} (hi : i ≤ t) :
    (L - i).choose (t - i) ∣ lam * q ^ (t - i) * (m - i).choose (t - i) := by
  classical
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (by
    rw [Finset.card_univ, hB.card_groups]; exact hi.trans (hB.t_le_L.trans hB.L_le_m) :
    i ≤ (Finset.univ : Finset ι).card)
  have hex : ∀ k : ι, ∃ x : X, g x = k := fun k ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hB.card_fiber k]; exact hB.pos_groupSize)
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  let f : ι → X := fun k ↦ Classical.choose (hex k)
  have hf_spec : ∀ k : ι, g (f k) = k := fun k ↦ Classical.choose_spec (hex k)
  let S : Finset X := I.image f
  have hS_card : S.card = i := (Finset.card_image_of_injOn fun k₁ _ k₂ _ hk ↦ by
    rw [← hf_spec k₁, ← hf_spec k₂, hk]).trans hI
  have hS_inj : Set.InjOn g S := fun x₁ hx₁ x₂ hx₂ hg ↦ by
    rcases Finset.mem_image.mp hx₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨k₂, _, rfl⟩
    rw [hf_spec k₁, hf_spec k₂] at hg; subst hg; rfl
  exact ⟨(Finset.univ.filter fun j : β ↦ S ⊆ B j).card,
    by linarith [hB.card_filter_subset_mul_choose_eq hS_inj hS_card hi]⟩

/-- Strength reduction for `BlockDesign.IsTGDD`: any `t-(m, q, L, lam)` GDD is also a
`t'-(m, q, L, lam')` GDD for `t' ≤ t` with
`lam' = lam * q ^ (t - t') * (m - t').choose (t - t') / (L - t').choose (t - t')`. -/
theorem IsTGDD.of_le (hB : IsTGDD t m q L lam g B) {t' : ℕ} (ht' : t' ≤ t) :
    IsTGDD t' m q L (lam * q ^ (t - t') * (m - t').choose (t - t') / (L - t').choose (t - t'))
      g B := by
  classical
  have hpos_ch : 0 < (L - t').choose (t - t') := Nat.choose_pos (Nat.sub_le_sub_right hB.t_le_L t')
  have hpos_lam' : 0 < lam * q ^ (t - t') * (m - t').choose (t - t') / (L - t').choose (t - t') :=
    Nat.div_pos (le_trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right hB.L_le_m t'))
      (Nat.le_mul_of_pos_left _ (mul_pos hB.pos (pow_pos hB.pos_groupSize _)))) hpos_ch
  rw [isTGDD_iff]
  refine ⟨hB.card_groups, hB.card_fiber, hB.pos_groupSize, hpos_lam', ht'.trans hB.t_le_L,
    hB.L_le_m, fun j ↦ ⟨hB.card_block j, hB.injOn_block j⟩, fun S hS hS_inj ↦ ?_⟩
  exact Nat.eq_div_of_mul_eq_left hpos_ch.ne' (hB.card_filter_subset_mul_choose_eq hS_inj hS ht')

end TGDDVar

private lemma card_fiber_prod_fst {m q : ℕ} (i : Fin m) :
    (Finset.univ.filter fun x : Fin m × Fin q ↦ x.1 = i).card = q := by
  have hbij : (Finset.univ.filter fun x : Fin m × Fin q ↦ x.1 = i).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij (fun x _ ↦ x.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ hx ↦ ?_) (fun b _ ↦ ⟨(i, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        rfl⟩, rfl⟩)
    rw [Finset.mem_filter] at hx₁ hx₂; exact Prod.ext (hx₁.2.trans hx₂.2.symm) hx
  simpa using hbij

/-- Transverse `t`-subsets are at most all `t`-subsets: `m.choose t * q ^ t ≤ (m * q).choose t`. -/
theorem choose_mul_pow_le_choose_mul (m q t : ℕ) : m.choose t * q ^ t ≤ (m * q).choose t := by
  by_cases hq : 0 < q
  · have hcard := card_transverse_subsets_empty (X := Fin m × Fin q) (ι := Fin m)
      (g := Prod.fst) (m := m) (q := q) (t := t) (Fintype.card_fin m) card_fiber_prod_fst
    have hsub := Finset.card_le_card (Finset.filter_subset
      (fun T : Finset (Fin m × Fin q) ↦ Set.InjOn Prod.fst (T : Set (Fin m × Fin q)))
      (Finset.univ.powersetCard t))
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hsub
    exact hsub
  · have hq0 : q = 0 := by omega
    subst hq0
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · simp [Nat.zero_pow (Nat.pos_of_ne_zero ht0)]

/-- In a `t-(m, q, L, 1)` GDD (`lam = 1`), the block map `B : β → Finset X` is injective. -/
theorem IsTGDD.injective_of_lam_eq_one {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    {t m q L : ℕ} {g : X → ι} {B : β → Finset X} (hB : IsTGDD t m q L 1 g B) :
    Function.Injective B := by
  classical
  intro j₁ j₂ hj
  obtain ⟨T, hTB₁, hTcard⟩ := Finset.exists_subset_card_eq (by
    rw [hB.card_block j₁]; exact hB.t_le_L : t ≤ (B j₁).card)
  have hcard1 := hB.card_filter_subset_eq hTcard ((hB.injOn_block j₁).mono hTB₁)
  exact Finset.card_le_one.mp hcard1.le j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTB₁⟩) j₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hTB₁⟩)

/-- For a `t-(m, q, L, 1)` GDD `B : β → Finset X`, the block image `Finset.univ.image B` is a
simple `Finset.IsTGDD t m q L 1 g`. -/
theorem IsTGDD.isTGDD_image_of_lam_eq_one {X ι β : Type*} [Fintype X] [Fintype ι] [Fintype β]
    [DecidableEq X] {t m q L : ℕ} {g : X → ι} {B : β → Finset X} (hB : IsTGDD t m q L 1 g B) :
    (Finset.univ.image B).IsTGDD t m q L 1 g := by
  classical
  have hinj := hB.injective_of_lam_eq_one
  rw [Finset.isTGDD_iff]
  refine ⟨hB.card_groups, hB.card_fiber, hB.pos_groupSize, Nat.one_pos, hB.t_le_L, hB.L_le_m,
    fun β' hβ' ↦ ?_, fun T hT hT_inj ↦ ?_⟩
  · rcases Finset.mem_image.mp hβ' with ⟨j, _, rfl⟩; exact ⟨hB.card_block j, hB.injOn_block j⟩
  · rw [← hB.card_filter_subset_eq hT hT_inj]
    refine Finset.card_bij (fun β' _ ↦ Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp
      ‹_›).1)) (fun β' hβ' ↦ ?_) (fun β₁ hβ₁ β₂ hβ₂ heq ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_filter] at hβ' ⊢
      have hspec := Classical.choose_spec (Finset.mem_image.mp hβ'.1)
      exact ⟨Finset.mem_univ _, by rw [hspec.2]; exact hβ'.2⟩
    · rw [Finset.mem_filter] at hβ₁ hβ₂
      rw [← (Classical.choose_spec (Finset.mem_image.mp hβ₁.1)).2,
        ← (Classical.choose_spec (Finset.mem_image.mp hβ₂.1)).2, heq]
    · rw [Finset.mem_filter] at hj
      refine ⟨B j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hj.2⟩,
        hinj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem B (Finset.mem_univ j)))).2⟩

/-- The complete transverse `t`-block family on `Fin m × Fin q`, consisting of all `t`-subsets
meeting each group `{i} × Fin q` in at most one point. -/
def completeTransverseBlocks (m q t : ℕ) : Finset (Finset (Fin m × Fin q)) :=
  (Finset.univ.powersetCard t).filter fun B ↦ Set.InjOn Prod.fst (B : Set (Fin m × Fin q))

/-- Membership characterization for `BlockDesign.completeTransverseBlocks`. -/
@[simp, grind =]
lemma mem_completeTransverseBlocks_iff {m q t : ℕ} {B : Finset (Fin m × Fin q)} :
    B ∈ completeTransverseBlocks m q t ↔
      B.card = t ∧ Set.InjOn Prod.fst (B : Set (Fin m × Fin q)) := by
  classical simp [completeTransverseBlocks]

/-- For `0 < q` and `t ≤ m`, `BlockDesign.completeTransverseBlocks m q t` is a
`t-(m, q, t, 1)` GDD on `Fin m × Fin q`. -/
theorem isTGDD_completeTransverseBlocks {m q t : ℕ} (hq : 0 < q) (htm : t ≤ m) :
    (completeTransverseBlocks m q t).IsTGDD t m q t 1 Prod.fst := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [Finset.isTGDD_iff]
  refine ⟨Fintype.card_fin m, card_fiber_prod_fst, hq, Nat.one_pos, le_rfl, htm,
    fun β hβ ↦ mem_completeTransverseBlocks_iff.mp hβ, fun T hT hT_inj ↦ ?_⟩
  have hfilt : (completeTransverseBlocks m q t).filter (T ⊆ ·) = {T} := by
    ext B; rw [Finset.mem_filter, Finset.mem_singleton, mem_completeTransverseBlocks_iff]
    exact ⟨fun ⟨⟨hBcard, _⟩, hTB⟩ ↦ (Finset.eq_of_subset_of_card_le hTB (by rw [hBcard, hT])).symm,
      by rintro rfl; exact ⟨⟨hT, hT_inj⟩, Finset.Subset.rfl⟩⟩
  rw [hfilt, Finset.card_singleton]

end TGDDIdentities

end BlockDesign

namespace Finset

section TGDDIdentities
variable {X ι : Type*} [Fintype X] [Fintype ι] {t m q L lam : ℕ} {g : X → ι}
  {B : Finset (Finset X)}

/-- Double-counting identity for simple `Finset.IsTGDD` designs. -/
theorem IsTGDD.card_filter_subset_mul_choose_eq [DecidableEq X] (hB : B.IsTGDD t m q L lam g)
    {S : Finset X} (hS_inj : Set.InjOn g S) {i : ℕ} (hScard : S.card = i) (hit : i ≤ t) :
    (B.filter (S ⊆ ·)).card * (L - i).choose (t - i) =
      lam * q ^ (t - i) * (m - i).choose (t - i) := by
  classical
  have h := BlockDesign.IsTGDD.card_filter_subset_mul_choose_eq hB hS_inj hScard hit
  rwa [card_filter_subtype_subset] at h

/-- Block count identity for simple `Finset.IsTGDD` designs:
`B.card * L.choose t = lam * m.choose t * q ^ t`. -/
theorem IsTGDD.card_mul_choose_eq (hB : B.IsTGDD t m q L lam g) :
    B.card * L.choose t = lam * m.choose t * q ^ t := by
  simpa [Fintype.card_coe] using BlockDesign.IsTGDD.card_blocks_mul_choose_eq hB

/-- Exact block count for simple `Finset.IsTGDD` designs:
`B.card = lam * m.choose t * q ^ t / L.choose t`. -/
theorem IsTGDD.card_blocks_eq (hB : B.IsTGDD t m q L lam g) :
    B.card = lam * m.choose t * q ^ t / L.choose t := by
  simpa [Fintype.card_coe] using BlockDesign.IsTGDD.card_blocks_eq hB

/-- Divisibility condition for simple `Finset.IsTGDD` designs. -/
theorem IsTGDD.choose_dvd_pow_mul_choose (hB : B.IsTGDD t m q L lam g) {i : ℕ} (hi : i ≤ t) :
    (L - i).choose (t - i) ∣ lam * q ^ (t - i) * (m - i).choose (t - i) :=
  BlockDesign.IsTGDD.choose_dvd_pow_mul_choose hB hi

/-- Strength reduction for simple `Finset.IsTGDD` designs. -/
theorem IsTGDD.of_le (hB : B.IsTGDD t m q L lam g) {t' : ℕ} (ht' : t' ≤ t) :
    B.IsTGDD t' m q L (lam * q ^ (t - t') * (m - t').choose (t - t') / (L - t').choose (t - t'))
      g :=
  BlockDesign.IsTGDD.of_le hB ht'

end TGDDIdentities

end Finset

namespace BlockDesign

section CrossResolvableDuality

/-- The dual block family `dualBlocks A : V → Finset γ` associated to `A : γ → Finset V`, mapping
each point `x : V` to the finset of block indices `b : γ` containing `x`. -/
noncomputable def dualBlocks {γ V : Type*} [Fintype γ] (A : γ → Finset V) (x : V) : Finset γ :=
  by classical exact Finset.univ.filter fun b : γ ↦ x ∈ A b

/-- Definitional unfolding of `BlockDesign.dualBlocks`. -/
lemma dualBlocks_def {γ V : Type*} [Fintype γ] (A : γ → Finset V) (x : V) :
    dualBlocks A x = (by classical exact Finset.univ.filter fun b : γ ↦ x ∈ A b) := rfl

/-- Membership characterization for `BlockDesign.dualBlocks`. -/
@[simp, grind =]
lemma mem_dualBlocks_iff {γ V : Type*} [Fintype γ] {A : γ → Finset V} {x : V} {b : γ} :
    b ∈ dualBlocks A x ↔ x ∈ A b := by
  classical simp [dualBlocks]

/-- Involution law: taking the dual block family twice recovers `A`. -/
@[simp, grind =]
lemma dualBlocks_dualBlocks {γ V : Type*} [Fintype γ] [Fintype V] (A : γ → Finset V) :
    dualBlocks (dualBlocks A) = A := by
  ext b x; simp

/-- A block family `A : γ → Finset V` with parallel-class projection `p : γ → ι` is a
*resolvable design* with parameters `(v, k, Γ, m)` (`BlockDesign.IsResolvableDesign`) when
`|V| = v`, `|γ| = Γ`, `|ι| = m`, `0 < v`, `0 < k`, `0 < m`, every block has cardinality `k`, and
every parallel class `p⁻¹(u)` partitions `V`. -/
def IsResolvableDesign {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    (v k Γ m : ℕ) (p : γ → ι) (A : γ → Finset V) : Prop :=
  Fintype.card V = v ∧ Fintype.card γ = Γ ∧ Fintype.card ι = m ∧
    0 < v ∧ 0 < k ∧ 0 < m ∧ (∀ b : γ, (A b).card = k) ∧
    (∀ u : ι, ∀ x : V, ∃ b : γ, p b = u ∧ x ∈ A b) ∧
    ∀ b₁ b₂ : γ, b₁ ≠ b₂ → p b₁ = p b₂ → Disjoint (A b₁) (A b₂)

/-- Definitional unfolding of `BlockDesign.IsResolvableDesign`. -/
lemma isResolvableDesign_def {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    (v k Γ m : ℕ) (p : γ → ι) (A : γ → Finset V) :
    IsResolvableDesign v k Γ m p A ↔
      Fintype.card V = v ∧ Fintype.card γ = Γ ∧ Fintype.card ι = m ∧
        0 < v ∧ 0 < k ∧ 0 < m ∧ (∀ b : γ, (A b).card = k) ∧
        (∀ u : ι, ∀ x : V, ∃ b : γ, p b = u ∧ x ∈ A b) ∧
        ∀ b₁ b₂ : γ, b₁ ≠ b₂ → p b₁ = p b₂ → Disjoint (A b₁) (A b₂) :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsResolvableDesign`. -/
@[simp, grind =]
lemma isResolvableDesign_iff {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    {v k Γ m : ℕ} {p : γ → ι} {A : γ → Finset V} :
    IsResolvableDesign v k Γ m p A ↔
      Fintype.card V = v ∧ Fintype.card γ = Γ ∧ Fintype.card ι = m ∧
        0 < v ∧ 0 < k ∧ 0 < m ∧ (∀ b : γ, (A b).card = k) ∧
        (∀ u : ι, ∀ x : V, ∃ b : γ, p b = u ∧ x ∈ A b) ∧
        ∀ b₁ b₂ : γ, b₁ ≠ b₂ → p b₁ = p b₂ → Disjoint (A b₁) (A b₂) :=
  Iff.rfl

section ResolvableProperties
variable {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
  {v k Γ m : ℕ} {p : γ → ι} {A : γ → Finset V}

/-- The ground set of a resolvable `(v, k, Γ, m)` design has cardinality `v`. -/
lemma IsResolvableDesign.card_ground (h : IsResolvableDesign v k Γ m p A) :
    Fintype.card V = v := h.1

/-- The block index type of a resolvable `(v, k, Γ, m)` design has cardinality `Γ`. -/
lemma IsResolvableDesign.card_blocks (h : IsResolvableDesign v k Γ m p A) :
    Fintype.card γ = Γ := h.2.1

/-- The parallel-class index type of a resolvable `(v, k, Γ, m)` design has cardinality `m`. -/
lemma IsResolvableDesign.card_classes (h : IsResolvableDesign v k Γ m p A) :
    Fintype.card ι = m := h.2.2.1

/-- The ground-set cardinality `v` of a resolvable design is strictly positive. -/
lemma IsResolvableDesign.pos_ground (h : IsResolvableDesign v k Γ m p A) : 0 < v := h.2.2.2.1

/-- The uniform block size `k` of a resolvable design is strictly positive. -/
lemma IsResolvableDesign.pos_blockSize (h : IsResolvableDesign v k Γ m p A) : 0 < k := h.2.2.2.2.1

/-- The number of parallel classes `m` of a resolvable design is strictly positive. -/
lemma IsResolvableDesign.pos_classes (h : IsResolvableDesign v k Γ m p A) : 0 < m := h.2.2.2.2.2.1

/-- Every block of a resolvable `(v, k, Γ, m)` design has size `k`. -/
lemma IsResolvableDesign.card_block (h : IsResolvableDesign v k Γ m p A) (b : γ) : (A b).card = k :=
  h.2.2.2.2.2.2.1 b

/-- In a resolvable design, each point `x : V` lies in a unique block of each parallel class `u`. -/
theorem IsResolvableDesign.existsUnique_mem_of_class (h : IsResolvableDesign v k Γ m p A)
    (u : ι) (x : V) : ∃! b : γ, p b = u ∧ x ∈ A b := by
  obtain ⟨b, hbu, hbx⟩ := h.2.2.2.2.2.2.2.1 u x
  refine ⟨b, ⟨hbu, hbx⟩, fun b' ⟨hb'u, hb'x⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.2.2.2.2.2.2.2.2 b' b hne (hb'u.trans hbu.symm)) hb'x hbx

/-- Each parallel class `p⁻¹(u)` of a resolvable `(v, k, Γ, m)` design satisfies
`|p⁻¹(u)| * k = v`. -/
theorem IsResolvableDesign.card_class_mul_eq [DecidableEq ι]
    (h : IsResolvableDesign v k Γ m p A) (u : ι) :
    (Finset.univ.filter fun b : γ ↦ p b = u).card * k = v := by
  classical
  let Cu := Finset.univ.filter fun b : γ ↦ p b = u
  have huni : Cu.biUnion A = Finset.univ := by
    ext x
    simp only [Cu, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h.2.2.2.2.2.2.2.1 u x
  have hdisj : (Cu : Set γ).PairwiseDisjoint A := fun b₁ hb₁ b₂ hb₂ hne ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    exact h.2.2.2.2.2.2.2.2 b₁ b₂ hne (hb₁.2.trans hb₂.2.symm)
  have hcard := congrArg Finset.card huni
  rw [Finset.card_biUnion hdisj, Finset.card_univ, h.card_ground] at hcard
  simpa [Cu, h.card_block, Finset.sum_const, smul_eq_mul] using hcard

/-- In any resolvable `(v, k, Γ, m)` design, the block size `k` divides `v`. -/
theorem IsResolvableDesign.blockSize_dvd (h : IsResolvableDesign v k Γ m p A) : k ∣ v := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card_classes ▸ h.pos_classes)
  exact ⟨(Finset.univ.filter fun b : γ ↦ p b = u).card,
    (h.card_class_mul_eq u).symm.trans (mul_comm _ _)⟩

/-- Every parallel class `p⁻¹(u)` of a resolvable `(v, k, Γ, m)` design has exactly `v / k`
blocks. -/
theorem IsResolvableDesign.card_class_eq [DecidableEq ι] (h : IsResolvableDesign v k Γ m p A)
    (u : ι) :
    (Finset.univ.filter fun b : γ ↦ p b = u).card = v / k :=
  Nat.eq_div_of_mul_eq_left h.pos_blockSize.ne' (h.card_class_mul_eq u)

/-- In any resolvable `(v, k, Γ, m)` design, the class size `v / k` is strictly positive. -/
theorem IsResolvableDesign.pos_div (h : IsResolvableDesign v k Γ m p A) : 0 < v / k := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (h.card_classes ▸ h.pos_classes)
  rw [← h.card_class_eq u]
  exact Nat.pos_of_mul_pos_right (by rw [h.card_class_mul_eq u]; exact h.pos_ground)

/-- Total block count of a resolvable `(v, k, Γ, m)` design: `Γ = m * (v / k)`. -/
theorem IsResolvableDesign.card_blocks_eq (h : IsResolvableDesign v k Γ m p A) :
    Γ = m * (v / k) := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset γ)) (t := (Finset.univ : Finset ι)) (f := p)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, h.card_blocks] at hpart
  simp_rw [h.card_class_eq, Finset.sum_const, Finset.card_univ, h.card_classes, smul_eq_mul]
    at hpart
  exact hpart

end ResolvableProperties

/-- A resolvable `(v, k, Γ, m)` design `(p, A)` is *`t`-cross resolvable* with `t`-th cross
intersection number `lam` (`BlockDesign.IsTCrossResolvable`) when `0 < lam`, `t ≤ m`, and any `t`
blocks drawn from `t` distinct parallel classes intersect in exactly `lam` points. -/
def IsTCrossResolvable {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    (t v k Γ m lam : ℕ) (p : γ → ι) (A : γ → Finset V) : Prop :=
  IsResolvableDesign v k Γ m p A ∧ 0 < lam ∧ t ≤ m ∧
    ∀ T : Finset γ, T.card = t → Set.InjOn p (T : Set γ) →
      (by classical exact (Finset.univ.filter fun x : V ↦ ∀ b ∈ T, x ∈ A b).card) = lam

/-- Definitional unfolding of `BlockDesign.IsTCrossResolvable`. -/
lemma isTCrossResolvable_def {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
    (t v k Γ m lam : ℕ) (p : γ → ι) (A : γ → Finset V) :
    IsTCrossResolvable t v k Γ m lam p A ↔
      IsResolvableDesign v k Γ m p A ∧ 0 < lam ∧ t ≤ m ∧
        ∀ T : Finset γ, T.card = t → Set.InjOn p (T : Set γ) →
          (by classical exact (Finset.univ.filter fun x : V ↦ ∀ b ∈ T, x ∈ A b).card) = lam :=
  Iff.rfl

/-- Characterization of `BlockDesign.IsTCrossResolvable` with explicit `[DecidableEq V]`. -/
@[simp, grind =]
lemma isTCrossResolvable_iff {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι] [DecidableEq V]
    {t v k Γ m lam : ℕ} {p : γ → ι} {A : γ → Finset V} :
    IsTCrossResolvable t v k Γ m lam p A ↔
      IsResolvableDesign v k Γ m p A ∧ 0 < lam ∧ t ≤ m ∧
        ∀ T : Finset γ, T.card = t → Set.InjOn p (T : Set γ) →
          (Finset.univ.filter fun x : V ↦ ∀ b ∈ T, x ∈ A b).card = lam := by
  rw [isTCrossResolvable_def]; congr!

section CrossResolvableProjections
variable {V γ ι : Type*} [Fintype V] [Fintype γ] [Fintype ι]
  {t v k Γ m lam : ℕ} {p : γ → ι} {A : γ → Finset V}

/-- Underlying resolvable design of a `t`-cross resolvable design. -/
lemma IsTCrossResolvable.isResolvable (h : IsTCrossResolvable t v k Γ m lam p A) :
    IsResolvableDesign v k Γ m p A := h.1

/-- The `t`-th cross intersection number `lam` is strictly positive. -/
lemma IsTCrossResolvable.pos (h : IsTCrossResolvable t v k Γ m lam p A) : 0 < lam := h.2.1

/-- The crossing strength `t` does not exceed the number of parallel classes `m`. -/
lemma IsTCrossResolvable.t_le_classes (h : IsTCrossResolvable t v k Γ m lam p A) : t ≤ m := h.2.2.1

/-- The common intersection of `t` blocks from `t` distinct parallel classes has size `lam`. -/
lemma IsTCrossResolvable.card_inter_eq [DecidableEq V] (h : IsTCrossResolvable t v k Γ m lam p A)
    {T : Finset γ} (hT : T.card = t) (hT_inj : Set.InjOn p (T : Set γ)) :
    (Finset.univ.filter fun x : V ↦ ∀ b ∈ T, x ∈ A b).card = lam := by
  classical exact (isTCrossResolvable_iff.mp h).2.2.2 T hT hT_inj

/-- Duality theorem: the dual block family `dualBlocks A` of a `t`-cross resolvable
`(v, k, Γ, m, lam)` design is a `t-(m, v / k, m, lam)` group divisible `t`-design with group map
`p : γ → ι`. -/
theorem IsTCrossResolvable.isTGDD_dualBlocks (h : IsTCrossResolvable t v k Γ m lam p A) :
    IsTGDD t m (v / k) m lam p (dualBlocks A) := by
  classical
  rw [isTGDD_iff]
  refine ⟨h.isResolvable.card_classes, fun u ↦ h.isResolvable.card_class_eq u,
    h.isResolvable.pos_div, h.pos, h.t_le_classes, le_rfl, fun x ↦ ?_, fun T hT hT_inj ↦ ?_⟩
  · have hinj : Set.InjOn p ((dualBlocks A x : Finset γ) : Set γ) := fun b₁ hb₁ b₂ hb₂ hpb ↦ by
      rw [Finset.mem_coe, mem_dualBlocks_iff] at hb₁ hb₂
      exact (h.isResolvable.existsUnique_mem_of_class (p b₁) x).unique ⟨rfl, hb₁⟩ ⟨hpb.symm, hb₂⟩
    have hcard : (dualBlocks A x).card = m := by
      have hbij : (dualBlocks A x).card = (Finset.univ : Finset ι).card := by
        refine Finset.card_bij (fun b _ ↦ p b) (fun _ _ ↦ Finset.mem_univ _)
          (fun b₁ hb₁ b₂ hb₂ hpb ↦ hinj hb₁ hb₂ hpb) (fun u _ ↦ ?_)
        obtain ⟨b, hbu, hbx⟩ := (h.isResolvable.existsUnique_mem_of_class u x).exists
        exact ⟨b, mem_dualBlocks_iff.mpr hbx, hbu⟩
      simpa [h.isResolvable.card_classes] using hbij
    exact ⟨hcard, hinj⟩
  · rw [← h.card_inter_eq hT hT_inj]
    congr 1; ext x; simp [Finset.subset_iff]

end CrossResolvableProjections

/-- Block family associated to an orthogonal array `M : Matrix V ι α`, indexed by `(i, a) : ι × α`
with `x ∈ oaToBlocks M (i, a) ↔ M x i = a`. -/
noncomputable def oaToBlocks {V ι α : Type*} [Fintype V] (M : Matrix V ι α) (ia : ι × α) :
    Finset V :=
  by classical exact Finset.univ.filter fun r : V ↦ M r ia.1 = ia.2

/-- Definitional unfolding of `BlockDesign.oaToBlocks`. -/
lemma oaToBlocks_def {V ι α : Type*} [Fintype V] (M : Matrix V ι α) (ia : ι × α) :
    oaToBlocks M ia = (by classical exact Finset.univ.filter fun r : V ↦ M r ia.1 = ia.2) := rfl

/-- Membership characterization for `BlockDesign.oaToBlocks`. -/
@[simp, grind =]
lemma mem_oaToBlocks_iff {V ι α : Type*} [Fintype V] {M : Matrix V ι α} {ia : ι × α} {r : V} :
    r ∈ oaToBlocks M ia ↔ M r ia.1 = ia.2 := by
  classical simp [oaToBlocks]

/-- Matrix associated to a block family `A : ι × α → Finset V`, assigning to `(r, i)` the unique
level `a : α` with `r ∈ A (i, a)` (or `Classical.arbitrary α` if none exists). -/
noncomputable def blocksToOA {V ι α : Type*} [Nonempty α] (A : ι × α → Finset V) :
    Matrix V ι α :=
  Matrix.of fun r i ↦ by
    classical exact if h : ∃ a : α, r ∈ A (i, a) then h.choose else Classical.arbitrary α

/-- Definitional unfolding of `BlockDesign.blocksToOA`. -/
lemma blocksToOA_def {V ι α : Type*} [Nonempty α] (A : ι × α → Finset V) :
    blocksToOA A = Matrix.of (fun r i ↦ by
      classical exact if h : ∃ a : α, r ∈ A (i, a) then h.choose else Classical.arbitrary α) :=
  rfl

/-- On any resolvable design `(Prod.fst, A)` indexed by `ι × α`,
`blocksToOA A r i = a ↔ r ∈ A (i, a)`. -/
lemma blocksToOA_apply_eq_iff {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α] [Nonempty α]
    {v k Γ m : ℕ} {A : ι × α → Finset V} (hA : IsResolvableDesign v k Γ m Prod.fst A)
    (r : V) (i : ι) (a : α) :
    blocksToOA A r i = a ↔ r ∈ A (i, a) := by
  classical
  obtain ⟨⟨i', a'⟩, ⟨hi', ha'⟩, huniq⟩ := hA.existsUnique_mem_of_class i r
  dsimp at hi'
  rw [hi'] at ha' huniq
  have hex : ∃ x : α, r ∈ A (i, x) := ⟨a', ha'⟩
  simp only [blocksToOA, Matrix.of_apply]
  by_cases h : ∃ x : α, r ∈ A (i, x)
  · simp only [h, ↓reduceDIte]
    exact ⟨fun hch ↦ hch ▸ h.choose_spec, fun hra ↦
      congrArg Prod.snd ((huniq (i, h.choose) ⟨rfl, h.choose_spec⟩).trans
        (huniq (i, a) ⟨rfl, hra⟩).symm)⟩
  · exact False.elim (h hex)

/-- Helper proving `IsTCrossResolvable` for `oaToBlocks M` using an explicit `|V|` identity. -/
lemma isTCrossResolvable_oaToBlocks_of_card {V ι α : Type*} [Fintype V] [Fintype ι]
    [Fintype α] {lam m q t : ℕ} {M : Matrix V ι α} (hM : M.IsOrthogonalArray lam m q t)
    (hV : Fintype.card V = lam * q ^ t) (ht : 1 ≤ t) :
    IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst
      (oaToBlocks M) := by
  classical
  rw [isTCrossResolvable_iff, isResolvableDesign_iff]
  have hm_pos : 0 < m := lt_of_lt_of_le ht hM.le_cols
  refine ⟨⟨hV, ?_, hM.card_cols, mul_pos hM.pos (pow_pos hM.pos_levels _),
    mul_pos hM.pos (pow_pos hM.pos_levels _), hm_pos, fun ⟨i, a⟩ ↦ ?_, fun i x ↦ ?_,
    fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hne hi ↦ ?_⟩, hM.pos, hM.le_cols, fun T hT hT_inj ↦ ?_⟩
  · rw [Fintype.card_prod, hM.card_cols, hM.card_levels]
  · simpa [oaToBlocks] using hM.card_filter_col_eq ht i a
  · exact ⟨(i, M x i), rfl, mem_oaToBlocks_iff.mpr rfl⟩
  · dsimp at hi; subst hi
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [mem_oaToBlocks_iff] at hr₁ hr₂
    exact hne (congrArg (Prod.mk i₁) (hr₁.symm.trans hr₂))
  · let S : Finset ι := T.image Prod.fst
    have hScard : S.card = t := (Finset.card_image_of_injOn hT_inj).trans hT
    have hex : ∀ c : S, ∃ b : ι × α, b ∈ T ∧ b.1 = c.val := fun c ↦ Finset.mem_image.mp c.property
    let w : S → α := fun c ↦ (Classical.choose (hex c)).2
    rw [← hM.card_filter_eq hScard w]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_oaToBlocks_iff]
    constructor
    · intro hx c
      have hc := Classical.choose_spec (hex c)
      rw [← hc.2]
      exact hx _ hc.1
    · intro hx b hb
      let c : S := ⟨b.1, Finset.mem_image_of_mem _ hb⟩
      have hc := Classical.choose_spec (hex c)
      have hbeq : Classical.choose (hex c) = b := hT_inj hc.1 hb hc.2
      simpa [w, hbeq] using hx c

/-- From any `OA_lam(m, q, t)` of strength `1 ≤ t`, `oaToBlocks M` is a `t`-cross resolvable
`(lam * q ^ t, lam * q ^ (t - 1), m * q, m, lam)` design. -/
theorem isTCrossResolvable_oaToBlocks {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    {lam m q t : ℕ} {M : Matrix V ι α} (hM : M.IsOrthogonalArray lam m q t) (ht : 1 ≤ t) :
    IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst
      (oaToBlocks M) :=
  isTCrossResolvable_oaToBlocks_of_card hM hM.card_rows ht

/-- From any `t`-cross resolvable `(lam * q ^ t, lam * q ^ (t - 1), m * q, m, lam)` design
`(Prod.fst, A)` on `ι × α`, `blocksToOA A` is an `OA_lam(m, q, t)`. -/
theorem IsTCrossResolvable.isOrthogonalArray_blocksToOA {V ι α : Type*}
    [Fintype V] [Fintype ι] [Fintype α] [Nonempty α] {lam m q t : ℕ} {A : ι × α → Finset V}
    (hA : IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst A)
    (hι : Fintype.card ι = m) (hα : Fintype.card α = q) (hq : 2 ≤ q) :
    (blocksToOA A).IsOrthogonalArray lam m q t := by
  classical
  rw [Matrix.isOrthogonalArray_iff]
  refine ⟨hι, hα, hA.pos, hq, hA.t_le_classes, fun S hS w ↦ ?_⟩
  let T : Finset (ι × α) := S.attach.image fun c ↦ (c.val, w c)
  have hTinj_map : Set.InjOn (fun c : S ↦ (c.val, w c)) (S.attach : Set S) := fun c₁ _ c₂ _ hc ↦
    Subtype.ext (congrArg Prod.fst hc)
  have hTcard : T.card = t := by
    rw [Finset.card_image_of_injOn hTinj_map, Finset.card_attach, hS]
  have hT_inj : Set.InjOn Prod.fst (T : Set (ι × α)) := by
    intro b₁ hb₁ b₂ hb₂ hfst
    rw [Finset.mem_coe, Finset.mem_image] at hb₁ hb₂
    rcases hb₁ with ⟨c₁, _, rfl⟩
    rcases hb₂ with ⟨c₂, _, rfl⟩
    have hc : c₁ = c₂ := Subtype.ext hfst
    subst hc; rfl
  rw [← hA.card_inter_eq hTcard hT_inj]
  congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blocksToOA_apply_eq_iff hA.isResolvable]
  exact ⟨fun hr b hb ↦ by rcases Finset.mem_image.mp hb with ⟨c, _, rfl⟩; exact hr c,
    fun hr c ↦ hr (c.val, w c) (Finset.mem_image_of_mem _ (Finset.mem_attach _ c))⟩

/-- Canonical equivalence between `t`-cross resolvable designs `(Prod.fst, A)` with parameters
`(lam * q ^ t, lam * q ^ (t - 1), m * q, m, lam)` and orthogonal arrays `OA_lam(m, q, t)`. -/
noncomputable def crossResolvableEquivOA {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t) :
    {A : ι × α → Finset V //
      IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst A} ≃
      {M : Matrix V ι α // M.IsOrthogonalArray lam m q t} :=
  let : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  { toFun := fun A ↦ ⟨blocksToOA A.val, A.property.isOrthogonalArray_blocksToOA hι hα hq⟩
    invFun := fun M ↦ ⟨oaToBlocks M.val, isTCrossResolvable_oaToBlocks_of_card M.property hV ht⟩
    left_inv := fun A ↦ Subtype.ext (by
      ext ⟨i, a⟩ r
      rw [mem_oaToBlocks_iff, blocksToOA_apply_eq_iff A.property.isResolvable])
    right_inv := fun M ↦ Subtype.ext (by
      ext r i
      rw [blocksToOA_apply_eq_iff (isTCrossResolvable_oaToBlocks M.property ht).isResolvable,
        mem_oaToBlocks_iff]) }

/-- Evaluation of `BlockDesign.crossResolvableEquivOA`. -/
@[simp, grind =]
lemma crossResolvableEquivOA_apply {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    [Nonempty α] {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (A : {A : ι × α → Finset V //
      IsTCrossResolvable t (lam * q ^ t) (lam * q ^ (t - 1)) (m * q) m lam Prod.fst A}) :
    (crossResolvableEquivOA hV hι hα hq ht A).val = blocksToOA A.val := rfl

/-- Inverse evaluation of `BlockDesign.crossResolvableEquivOA`. -/
@[simp, grind =]
lemma crossResolvableEquivOA_symm_apply {V ι α : Type*} [Fintype V] [Fintype ι] [Fintype α]
    {lam m q t : ℕ} (hV : Fintype.card V = lam * q ^ t) (hι : Fintype.card ι = m)
    (hα : Fintype.card α = q) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (M : {M : Matrix V ι α // M.IsOrthogonalArray lam m q t}) :
    ((crossResolvableEquivOA hV hι hα hq ht).symm M).val = oaToBlocks M.val := rfl

/-- Concrete `2-(4, 2, 6, 3, 1)` cross-resolvable design obtained from `Matrix.oaFourThreeTwo`. -/
theorem isTCrossResolvable_oaToBlocks_oaFourThreeTwo :
    IsTCrossResolvable 2 4 2 6 3 1 Prod.fst (oaToBlocks Matrix.oaFourThreeTwo) :=
  isTCrossResolvable_oaToBlocks Matrix.isOrthogonalArray_oaFourThreeTwo (by omega)

/-- Concrete `2-(3, 2, 3, 1)` group divisible `2`-design obtained by dualizing the
`2-(4, 2, 6, 3, 1)` cross-resolvable design. -/
theorem isTGDD_dualBlocks_oaFourThreeTwo :
    IsTGDD 2 3 2 3 1 Prod.fst (dualBlocks (oaToBlocks Matrix.oaFourThreeTwo)) :=
  isTCrossResolvable_oaToBlocks_oaFourThreeTwo.isTGDD_dualBlocks

/-- Non-tautology witness for `BlockDesign.IsResolvableDesign`: constant empty blocks fail to be
resolvable. -/
theorem not_isResolvableDesign_empty_blocks :
    ¬ IsResolvableDesign 4 2 6 3 Prod.fst (fun _ : Fin 3 × Fin 2 ↦ (∅ : Finset (Fin 4))) := by
  intro h; have hc := h.card_block (0, 0); simp at hc

/-- Non-tautology witness for `BlockDesign.IsTCrossResolvable`: constant empty blocks fail to be
`2`-cross resolvable. -/
theorem not_isTCrossResolvable_empty_blocks :
    ¬ IsTCrossResolvable 2 4 2 6 3 1 Prod.fst
      (fun _ : Fin 3 × Fin 2 ↦ (∅ : Finset (Fin 4))) :=
  fun h ↦ not_isResolvableDesign_empty_blocks h.isResolvable

/-- Non-tautology witness for `BlockDesign.IsTGDD`: constant empty blocks fail to be a
`2-(3, 2, 3, 1)` GDD. -/
theorem not_isTGDD_empty_blocks :
    ¬ IsTGDD 2 3 2 3 1 Prod.fst (fun _ : Fin 4 ↦ (∅ : Finset (Fin 3 × Fin 2))) := by
  intro h; have hc := h.card_block 0; simp at hc

end CrossResolvableDuality

end BlockDesign
