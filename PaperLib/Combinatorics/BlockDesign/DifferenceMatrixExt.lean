module

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrix
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Difference Matrices and Strong Difference Family Composition

This module bridges row-wise difference matrices (`Matrix.IsDiffMatrix`) and additive difference
matrices (`Matrix.IsAdditiveDiffMatrix`) over finite additive commutative groups to the canonical
difference matrix carrier `Matrix.IsDifferenceMatrix` (via transpose), constructs the canonical
zero-sum tuple difference matrix (`Matrix.zeroSumTuplesDM`) of index $|H|^{k - 2}$ for $k \ge 3$
on top of `Matrix.IsDifferenceMatrix`, and derives the composition (`Multiset.sdfComposeDM`) of a
strong difference family in $G$ with a difference matrix over $H$ to form a strong difference family
in $G \times H$.

## Main declarations

- `Matrix.IsDiffMatrix`, `Matrix.IsDifferenceMatrix.isDiffMatrix_transpose`,
  `Matrix.IsDiffMatrix.transpose_isDifferenceMatrix`,
  `Matrix.isDiffMatrix_iff_transpose_isDifferenceMatrix`, `Matrix.IsDiffMatrix.card_cols`,
  `Matrix.IsDiffMatrix.submatrix_row`, `Matrix.IsDiffMatrix.submatrix_col`,
  `Matrix.not_isDiffMatrix_zero`, `Matrix.IsAdditiveDiffMatrix`: bridges between `IsDiffMatrix` and
  `Matrix.IsDifferenceMatrix`, row/column reindexing invariance, column-count identity, negative
  witness, and additive difference matrices.
- `Matrix.zeroSumTuplesDM`, `Matrix.isDifferenceMatrix_transpose_zeroSumTuplesDM`,
  `Matrix.isDiffMatrix_zeroSumTuplesDM`, `Matrix.isAdditiveDiffMatrix_zeroSumTuplesDM`: zero-sum
  $k$-tuple difference matrices over any finite additive commutative group $H$ for $3 \le k$.
- `Multiset.sdfComposeBlock`, `Multiset.sdfComposeDM`, `Multiset.card_sdfComposeBlock`,
  `Multiset.card_sdfComposeDM`, `Multiset.sdfComposeBlock_bind_diffMultiset_of_isDifferenceMatrix`,
  `Multiset.sdfComposeBlock_bind_diffMultiset`, `Multiset.card_mem_sdfComposeBlock`,
  `Multiset.sum_mem_sdfComposeBlock`,
  `Multiset.isStrongDiffFamily_sdfComposeDM_of_isDifferenceMatrix`,
  `Multiset.isStrongDiffFamily_sdfComposeDM`,
  `Multiset.isAdditiveSDF_sdfComposeDM_of_isDifferenceMatrix`,
  `Multiset.isAdditiveSDF_sdfComposeDM`, `Multiset.isAdditiveSDF_sdfComposeDM_zmodFive_zmodTwo`:
  composition of strong difference families with difference matrices (`Matrix.IsDifferenceMatrix`
  and `Matrix.IsDiffMatrix`) and preservation of additivity.

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Finset

section DifferenceMatrix

variable {H k C : Type*}

/-- An `(H, k, μ)`-*difference matrix* (`Matrix.IsDiffMatrix`) over a finite additive commutative
group `H` is a `k × C` matrix `M` with entries in `H` such that for every pair of distinct rows
`i ≠ j`, the multiset of row differences `M i c - M j c` (`c ∈ C`) equals `μ` copies of `H`. -/
def IsDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] (M : Matrix k C H) (μ : ℕ) : Prop :=
  ∀ i j : k, i ≠ j →
    (Finset.univ.val.map fun c : C ↦ M i c - M j c) = μ • (Finset.univ : Finset H).val

/-- Propositional equality unfolding `Matrix.IsDiffMatrix`. -/
lemma isDiffMatrix_def [AddCommGroup H] [Fintype H] [Fintype C] (M : Matrix k C H) (μ : ℕ) :
    IsDiffMatrix M μ =
      (∀ i j : k, i ≠ j →
        (Finset.univ.val.map fun c : C ↦ M i c - M j c) =
          μ • (Finset.univ : Finset H).val) := by rfl

/-- Characterization of `Matrix.IsDiffMatrix`. -/
lemma isDiffMatrix_iff [AddCommGroup H] [Fintype H] [Fintype C]
    {M : Matrix k C H} {μ : ℕ} :
    IsDiffMatrix M μ ↔
      ∀ i j : k, i ≠ j →
        (Finset.univ.val.map fun c : C ↦ M i c - M j c) =
          μ • (Finset.univ : Finset H).val := by rfl

/-- Transposing a `Matrix.IsDifferenceMatrix` yields a row-wise `Matrix.IsDiffMatrix`. -/
theorem IsDifferenceMatrix.isDiffMatrix_transpose [AddCommGroup H] [Fintype H] [Fintype C]
    {D : Matrix C k H} {μ : ℕ} (hD : D.IsDifferenceMatrix μ) : Dᵀ.IsDiffMatrix μ :=
  fun _ _ hij ↦ hD.map_sub_eq_nsmul hij

/-- Every `(H, k, μ)`-difference matrix with at least two rows transposes to a canonical
`Matrix.IsDifferenceMatrix`. -/
theorem IsDiffMatrix.transpose_isDifferenceMatrix [AddCommGroup H] [Fintype H] [Fintype C]
    [Nontrivial k] {M : Matrix k C H} {μ : ℕ} (hM : M.IsDiffMatrix μ) :
    Mᵀ.IsDifferenceMatrix μ := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne k
  have hcard : Fintype.card C = μ * Fintype.card H := by
    simpa using congrArg Multiset.card (hM i₀ j₀ hij₀)
  exact isDifferenceMatrix_iff_multiset.mpr ⟨hcard, fun i j hij ↦ hM i j hij⟩

/-- Equivalence between `Matrix.IsDiffMatrix M μ` and `(Mᵀ).IsDifferenceMatrix μ` when the row
index type `k` is nontrivial. -/
theorem isDiffMatrix_iff_transpose_isDifferenceMatrix [AddCommGroup H] [Fintype H] [Fintype C]
    [Nontrivial k] {M : Matrix k C H} {μ : ℕ} :
    M.IsDiffMatrix μ ↔ Mᵀ.IsDifferenceMatrix μ :=
  ⟨IsDiffMatrix.transpose_isDifferenceMatrix, fun h ↦ by
    simpa [Matrix.transpose_transpose] using h.isDiffMatrix_transpose⟩

/-- Every `(H, k, μ)`-difference matrix with at least two rows has `Fintype.card C = μ * |H|`. -/
theorem IsDiffMatrix.card_cols [AddCommGroup H] [Fintype H] [Fintype C] [Nontrivial k]
    {M : Matrix k C H} {μ : ℕ} (hM : M.IsDiffMatrix μ) :
    Fintype.card C = μ * Fintype.card H :=
  hM.transpose_isDifferenceMatrix.card_rows

/-- Reindexing rows of a difference matrix along an equivalence preserves
`Matrix.IsDiffMatrix`. -/
theorem IsDiffMatrix.submatrix_row [AddCommGroup H] [Fintype H] [Fintype C]
    {k' : Type*} (e : k' ≃ k) {M : Matrix k C H} {μ : ℕ} (hM : M.IsDiffMatrix μ) :
    IsDiffMatrix (M.submatrix e id) μ :=
  fun i j hij ↦ hM (e i) (e j) (fun h ↦ hij (e.injective h))

/-- Reindexing columns of a difference matrix along an equivalence preserves
`Matrix.IsDiffMatrix`. -/
theorem IsDiffMatrix.submatrix_col [AddCommGroup H] [Fintype H] [Fintype C]
    {C' : Type*} [Fintype C'] (e : C' ≃ C) {M : Matrix k C H} {μ : ℕ}
    (hM : M.IsDiffMatrix μ) :
    IsDiffMatrix (M.submatrix id e) μ := by
  by_cases hk : Nontrivial k
  · exact (hM.transpose_isDifferenceMatrix.submatrix e
      Function.injective_id).isDiffMatrix_transpose
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- Negative witness: the `3 × 2` zero matrix over `ZMod 2` is not a `(ZMod 2, 3, 1)`-difference
matrix (the difference of rows `0` and `1` misses `1 : ZMod 2`). -/
theorem not_isDiffMatrix_zero :
    ¬ (0 : Matrix (Fin 3) (Fin 2) (ZMod 2)).IsDiffMatrix 1 := by
  intro hM
  have hT := hM.transpose_isDifferenceMatrix
  have h01 := hT.card_filter_sub_eq (j₁ := (0 : Fin 3)) (j₂ := 1) (by decide) (1 : ZMod 2)
  revert h01
  decide

/-- An `(H, k, μ)`-difference matrix `M` is *additive* (`Matrix.IsAdditiveDiffMatrix`) if every
column `c : C` has zero sum `∑ i : k, M i c = 0`. -/
def IsAdditiveDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    (M : Matrix k C H) (μ : ℕ) : Prop :=
  IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0

/-- Propositional equality unfolding `Matrix.IsAdditiveDiffMatrix`. -/
lemma isAdditiveDiffMatrix_def [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    (M : Matrix k C H) (μ : ℕ) :
    IsAdditiveDiffMatrix M μ = (IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0) := by rfl

/-- Characterization of `Matrix.IsAdditiveDiffMatrix`. -/
lemma isAdditiveDiffMatrix_iff [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} :
    IsAdditiveDiffMatrix M μ ↔ IsDiffMatrix M μ ∧ ∀ c : C, ∑ i : k, M i c = 0 := by rfl

/-- Every additive difference matrix is a difference matrix. -/
lemma IsAdditiveDiffMatrix.isDiffMatrix [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} (hM : IsAdditiveDiffMatrix M μ) : IsDiffMatrix M μ := hM.1

/-- Every column of an additive difference matrix sums to `0`. -/
lemma IsAdditiveDiffMatrix.col_sum_eq_zero [AddCommGroup H] [Fintype H] [Fintype C] [Fintype k]
    {M : Matrix k C H} {μ : ℕ} (hM : IsAdditiveDiffMatrix M μ) (c : C) :
    ∑ i : k, M i c = 0 := hM.2 c

variable (H) in
/-- Canonical zero-sum tuple difference matrix `zeroSumTuplesDM H k` indexed by `Fin k` and
`{v : Fin k → H // ∑ i, v i = 0}`, with `(i, v)`-entry equal to `v.1 i`. -/
def zeroSumTuplesDM [AddCommGroup H] (k : ℕ) :
    Matrix (Fin k) {v : Fin k → H // ∑ i, v i = 0} H :=
  fun i v ↦ v.val i

variable (H) in
/-- Propositional equality unfolding `Matrix.zeroSumTuplesDM`. -/
lemma zeroSumTuplesDM_def [AddCommGroup H] (k : ℕ) :
    zeroSumTuplesDM H k = (fun i (v : {v : Fin k → H // ∑ i, v i = 0}) ↦ v.val i) := by rfl

/-- Entry evaluation of `Matrix.zeroSumTuplesDM`. -/
@[simp, grind =]
lemma zeroSumTuplesDM_apply [AddCommGroup H] (k : ℕ)
    (i : Fin k) (v : {v : Fin k → H // ∑ i, v i = 0}) :
    zeroSumTuplesDM H k i v = v.val i := by rfl

private lemma exists_zeroSumTuplesEquiv [AddCommGroup H] {k : ℕ} (hk : 3 ≤ k)
    {i j : Fin k} (hij : i ≠ j) :
    ∃ (T : Finset (Fin k)) (e : {v : Fin k → H // ∑ r, v r = 0} ≃ H × (T → H)),
      #T = k - 2 ∧ ∀ v, (e v).1 = v.val i - v.val j := by
  let U : Finset (Fin k) := Finset.univ
  have hrem_pos : 0 < #(U \ {i, j}) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hij]
    omega
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hrem_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm₀
  rcases hm₀ with ⟨_, hm₀i, hm₀j⟩
  let T : Finset (Fin k) := (U.erase i).erase m₀
  have hjT : j ∈ T := Finset.mem_erase.mpr
    ⟨Ne.symm hm₀j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩⟩
  have hTcard : #T = k - 2 := by
    have hm₀_erase : m₀ ∈ U.erase i := Finset.mem_erase.mpr ⟨hm₀i, Finset.mem_univ m₀⟩
    rw [Finset.card_erase_of_mem hm₀_erase, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hU_eq : U = insert i (insert m₀ T) := by
    ext r
    simp only [U, T, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  have hi_notMem : i ∉ insert m₀ T := by simp [T, Ne.symm hm₀i]
  have hm₀_notMem : m₀ ∉ T := Finset.notMem_erase m₀ (U.erase i)
  have hsum_split : ∀ f : Fin k → H,
      ∑ r : Fin k, f r = f i + f m₀ + ∑ t : T, f t.val := by
    intro f
    change ∑ r ∈ U, f r = _
    rw [hU_eq, Finset.sum_insert hi_notMem, Finset.sum_insert hm₀_notMem,
      ← Finset.sum_coe_sort T]
    abel
  have memT_of_ne (r : Fin k) (hri : r ≠ i) (hrm : r ≠ m₀) : r ∈ T :=
    Finset.mem_erase.mpr ⟨hrm, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩
  let mkVec : H → (T → H) → Fin k → H := fun h w r ↦
    if hri : r = i then w ⟨j, hjT⟩ + h
    else if hrm : r = m₀ then -(w ⟨j, hjT⟩ + h + ∑ t : T, w t)
    else w ⟨r, memT_of_ne r hri hrm⟩
  have hmkVec_sum : ∀ h w, ∑ r : Fin k, mkVec h w r = 0 := by
    intro h w
    rw [hsum_split (mkVec h w)]
    have h1 : mkVec h w i = w ⟨j, hjT⟩ + h := by simp [mkVec]
    have h2 : mkVec h w m₀ = -(w ⟨j, hjT⟩ + h + ∑ t : T, w t) := by simp [mkVec, hm₀i]
    have h3 : ∑ t : T, mkVec h w t.val = ∑ t : T, w t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hti : t.val ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp t.property).2).1
      have htm : t.val ≠ m₀ := (Finset.mem_erase.mp t.property).1
      simp [mkVec, hti, htm]
    rw [h1, h2, h3]
    abel
  let e : {v : Fin k → H // ∑ r, v r = 0} ≃ H × (T → H) :=
    { toFun := fun v ↦ (v.val i - v.val j, fun t : T ↦ v.val t.val)
      invFun := fun p ↦ ⟨mkVec p.1 p.2, hmkVec_sum p.1 p.2⟩
      left_inv := fun v ↦ by
        ext r
        dsimp only
        by_cases hri : r = i
        · subst hri
          simp [mkVec]
        · by_cases hrm : r = m₀
          · rw [hrm]
            simp only [mkVec, hm₀i, ↓reduceDIte]
            have hvsum := v.property
            rw [hsum_split v.val] at hvsum
            calc
              -(v.val j + (v.val i - v.val j) + ∑ t : T, v.val t.val)
                  = -(v.val i + ∑ t : T, v.val t.val) := by abel
              _ = -(v.val i + ∑ t : T, v.val t.val) + (v.val i + v.val m₀ +
                  ∑ t : T, v.val t.val) := by
                  rw [hvsum, add_zero]
              _ = v.val m₀ := by abel
          · simp [mkVec, hri, hrm]
      right_inv := fun ⟨h, w⟩ ↦ Prod.ext
        (by
          have hi_val : mkVec h w i = w ⟨j, hjT⟩ + h := by simp [mkVec]
          have hj_val : mkVec h w j = w ⟨j, hjT⟩ := by
            simp [mkVec, Ne.symm hij, Ne.symm hm₀j]
          dsimp only
          rw [hi_val, hj_val, add_sub_cancel_left])
        (funext fun ⟨t, ht⟩ ↦ by
          have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have htm : t ≠ m₀ := (Finset.mem_erase.mp ht).1
          simp [mkVec, hti, htm]) }
  exact ⟨T, e, hTcard, fun _ ↦ rfl⟩

/-- For `3 ≤ k`, `(Matrix.zeroSumTuplesDM H k)ᵀ` is a `Matrix.IsDifferenceMatrix` of index
`|H| ^ (k - 2)`. -/
theorem isDifferenceMatrix_transpose_zeroSumTuplesDM [AddCommGroup H] [Fintype H]
    [DecidableEq H] {k : ℕ} (hk : 3 ≤ k) :
    (zeroSumTuplesDM H k)ᵀ.IsDifferenceMatrix ((Fintype.card H) ^ (k - 2)) := by
  rw [isDifferenceMatrix_iff]
  refine ⟨?_, fun i j hij d ↦ ?_⟩
  · obtain ⟨T, e, hTcard, _⟩ :=
      exists_zeroSumTuplesEquiv (H := H) hk
        (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hTcard,
      mul_comm]
  · obtain ⟨T, e, hTcard, he_fst⟩ := exists_zeroSumTuplesEquiv (H := H) hk hij
    have hcard_fun : Fintype.card (T → H) = Fintype.card H ^ (k - 2) := by
      rw [Fintype.card_fun, Fintype.card_coe, hTcard]
    rw [← hcard_fun, ← Finset.card_univ (α := T → H)]
    refine Finset.card_bij (fun c _ ↦ (e c).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ h2
      rw [Finset.mem_filter] at hc₁ hc₂
      apply e.injective
      exact Prod.ext
        ((he_fst c₁).trans (hc₁.2.trans (hc₂.2.symm.trans (he_fst c₂).symm))) h2
    · intro w _
      refine ⟨e.symm (d, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h1 : (e (e.symm (d, w))).1 = d := by simp
        exact (he_fst _).symm.trans h1
      · simp

/-- For `3 ≤ k`, `Matrix.zeroSumTuplesDM H k` is an `(H, k, |H| ^ (k - 2))`-difference matrix. -/
theorem isDiffMatrix_zeroSumTuplesDM [AddCommGroup H] [Fintype H] [DecidableEq H]
    {k : ℕ} (hk : 3 ≤ k) :
    (zeroSumTuplesDM H k).IsDiffMatrix ((Fintype.card H) ^ (k - 2)) :=
  (isDifferenceMatrix_transpose_zeroSumTuplesDM hk).isDiffMatrix_transpose

/-- For `3 ≤ k`, `Matrix.zeroSumTuplesDM H k` is an additive `(H, k, |H| ^ (k - 2))`-difference
matrix. -/
theorem isAdditiveDiffMatrix_zeroSumTuplesDM [AddCommGroup H] [Fintype H] [DecidableEq H]
    {k : ℕ} (hk : 3 ≤ k) :
    (zeroSumTuplesDM H k).IsAdditiveDiffMatrix ((Fintype.card H) ^ (k - 2)) :=
  ⟨isDiffMatrix_zeroSumTuplesDM hk, fun v ↦ v.property⟩

end DifferenceMatrix

end Matrix

namespace Multiset

section SDFComposeDM

open scoped Matrix

variable {G H : Type*}

private lemma diffMultiset_eq_zero_of_card_le_one {α : Type*} [AddGroup α] {s : Multiset α}
    (hs : s.card ≤ 1) : s.diffMultiset = 0 := by
  rw [← Multiset.card_eq_zero, Multiset.card_diffMultiset]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma nsmul_product {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    (n • s) ×ˢ t = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma product_nsmul {α β : Type*} (n : ℕ) (s : Multiset α) (t : Multiset β) :
    s ×ˢ (n • t) = n • (s ×ˢ t) := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma bind_nsmul_right {α β : Type*} (s : Multiset α) (n : ℕ)
    (f : α → Multiset β) :
    (s.bind fun a ↦ n • f a) = n • s.bind f := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_nsmul, ih]

private lemma singleton_sprod {α β : Type*} (a : α) (t : Multiset β) :
    ({a} : Multiset α) ×ˢ t = t.map (Prod.mk a) := by
  simp [SProd.sprod, product]

/-- Block expansion of a multiset `B : Multiset G` of size `Fintype.card ι` along a matrix
`M : Matrix ι C H`: enumerating `B` by `b : ι → G` produces the `Fintype.card C` blocks
`{(b i, M i c) | i : ι}` in `G × H` (returning `0` if `B.card ≠ Fintype.card ι`). -/
noncomputable def sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) (B : Multiset G) :
    Multiset (Multiset (G × H)) :=
  if h : B.card = Fintype.card ι then
    let e : ι ≃ Fin B.toList.length :=
      (Fintype.equivFin ι).trans (finCongr (by simpa using h.symm))
    (Finset.univ : Finset C).val.map fun c : C ↦
      (Finset.univ : Finset ι).val.map fun i : ι ↦ (B.toList.get (e i), M i c)
  else 0

/-- Propositional equality unfolding `Multiset.sdfComposeBlock`. -/
lemma sdfComposeBlock_def
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) (B : Multiset G) :
    sdfComposeBlock M B =
      if h : B.card = Fintype.card ι then
        let e : ι ≃ Fin B.toList.length :=
          (Fintype.equivFin ι).trans (finCongr (by simpa using h.symm))
        (Finset.univ : Finset C).val.map fun c : C ↦
          (Finset.univ : Finset ι).val.map fun i : ι ↦ (B.toList.get (e i), M i c)
      else 0 := by rfl

private lemma exists_sdfComposeBlock_eq
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) {B : Multiset G}
    (hcard : B.card = Fintype.card ι) :
    ∃ b : ι → G, (Finset.univ : Finset ι).val.map b = B ∧
      sdfComposeBlock M B = (Finset.univ : Finset C).val.map fun c : C ↦
        (Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c) := by
  classical
  let e : ι ≃ Fin B.toList.length :=
    (Fintype.equivFin ι).trans (finCongr (by simpa using hcard.symm))
  refine ⟨fun i ↦ B.toList.get (e i), ?_, ?_⟩
  · have hmap : (Finset.univ : Finset ι).val.map e =
        (Finset.univ : Finset (Fin B.toList.length)).val := by
      rw [← Finset.image_val_of_injOn e.injective.injOn,
        Finset.image_univ_of_surjective e.surjective]
    have hcomp : (fun i : ι ↦ B.toList.get (e i)) = B.toList.get ∘ e := rfl
    rw [hcomp, ← map_map, hmap, Fin.univ_val_map, List.ofFn_get, coe_toList]
  · rw [sdfComposeBlock_def]
    simp [hcard, e]

/-- When `B.card = Fintype.card ι`, `sdfComposeBlock M B` consists of `Fintype.card C` blocks. -/
theorem card_sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H) {B : Multiset G}
    (hcard : B.card = Fintype.card ι) :
    (sdfComposeBlock M B).card = Fintype.card C := by
  obtain ⟨_, _, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB]
  simp

/-- Composition `S ∘ M` of a strong difference family `S` in `G` with a difference matrix
`M : Matrix ι C H` over `H`, yielding a multiset of multisets in `G × H`. -/
noncomputable def sdfComposeDM
    {ι C : Type*} [Fintype ι] [Fintype C] (S : Multiset (Multiset G))
    (M : Matrix ι C H) : Multiset (Multiset (G × H)) :=
  S.bind (sdfComposeBlock M)

/-- Propositional equality unfolding `Multiset.sdfComposeDM`. -/
lemma sdfComposeDM_def
    {ι C : Type*} [Fintype ι] [Fintype C] (S : Multiset (Multiset G))
    (M : Matrix ι C H) :
    sdfComposeDM S M = S.bind (sdfComposeBlock M) := by rfl

/-- When every block `B ∈ S` has cardinality `Fintype.card ι`, `sdfComposeDM S M` has cardinality
`S.card * Fintype.card C`. -/
theorem card_sdfComposeDM
    {ι C : Type*} [Fintype ι] [Fintype C] {S : Multiset (Multiset G)}
    (M : Matrix ι C H) (hS : ∀ B ∈ S, B.card = Fintype.card ι) :
    (sdfComposeDM S M).card = S.card * Fintype.card C := by
  rw [sdfComposeDM_def, card_bind]
  have hmap : S.map (card ∘ sdfComposeBlock M) = S.map (fun _ ↦ Fintype.card C) :=
    map_congr rfl fun B hB ↦ card_sdfComposeBlock M (hS B hB)
  rw [hmap, map_const', sum_replicate, smul_eq_mul]

private lemma sdfComposeTupleBlock_bind_diffMultiset [AddCommGroup G] [AddCommGroup H]
    [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C] (b : ι → G)
    {M : Matrix ι C H} {μ : ℕ} (hM : Mᵀ.IsDifferenceMatrix μ) :
    ((Finset.univ : Finset C).val.map fun c : C ↦
      (Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).bind diffMultiset =
        μ • (((Finset.univ : Finset ι).val.map b).diffMultiset ×ˢ
          (Finset.univ : Finset H).val) := by
  classical
  set UC : Multiset C := (Finset.univ : Finset C).val
  set Uι : Multiset ι := (Finset.univ : Finset ι).val
  set Oι : Multiset (ι × ι) := (Finset.univ : Finset ι).offDiag.val
  set UH : Multiset H := (Finset.univ : Finset H).val
  rw [bind_map]
  have hstep1 : (UC.bind fun c : C ↦ (Uι.map fun i : ι ↦ (b i, M i c)).diffMultiset) =
      UC.bind fun c : C ↦ Oι.map fun p : ι × ι ↦ (b p.1 - b p.2, M p.1 c - M p.2 c) := by
    refine bind_congr fun c _ ↦ ?_
    rw [diffMultiset_map_univ]
    rfl
  rw [hstep1, bind_map_comm]
  have hstep2 : (Oι.bind fun p : ι × ι ↦ UC.map fun c : C ↦
        (b p.1 - b p.2, M p.1 c - M p.2 c)) =
      Oι.bind fun p : ι × ι ↦ μ • (({b p.1 - b p.2} : Multiset G) ×ˢ UH) := by
    refine bind_congr fun p hp ↦ ?_
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hprod_eq : (UC.map fun c : C ↦ (b p.1 - b p.2, M p.1 c - M p.2 c)) =
        ({b p.1 - b p.2} : Multiset G) ×ˢ (UC.map fun c : C ↦ Mᵀ c p.1 - Mᵀ c p.2) := by
      rw [singleton_sprod, map_map]
      rfl
    rw [hprod_eq, hM.map_sub_eq_nsmul hpne, product_nsmul]
  rw [hstep2, bind_nsmul_right, diffMultiset_map_univ]
  congr 1
  have hmap_sprod : ∀ (s : Multiset (ι × ι)) (f : ι × ι → G),
      (s.bind fun p ↦ ({f p} : Multiset G) ×ˢ UH) = (s.map f) ×ˢ UH := by
    intro s f
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih => rw [cons_bind, ih, map_cons, ← singleton_add, add_product, singleton_sprod]
  exact hmap_sprod Oι (fun p ↦ b p.1 - b p.2)

/-- The bind of `diffMultiset` over `sdfComposeBlock M B` (for `Mᵀ.IsDifferenceMatrix μ`) is
independent of the choice of tuple enumeration of `B` and equals
`μ • (B.diffMultiset ×ˢ univ.val)`. -/
theorem sdfComposeBlock_bind_diffMultiset_of_isDifferenceMatrix [AddCommGroup G] [AddCommGroup H]
    [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C] {M : Matrix ι C H} {μ : ℕ}
    (hM : Mᵀ.IsDifferenceMatrix μ) {B : Multiset G} (hcard : B.card = Fintype.card ι) :
    (sdfComposeBlock M B).bind diffMultiset =
      μ • (B.diffMultiset ×ˢ (Finset.univ : Finset H).val) := by
  obtain ⟨b, hb, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, sdfComposeTupleBlock_bind_diffMultiset b hM, hb]

/-- The bind of `diffMultiset` over `sdfComposeBlock M B` is independent of the choice of tuple
enumeration of `B` and equals `μ • (B.diffMultiset ×ˢ univ.val)`. -/
theorem sdfComposeBlock_bind_diffMultiset [AddCommGroup G] [AddCommGroup H] [Fintype H]
    {ι C : Type*} [Fintype ι] [Fintype C] {M : Matrix ι C H} {μ : ℕ} (hM : M.IsDiffMatrix μ)
    {B : Multiset G} (hcard : B.card = Fintype.card ι) :
    (sdfComposeBlock M B).bind diffMultiset =
      μ • (B.diffMultiset ×ˢ (Finset.univ : Finset H).val) := by
  by_cases hι : Nontrivial ι
  · exact sdfComposeBlock_bind_diffMultiset_of_isDifferenceMatrix
      hM.transpose_isDifferenceMatrix hcard
  · have hsub : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hι
    have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hB0 : B.diffMultiset = 0 := diffMultiset_eq_zero_of_card_le_one (hcard.le.trans hle)
    obtain ⟨b, _, hB⟩ := exists_sdfComposeBlock_eq M hcard
    have hbind0 : (sdfComposeBlock M B).bind diffMultiset = 0 := by
      have hzero : ∀ c : C,
          ((Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).diffMultiset = 0 :=
        fun c ↦ diffMultiset_eq_zero_of_card_le_one (by simpa using hle)
      rw [hB, bind_map]
      simp [hzero]
    rw [hbind0, hB0, zero_product, smul_zero]

/-- Every block in `sdfComposeBlock M B` has cardinality `Fintype.card ι` when
`B.card = Fintype.card ι`. -/
lemma card_mem_sdfComposeBlock
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H)
    {B : Multiset G} (hcard : B.card = Fintype.card ι)
    {D : Multiset (G × H)} (hD : D ∈ sdfComposeBlock M B) :
    D.card = Fintype.card ι := by
  obtain ⟨b, _, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, mem_map] at hD
  rcases hD with ⟨c, _, rfl⟩
  simp

/-- Every block in `sdfComposeBlock M B` sums to `(B.sum, 0)` when `B.card = Fintype.card ι` and
every column of `M` sums to `0`. -/
lemma sum_mem_sdfComposeBlock [AddCommGroup G] [AddCommGroup H]
    {ι C : Type*} [Fintype ι] [Fintype C] (M : Matrix ι C H)
    (hcol : ∀ c : C, ∑ i : ι, M i c = 0) {B : Multiset G} (hcard : B.card = Fintype.card ι)
    {D : Multiset (G × H)} (hD : D ∈ sdfComposeBlock M B) :
    D.sum = (B.sum, 0) := by
  obtain ⟨b, hb, hB⟩ := exists_sdfComposeBlock_eq M hcard
  rw [hB, mem_map] at hD
  rcases hD with ⟨c, _, rfl⟩
  have hfst : (((Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).map Prod.fst).sum =
      B.sum := by
    rw [map_map]
    exact congrArg Multiset.sum hb
  have hsnd : (((Finset.univ : Finset ι).val.map fun i : ι ↦ (b i, M i c)).map Prod.snd).sum =
      0 := by
    rw [map_map]
    exact hcol c
  ext
  · simpa [Prod.fst_sum] using hfst
  · simpa [Prod.snd_sum] using hsnd

/-- Composing a `(G, Fintype.card ι, l)`-strong difference family `S` with a matrix
`M : Matrix ι C H` whose transpose is a difference matrix of index `μ` (`0 < μ`) produces a
`(G × H, Fintype.card ι, l * μ)`-strong difference family. -/
theorem isStrongDiffFamily_sdfComposeDM_of_isDifferenceMatrix [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsStrongDiffFamily (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : Mᵀ.IsDifferenceMatrix μ) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsStrongDiffFamily (Fintype.card ι) (l * μ) := by
  rw [isStrongDiffFamily_iff]
  refine ⟨Nat.mul_pos hS.pos hμ, fun D hD ↦ ?_, ?_⟩
  · rw [sdfComposeDM_def, mem_bind] at hD
    rcases hD with ⟨B, hBS, hDB⟩
    exact card_mem_sdfComposeBlock M (hS.card_mem hBS) hDB
  · rw [sdfComposeDM_def, bind_assoc]
    have hcongr : (S.bind fun B ↦ (sdfComposeBlock M B).bind diffMultiset) =
        S.bind fun B ↦ μ • (B.diffMultiset ×ˢ (Finset.univ : Finset H).val) :=
      bind_congr fun B hBS ↦
        sdfComposeBlock_bind_diffMultiset_of_isDifferenceMatrix hM (hS.card_mem hBS)
    have hprod_bind : ∀ T : Multiset (Multiset G),
        (T.bind fun B ↦ B.diffMultiset ×ˢ (Finset.univ : Finset H).val) =
          (T.bind diffMultiset) ×ˢ (Finset.univ : Finset H).val := by
      intro T
      induction T using Multiset.induction_on with
      | empty => simp
      | cons B T ih => simp [cons_bind, add_product, ih]
    rw [hcongr, bind_nsmul_right, hprod_bind S, hS.bind_diffMultiset_eq, nsmul_product,
      ← mul_smul, Nat.mul_comm μ l, ← Finset.univ_product_univ, Finset.product_val]

/-- Composing a `(G, Fintype.card ι, l)`-strong difference family `S` with an `(H, ι, μ)`
difference matrix `M` (`0 < μ`) produces a `(G × H, Fintype.card ι, l * μ)`-strong difference
family. -/
theorem isStrongDiffFamily_sdfComposeDM [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsStrongDiffFamily (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : M.IsDiffMatrix μ) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsStrongDiffFamily (Fintype.card ι) (l * μ) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hS.two_le_k
  exact isStrongDiffFamily_sdfComposeDM_of_isDifferenceMatrix
    hS hM.transpose_isDifferenceMatrix hμ

/-- Composing an additive `(G, Fintype.card ι, l)`-strong difference family `S` with a
zero-column-sum matrix `M : Matrix ι C H` whose transpose is a difference matrix of index `μ`
(`0 < μ`) produces an additive `(G × H, Fintype.card ι, l * μ)`-strong difference family. -/
theorem isAdditiveSDF_sdfComposeDM_of_isDifferenceMatrix [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsAdditiveSDF (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : Mᵀ.IsDifferenceMatrix μ)
    (hcol : ∀ c : C, ∑ i : ι, M i c = 0) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsAdditiveSDF (Fintype.card ι) (l * μ) := by
  rw [isAdditiveSDF_iff]
  refine ⟨isStrongDiffFamily_sdfComposeDM_of_isDifferenceMatrix hS.isStrongDiffFamily hM hμ,
    fun D hD ↦ ?_⟩
  rw [sdfComposeDM_def, mem_bind] at hD
  rcases hD with ⟨B, hBS, hDB⟩
  rw [sum_mem_sdfComposeBlock M hcol (hS.isStrongDiffFamily.card_mem hBS) hDB,
    hS.sum_eq_zero hBS]
  rfl

/-- Composing an additive `(G, Fintype.card ι, l)`-strong difference family `S` with an additive
`(H, ι, μ)`-difference matrix `M` (`0 < μ`) produces an additive
`(G × H, Fintype.card ι, l * μ)` strong difference family. -/
theorem isAdditiveSDF_sdfComposeDM [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {ι C : Type*} [Fintype ι] [Fintype C]
    {S : Multiset (Multiset G)} {l : ℕ} (hS : S.IsAdditiveSDF (Fintype.card ι) l)
    {M : Matrix ι C H} {μ : ℕ} (hM : M.IsAdditiveDiffMatrix μ) (hμ : 0 < μ) :
    (sdfComposeDM S M).IsAdditiveSDF (Fintype.card ι) (l * μ) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hS.isStrongDiffFamily.two_le_k
  exact isAdditiveSDF_sdfComposeDM_of_isDifferenceMatrix
    hS hM.isDiffMatrix.transpose_isDifferenceMatrix hM.col_sum_eq_zero hμ

/-- Concrete composition witness: composing `zmodFiveSDF` with `Matrix.zeroSumTuplesDM (ZMod 2) 5`
produces an additive `(ZMod 5 × ZMod 2, 5, 32)`-strong difference family. -/
theorem isAdditiveSDF_sdfComposeDM_zmodFive_zmodTwo :
    IsAdditiveSDF (sdfComposeDM zmodFiveSDF (Matrix.zeroSumTuplesDM (ZMod 2) 5)) 5 32 := by
  have hM := Matrix.isDifferenceMatrix_transpose_zeroSumTuplesDM (H := ZMod 2) (k := 5) (by decide)
  rw [ZMod.card 2] at hM
  simpa using isAdditiveSDF_sdfComposeDM_of_isDifferenceMatrix
    isAdditiveSDF_zmodFiveSDF hM (fun v ↦ v.property) (by decide)

end SDFComposeDM

end Multiset
