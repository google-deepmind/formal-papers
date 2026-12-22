/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Uniqueness of the Ferrers Matrix and Partition Intersection Realizations

This module establishes the uniqueness of `{0, 1}`-valued matrices realizing conjugate line sums
and develops the set-composition / surjection interface for `Nat.Partition` connecting
`{0, 1}`-intersection pairs of surjections to conjugate partitions, dominance, and uniqueness:

1. **Ferrers matrix uniqueness (`namespace Matrix`)**:
   - `Matrix.eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple`: any `{0, 1}`-valued `m × n` matrix
     with column sums `c` and row sums `conjugateTuple m c` equals `ferrersMatrix m c`.
   - `Matrix.eq_ferrersMatrix_transpose_of_rowSum_colSum_conjugateTuple`: transpose-symmetric
     uniqueness when `A.rowSum = r` and `A.colSum = conjugateTuple n r`.
   - `Matrix.eq_of_isZeroOneValued_rowSum_colSum_conjugate`: general uniqueness on arbitrary finite
     index types `[Fintype α] [Fintype β]` whenever the line sums are conjugate under some
     reindexing.
2. **Surjection partitions and `{0, 1}`-intersections (`namespace Nat.Partition`)**:
   - `Nat.Partition.ofSurjection`: the partition of `Fintype.card V` induced by the fiber
     cardinalities of a surjection `f : V → X`, with invariance under domain/codomain equivalences.
   - `Nat.Partition.exists_zeroOne_surjection_of_partition` and
     `Nat.Partition.exists_zeroOne_surjection_conjugate`: existence of `{0, 1}`-intersecting
     surjections realizing a partition and its conjugate.
   - `Nat.Partition.dominates_of_zeroOne_surjections` and
     `Nat.Partition.lex_le_of_zeroOne_surjections`: the easy Gale--Ryser dominance and
     lexicographic comparison for `{0, 1}`-intersecting surjections.
   - `Nat.Partition.card_inter_eq_of_zeroOne_conjugate` and
     `Nat.Partition.exists_perm_fix_map_of_zeroOne_conjugate`: intersection-cardinality uniqueness
     and fiber-preserving permutation conjugacy for `{0, 1}`-intersecting conjugate surjections.
3. **Concrete `[Nontrivial]` witnesses**: positive uniqueness witness and sharp non-uniqueness
   witness on `Fin 2 × Fin 2`.

## Main declarations

* `Matrix.eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple`,
  `Matrix.eq_ferrersMatrix_transpose_of_rowSum_colSum_conjugateTuple`,
  `Matrix.eq_of_isZeroOneValued_rowSum_colSum_conjugate`
* `Matrix.existsUnique_isZeroOneValued_fin2_conjugate`,
  `Matrix.exists_two_isZeroOneValued_fin2_ne_conjugate`
* `Nat.Partition.ofSurjection`, `Nat.Partition.ofSurjection_def`,
  `Nat.Partition.parts_ofSurjection`, `Nat.Partition.card_parts_ofSurjection`,
  `Nat.Partition.parts_ofSurjection_comp_equiv_left`, `Nat.Partition.ofSurjection_comp_perm`,
  `Nat.Partition.ofSurjection_comp_equiv_right`
* `Nat.Partition.exists_zeroOne_surjection_of_partition`,
  `Nat.Partition.exists_zeroOne_surjection_conjugate`,
  `Nat.Partition.dominates_of_zeroOne_surjections`,
  `Nat.Partition.lex_le_of_zeroOne_surjections`,
  `Nat.Partition.card_inter_eq_of_zeroOne_conjugate`,
  `Nat.Partition.exists_perm_fix_map_of_zeroOne_conjugate`

## References

* Fabio Scarabotti, *Representation theory of the group of automorphisms of a finite rooted
  tree*, arXiv:2405.15391 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Uniqueness of the Ferrers matrix for conjugate line sums -/

section FerrersUniqueness

private lemma card_filter_fin_lt_eq {m k : ℕ} (hk : k ≤ m) :
    (univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  have hbij : (univ.filter fun i : Fin m ↦ i.val < k) = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

/-- **Uniqueness of the Ferrers matrix**: any `{0, 1}`-valued `m × n` matrix whose row sums equal
the conjugate tuple of its column sums `c` must equal `ferrersMatrix m c`. Notice `c` need not be
sorted, and `∀ j, c j ≤ m` is implied automatically by `{0, 1}`-valuedness. -/
theorem eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple {m n : ℕ} {c : Fin n → ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (hrow : A.rowSum = conjugateTuple m c) (hcol : A.colSum = c) :
    A = ferrersMatrix m c := by
  have hpref : ∀ (k : ℕ), k ≤ m → ∀ j : Fin n,
      (∑ i : Fin m with i.val < k, A i j) = min k (c j) := by
    intro k hk
    have hle : ∀ j ∈ (univ : Finset (Fin n)),
        (∑ i : Fin m with i.val < k, A i j) ≤ min k (c j) := by
      intro j _
      refine le_min ?_ ?_
      · calc ∑ i : Fin m with i.val < k, A i j
            ≤ ∑ _i : Fin m with _i.val < k, 1 :=
              sum_le_sum fun i _ ↦ (isZeroOneValued_nat_iff_le_one A).mp hA i j
          _ = k := by simp [card_filter_fin_lt_eq hk]
      · rw [← hcol, colSum_apply]
        exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hsum_eq : ∑ j : Fin n, (∑ i : Fin m with i.val < k, A i j) =
        ∑ j : Fin n, min k (c j) := by
      rw [Finset.sum_comm]
      have hlhs : ∑ i : Fin m with i.val < k, ∑ j : Fin n, A i j =
          TauCeti.prefixSum k (conjugateTuple m c) := by
        rw [TauCeti.prefixSum_def, ← hrow]; rfl
      rw [hlhs, prefixSum_conjugateTuple_eq_sum_min c hk]
    intro j
    exact (sum_eq_sum_iff_of_le hle).mp hsum_eq j (mem_univ j)
  ext i j
  have h0 := hpref i.val (Nat.le_of_lt i.isLt) j
  have h1 := hpref (i.val + 1) i.isLt j
  have hinsert : (univ.filter fun t : Fin m ↦ t.val < i.val + 1) =
      insert i (univ.filter fun t : Fin m ↦ t.val < i.val) := by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [hinsert, sum_insert (by simp), h0] at h1
  rw [ferrersMatrix_apply]
  split_ifs with hlt <;> omega

/-- **Transpose-symmetric Ferrers uniqueness**: any `{0, 1}`-valued `m × n` matrix whose column
sums equal the conjugate tuple of its row sums `r` must equal `(ferrersMatrix n r)ᵀ`. -/
theorem eq_ferrersMatrix_transpose_of_rowSum_colSum_conjugateTuple {m n : ℕ} {r : Fin m → ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} (hA : A.IsZeroOneValued)
    (hrow : A.rowSum = r) (hcol : A.colSum = conjugateTuple n r) :
    A = (ferrersMatrix n r)ᵀ := by
  have hAT : Aᵀ.IsZeroOneValued := fun i j ↦ hA j i
  have h := eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple hAT
    (by simpa only [rowSum_transpose] using hcol)
    (by simpa only [colSum_transpose] using hrow)
  simpa only [transpose_transpose] using congrArg transpose h

/-- **General unsorted Ferrers uniqueness**: two `{0, 1}`-valued matrices `A, B : Matrix α β ℕ` on
arbitrary finite index types with the same row and column sums are equal whenever their line sums
are conjugate after some reindexing `Fin m ≃ α` and `Fin n ≃ β`. -/
theorem eq_of_isZeroOneValued_rowSum_colSum_conjugate {α β : Type*} [Fintype α] [Fintype β]
    {A B : Matrix α β ℕ} (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued)
    (hrow : A.rowSum = B.rowSum) (hcol : A.colSum = B.colSum)
    (hconj : ∃ (m n : ℕ) (eα : Fin m ≃ α) (eβ : Fin n ≃ β),
      (A.submatrix eα eβ).rowSum = conjugateTuple m (A.submatrix eα eβ).colSum) :
    A = B := by
  obtain ⟨m, n, eα, eβ, h⟩ := hconj
  set A' := A.submatrix eα eβ
  set B' := B.submatrix eα eβ
  have hrow' : B'.rowSum = A'.rowSum := by ext i; simp only [A', B', rowSum_submatrix_equiv, hrow]
  have hcol' : B'.colSum = A'.colSum := by ext j; simp only [A', B', colSum_submatrix_equiv, hcol]
  have hAB' : A' = B' :=
    (eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple (hA.submatrix eα eβ) h rfl).trans
      (eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple (hB.submatrix eα eβ)
        (hrow'.trans h) hcol').symm
  ext a b
  simpa only [A', B', submatrix_apply, Equiv.apply_symm_apply] using
    congr_fun (congr_fun hAB' (eα.symm a)) (eβ.symm b)

end FerrersUniqueness

/-! ### 2. Concrete uniqueness and non-uniqueness witnesses -/

section Witnesses

/-- Positive uniqueness witness on `Fin 2 × Fin 2`: for `c = ![2, 1]`, its conjugate tuple is
`![2, 1]` and `ferrersMatrix 2 c` is the unique `{0, 1}`-valued matrix with row and column sums
`![2, 1]`. -/
theorem existsUnique_isZeroOneValued_fin2_conjugate :
    let c : Fin 2 → ℕ := ![2, 1]
    conjugateTuple 2 c = ![2, 1] ∧
      ∃! A : Matrix (Fin 2) (Fin 2) ℕ,
        A.IsZeroOneValued ∧ A.rowSum = ![2, 1] ∧ A.colSum = c := by
  dsimp only
  have hconj : conjugateTuple 2 (![2, 1] : Fin 2 → ℕ) = ![2, 1] := by
    ext i; fin_cases i <;> (rw [conjugateTuple_apply, Finset.card_filter, Fin.sum_univ_two]; simp)
  refine ⟨hconj, ferrersMatrix 2 ![2, 1], ⟨isZeroOneValued_ferrersMatrix 2 _, ?_, ?_⟩, ?_⟩
  · rw [rowSum_ferrersMatrix, hconj]
  · exact colSum_ferrersMatrix fun j ↦ by fin_cases j <;> simp
  · rintro A ⟨hA, hrow, hcol⟩
    exact eq_ferrersMatrix_of_rowSum_colSum_conjugateTuple hA (hrow.trans hconj.symm) hcol

/-- Sharp non-uniqueness witness on `Fin 2 × Fin 2`: for `r = ![1, 1]`, we have
`r ≠ conjugateTuple 2 r`, and two distinct `{0, 1}`-valued matrices realize row and column sums
`r`. -/
theorem exists_two_isZeroOneValued_fin2_ne_conjugate :
    let r : Fin 2 → ℕ := ![1, 1]
    r ≠ conjugateTuple 2 r ∧
      ∃ A B : Matrix (Fin 2) (Fin 2) ℕ,
        A ≠ B ∧
          A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = r ∧
          B.IsZeroOneValued ∧ B.rowSum = r ∧ B.colSum = r := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  refine ⟨?_, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    rw [conjugateTuple_apply, Finset.card_filter, Fin.sum_univ_two] at h0
    simp at h0
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [A, B] at h00
  · intro i j; simp only [A, of_apply]; split_ifs <;> simp
  · ext i; fin_cases i <;> simp [A, rowSum_apply]
  · ext j; fin_cases j <;> simp [A, colSum_apply]
  · intro i j; simp only [B, of_apply]; split_ifs <;> simp
  · ext i; fin_cases i <;> simp [B, rowSum_apply]
  · ext j; fin_cases j <;> simp [B, colSum_apply]

end Witnesses

end Matrix

/-! ### 3. Surjection interface for `Nat.Partition` and conjugate uniqueness -/

namespace Nat.Partition

section OfSurjection

private lemma univ_val_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Finset.univ : Finset β).val = Finset.univ.val.map e := by
  have hmap : (Finset.univ : Finset α).map e.toEmbedding = Finset.univ := by
    ext b
    simp only [mem_map, mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨e.symm b, Equiv.apply_symm_apply e b⟩
  rw [← hmap]; rfl

/-- The partition of `Fintype.card V` induced by a surjection `f : V → X`, whose parts are the
cardinalities of the nonempty fibers `{v : V // f v = x}` as `x` ranges over `X`. -/
noncomputable def ofSurjection {V X : Type*} [Fintype V] [Fintype X]
    (f : V → X) (hf : Function.Surjective f) : (Fintype.card V).Partition where
  parts := Finset.univ.val.map fun x ↦ Nat.card {v : V // f v = x}
  parts_pos := by
    classical
    intro k hk
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hk
    obtain ⟨v, hv⟩ := hf x
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  parts_sum := by
    classical
    have hsum : (Finset.univ.val.map fun x : X ↦ Nat.card {v : V // f v = x}).sum =
        ∑ x : X, Fintype.card {v : V // f v = x} := by
      simp only [Nat.card_eq_fintype_card]; rfl
    rw [hsum, ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

lemma ofSurjection_def {V X : Type*} [Fintype V] [Fintype X]
    (f : V → X) (hf : Function.Surjective f) :
    (ofSurjection f hf).parts = Finset.univ.val.map fun x ↦ Nat.card {v : V // f v = x} :=
  rfl

/-- With decidable equality on the codomain, the parts of `ofSurjection f hf` are given by the
`Fintype.card` fiber cardinalities. -/
@[simp]
lemma parts_ofSurjection {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    (f : V → X) (hf : Function.Surjective f) :
    (ofSurjection f hf).parts = Finset.univ.val.map fun x ↦ Fintype.card {v : V // f v = x} := by
  rw [ofSurjection_def]
  congr 1; ext x
  exact Nat.card_eq_fintype_card

/-- The number of parts of `ofSurjection f hf` equals `Fintype.card X`. -/
@[simp, grind =]
lemma card_parts_ofSurjection {V X : Type*} [Fintype V] [Fintype X]
    (f : V → X) (hf : Function.Surjective f) :
    (ofSurjection f hf).parts.card = Fintype.card X := by
  rw [ofSurjection_def, Multiset.card_map]; rfl

/-- Precomposing a surjection with an equivalence `V' ≃ V` preserves the multiset of parts. -/
theorem parts_ofSurjection_comp_equiv_left {V V' X : Type*} [Fintype V] [Fintype V'] [Fintype X]
    (f : V → X) (hf : Function.Surjective f) (e : V' ≃ V) :
    (ofSurjection (f ∘ e) (hf.comp e.surjective)).parts = (ofSurjection f hf).parts := by
  rw [ofSurjection_def, ofSurjection_def]
  congr 1; ext x
  exact Nat.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)

/-- Precomposing a surjection with a permutation of its domain leaves `ofSurjection` unchanged. -/
theorem ofSurjection_comp_perm {V X : Type*} [Fintype V] [Fintype X]
    (f : V → X) (hf : Function.Surjective f) (π : Equiv.Perm V) :
    ofSurjection (f ∘ π) (hf.comp π.surjective) = ofSurjection f hf :=
  Nat.Partition.ext (parts_ofSurjection_comp_equiv_left f hf π)

/-- Postcomposing a surjection with an equivalence `X ≃ X'` leaves `ofSurjection` unchanged. -/
theorem ofSurjection_comp_equiv_right {V X X' : Type*} [Fintype V] [Fintype X] [Fintype X']
    (f : V → X) (hf : Function.Surjective f) (e : X ≃ X') :
    ofSurjection (e ∘ f) (e.surjective.comp hf) = ofSurjection f hf := by
  refine Nat.Partition.ext ?_
  rw [ofSurjection_def, ofSurjection_def, univ_val_map_equiv e, Multiset.map_map]
  congr 1; ext x
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ e.injective.eq_iff)

end OfSurjection

/-! ### 4. Internal bridge lemmas between surjections, sorted lists, and `Matrix.conjugateTuple` -/

section BridgeHelpers

private lemma exists_perm_comp_eq_of_card_fiber_eq {V W : Type*} [Fintype V] [DecidableEq W]
    {f g : V → W}
    (h : ∀ w, Fintype.card {v : V // f v = w} = Fintype.card {v : V // g v = w}) :
    ∃ π : Equiv.Perm V, g ∘ π = f := by
  let e (w : W) : {v : V // f v = w} ≃ {v : V // g v = w} := Fintype.equivOfCardEq (h w)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  ext v
  exact (e (f v) ⟨v, rfl⟩).property

private lemma sum_card_inter_right {V X Y : Type*} [Fintype V] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : V → X) (g : V → Y) (x : X) :
    ∑ y : Y, Fintype.card {v : V // f v = x ∧ g v = y} = Fintype.card {v : V // f v = x} := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun ⟨_, ⟨v, hv, _⟩⟩ ↦ ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨g v, ⟨v, hv, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, hvy⟩⟩ ↦ by subst hvy; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma sum_card_inter_left {V X Y : Type*} [Fintype V] [Fintype X]
    [DecidableEq X] [DecidableEq Y] (f : V → X) (g : V → Y) (y : Y) :
    ∑ x : X, Fintype.card {v : V // f v = x ∧ g v = y} = Fintype.card {v : V // g v = y} :=
  (sum_congr rfl fun _ _ ↦ Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ and_comm)).trans (sum_card_inter_right g f y)

private lemma multiset_map_univ_fin {m : ℕ} (f : Fin m → ℕ) :
    Finset.univ.val.map f = (List.ofFn f : Multiset ℕ) := by
  have hfin : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := rfl
  rw [hfin, Multiset.map_coe]
  congr 1
  apply List.ext_getElem <;> simp

private lemma sort_multiset_map_antitone {m : ℕ} {f : Fin m → ℕ} (hf : Antitone f) :
    (Finset.univ.val.map f).sort (· ≥ ·) = List.ofFn f := by
  have hpair : (List.ofFn f).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hf (le_of_lt hij)
  have hperm : ((Finset.univ.val.map f).sort (· ≥ ·)).Perm (List.ofFn f) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, multiset_map_univ_fin])
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ (· ≥ ·)) hpair

private lemma list_sum_take_succ (l : List ℕ) (k : ℕ) :
    (l.take (k + 1)).sum = (l.take k).sum + l.getD k 0 := by
  by_cases hk : k < l.length
  · rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton,
      List.getD_eq_getElem _ _ hk]
  · have hle : l.length ≤ k := Nat.le_of_not_lt hk
    rw [List.take_of_length_le (Nat.le_succ_of_le hle), List.take_of_length_le hle,
      List.getD_eq_default _ _ hle, add_zero]

private lemma prefixSum_getD_eq_sum_take (l : List ℕ) {m k : ℕ} (hk : k ≤ m) :
    TauCeti.prefixSum k (fun i : Fin m ↦ l.getD i.val 0) = (l.take k).sum := by
  induction k with
  | zero => simp [TauCeti.prefixSum_def]
  | succ k ih =>
    have hinsert : (univ.filter fun i : Fin m ↦ i.val < k + 1) =
        insert ⟨k, hk⟩ (univ.filter fun i : Fin m ↦ i.val < k) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [TauCeti.prefixSum_def, hinsert, sum_insert (by simp), ← TauCeti.prefixSum_def,
      ih (Nat.le_of_lt hk), list_sum_take_succ, add_comm]

private lemma conjugateTuple_eq_getD_sort_conjugate {N m n : ℕ} {ν : N.Partition}
    {c : Fin n → ℕ} (hc : Finset.univ.val.map c = ν.parts) (i : Fin m) :
    Matrix.conjugateTuple m c i = (ν.conjugate.parts.sort (· ≥ ·)).getD i.val 0 := by
  rw [Matrix.conjugateTuple_apply]
  have hfilt : (univ.filter fun j : Fin n ↦ i.val < c j).card =
      (ν.parts.filter (i.val < ·)).card := by
    rw [← hc, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hfilt, ← YoungDiagram.colLen_ofPartition, ← YoungDiagram.rowLen_transpose,
    ← YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_ofPartition]

private lemma map_fiberCard_equiv {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    {m : ℕ} (f : V → X) (hf : Function.Surjective f) (eX : Fin m ≃ X) :
    Finset.univ.val.map (fun i : Fin m ↦ Fintype.card {v : V // f v = eX i}) =
      (ofSurjection f hf).parts := by
  rw [parts_ofSurjection, univ_val_map_equiv eX, Multiset.map_map]; rfl

private lemma mem_parts_le_card_parts_conjugate {N : ℕ} (μ : N.Partition) {p : ℕ}
    (hp : p ∈ μ.parts) : p ≤ μ.conjugate.parts.card := by
  have hcard : μ.conjugate.parts.card = (YoungDiagram.ofPartition μ).rowLen 0 := by
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose]
  rw [hcard]
  have hp_pos : 0 < p := μ.parts_pos hp
  have hcol_pos : 0 < (YoungDiagram.ofPartition μ).colLen (p - 1) := by
    rw [YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem]
    exact ⟨p, Multiset.mem_filter.mpr ⟨hp, by omega⟩⟩
  have hlt : p - 1 < (YoungDiagram.ofPartition μ).rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol_pos)
  omega

end BridgeHelpers

/-! ### 5. Existence, Gale--Ryser dominance, and uniqueness for surjection partitions -/

section SurjectionTheorems

/-- **Existence of a `{0, 1}`-intersecting conjugate surjection**: for any surjection `f : V → X`
with partition `μ = ofSurjection f hf`, there exists a surjection
`g : V → Fin μ.conjugate.parts.card` with partition `μ.conjugate` such that every fiber
intersection `{v // f v = x ∧ g v = y}` has cardinality at most `1`. -/
theorem exists_zeroOne_surjection_of_partition {V X : Type*} [Fintype V] [Fintype X]
    [DecidableEq X] {f : V → X} (hf : Function.Surjective f) :
    ∃ (g : V → Fin (ofSurjection f hf).conjugate.parts.card) (hg : Function.Surjective g),
      ofSurjection g hg = (ofSurjection f hf).conjugate ∧
      ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} ≤ 1 := by
  set μ := ofSurjection f hf
  have hle (x : X) : Fintype.card {v : V // f v = x} ≤ μ.conjugate.parts.card :=
    mem_parts_le_card_parts_conjugate μ
      (by rw [parts_ofSurjection]; exact Multiset.mem_map.mpr ⟨x, mem_univ x, rfl⟩)
  let e (x : X) : {v : V // f v = x} ≃ Fin (Fintype.card {v : V // f v = x}) :=
    Fintype.equivFin _
  let g : V → Fin μ.conjugate.parts.card :=
    fun v ↦ Fin.castLE (hle (f v)) (e (f v) ⟨v, rfl⟩)
  have hfib_card : ∀ y : Fin μ.conjugate.parts.card,
      Fintype.card {v : V // g v = y} = (YoungDiagram.ofPartition μ.conjugate).rowLen y.val := by
    intro y
    have hbij : {v : V // g v = y} ≃ {x : X // y.val < Fintype.card {w : V // f w = x}} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨f v, by
            have hval : (e (f v) ⟨v, rfl⟩).val = y.val := by simpa [g] using congrArg Fin.val hv
            exact hval ▸ (e (f v) ⟨v, rfl⟩).isLt⟩
        invFun := fun ⟨x, hx⟩ ↦
          let w := (e x).symm ⟨y.val, hx⟩
          ⟨w.val, by
            apply Fin.ext
            simp only [g, Fin.val_castLE]
            have hstep : ∀ {v : V} (hv : f v = x), (e (f v) ⟨v, rfl⟩).val = (e x ⟨v, hv⟩).val := by
              intro v hv; subst hv; rfl
            rw [hstep w.property]; simp [w]⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          apply Subtype.ext
          have hval : (e (f v) ⟨v, rfl⟩).val = y.val := by simpa [g] using congrArg Fin.val hv
          have hfin : (⟨y.val, hval ▸ (e (f v) ⟨v, rfl⟩).isLt⟩ :
              Fin (Fintype.card {w : V // f w = f v})) = e (f v) ⟨v, rfl⟩ := Fin.ext hval.symm
          change ((e (f v)).symm ⟨y.val, _⟩).val = v
          rw [hfin, Equiv.symm_apply_apply]
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext ((e x).symm ⟨y.val, hx⟩).property }
    rw [Fintype.card_congr hbij, Fintype.card_subtype]
    have hfilt : (univ.filter fun x : X ↦ y.val < Fintype.card {w : V // f w = x}).card =
        (μ.parts.filter (y.val < ·)).card := by
      rw [parts_ofSurjection, Multiset.filter_map, Multiset.card_map]; rfl
    rw [hfilt, ← YoungDiagram.colLen_ofPartition, ← YoungDiagram.rowLen_transpose,
      ← YoungDiagram.ofPartition_conjugate]
  have hg : Function.Surjective g := by
    intro y
    have hpos : 0 < Fintype.card {v : V // g v = y} := by
      rw [hfib_card y]
      have hy_lt : y.val < (YoungDiagram.ofPartition μ.conjugate).colLen 0 := by
        rw [YoungDiagram.colLen_zero_ofPartition]; exact y.isLt
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hy_lt)
    obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨v, hv⟩
  refine ⟨g, hg, ?_, ?_⟩
  · refine Nat.Partition.ext ?_
    rw [parts_ofSurjection]
    simp_rw [hfib_card]
    rw [multiset_map_univ_fin]
    have hofFn : List.ofFn (fun y : Fin μ.conjugate.parts.card ↦
        (YoungDiagram.ofPartition μ.conjugate).rowLen y.val) =
        (YoungDiagram.ofPartition μ.conjugate).rowLens := by
      apply List.ext_getElem
      · simp [YoungDiagram.length_rowLens]
      · intro i hi₁ hi₂; simp [YoungDiagram.rowLens]
    rw [hofFn, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  · intro x y
    refine Fintype.card_le_one_iff.mpr ?_
    rintro ⟨v₁, hv₁x, hv₁y⟩ ⟨v₂, hv₂x, hv₂y⟩
    apply Subtype.ext
    have hval : (e x ⟨v₁, hv₁x⟩).val = (e x ⟨v₂, hv₂x⟩).val := by
      have h1 : (e (f v₁) ⟨v₁, rfl⟩).val = y.val := by simpa [g] using congrArg Fin.val hv₁y
      have h2 : (e (f v₂) ⟨v₂, rfl⟩).val = y.val := by simpa [g] using congrArg Fin.val hv₂y
      have hc1 : (e (f v₁) ⟨v₁, rfl⟩).val = (e x ⟨v₁, hv₁x⟩).val := by subst hv₁x; rfl
      have hc2 : (e (f v₂) ⟨v₂, rfl⟩).val = (e x ⟨v₂, hv₂x⟩).val := by subst hv₂x; rfl
      omega
    exact Subtype.mk.inj ((e x).injective (Fin.ext hval))

/-- **Conjugate surjection realization**: if `f : V → X` and `g : V → Y` are surjections whose
induced partitions are conjugate (`ofSurjection g hg = (ofSurjection f hf).conjugate`), then there
exists a permutation `π : Equiv.Perm V` such that `f` and `g ∘ π` have `{0, 1}`-intersection. -/
theorem exists_zeroOne_surjection_conjugate {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : V → X} {g : V → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hconj : ofSurjection g hg = (ofSurjection f hf).conjugate) :
    ∃ π : Equiv.Perm V, ∀ x y, Fintype.card {v : V // f v = x ∧ g (π v) = y} ≤ 1 := by
  let k := (ofSurjection f hf).conjugate.parts.card
  obtain ⟨g₀, hg₀, hpart₀, h01₀⟩ := exists_zeroOne_surjection_of_partition hf
  have hkY : Fintype.card Y = k := by rw [← card_parts_ofSurjection g hg, hconj]
  let eY₀ : Fin k ≃ Y := (Fintype.equivFinOfCardEq hkY).symm
  let c₀ : Fin k → ℕ := fun z ↦ Fintype.card {v : V // g₀ v = z}
  let cY : Fin k → ℕ := fun j ↦ Fintype.card {v : V // g v = eY₀ j}
  let σ₀ : Equiv.Perm (Fin k) := Tuple.sortDesc c₀
  let σY : Equiv.Perm (Fin k) := Tuple.sortDesc cY
  have hsorted : c₀ ∘ σ₀ = cY ∘ σY := by
    have h1 : Finset.univ.val.map (c₀ ∘ σ₀) = (ofSurjection f hf).conjugate.parts := by
      rw [← hpart₀, parts_ofSurjection, ← Multiset.map_map, ← univ_val_map_equiv σ₀]
    have h2 : Finset.univ.val.map (cY ∘ σY) = (ofSurjection f hf).conjugate.parts := by
      rw [← hconj, ← map_fiberCard_equiv g hg eY₀, ← Multiset.map_map, ← univ_val_map_equiv σY]
    exact List.ofFn_injective (by
      rw [← sort_multiset_map_antitone (Tuple.antitone_sortDesc c₀),
        ← sort_multiset_map_antitone (Tuple.antitone_sortDesc cY), h1, h2])
  let e : Fin k ≃ Y := σ₀.symm.trans (σY.trans eY₀)
  have hfib : ∀ y : Y,
      Fintype.card {v : V // (e ∘ g₀) v = y} = Fintype.card {v : V // g v = y} := by
    intro y
    have h1 : Fintype.card {v : V // (e ∘ g₀) v = y} = c₀ (e.symm y) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by
        simp only [Function.comp_apply, ← e.eq_symm_apply])
    have h2 := congr_fun hsorted (σY.symm (eY₀.symm y))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
    rw [h1, show e.symm y = σ₀ (σY.symm (eY₀.symm y)) from rfl, h2]
    simp [cY]
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_card_fiber_eq hfib
  refine ⟨π, fun x y ↦ ?_⟩
  have heq : {v : V // f v = x ∧ g (π v) = y} ≃ {v : V // f v = x ∧ g₀ v = e.symm y} :=
    Equiv.subtypeEquivRight fun v ↦ by
      have hv : g (π v) = e (g₀ v) := congr_fun hπ v
      rw [hv, ← e.eq_symm_apply]
  rw [Fintype.card_congr heq]
  exact h01₀ x (e.symm y)

/-- **Easy Gale--Ryser dominance for `{0, 1}`-intersecting surjections**: if two surjections
`f : V → X` and `g : V → Y` have `{0, 1}`-intersection, then the conjugate of `ofSurjection g hg`
dominates `ofSurjection f hf`. -/
theorem dominates_of_zeroOne_surjections {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : V → X} {g : V → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h01 : ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} ≤ 1) :
    (ofSurjection g hg).conjugate.Dominates (ofSurjection f hf) := by
  set m := Fintype.card X
  set n := Fintype.card Y
  let eX₀ : Fin m ≃ X := (Fintype.equivFin X).symm
  let eY : Fin n ≃ Y := (Fintype.equivFin Y).symm
  let r₀ : Fin m → ℕ := fun i ↦ Fintype.card {v : V // f v = eX₀ i}
  let eX : Fin m ≃ X := (Tuple.sortDesc r₀).trans eX₀
  let A : Matrix (Fin m) (Fin n) ℕ :=
    Matrix.of fun i j ↦ Fintype.card {v : V // f v = eX i ∧ g v = eY j}
  have hA : A.IsZeroOneValued :=
    (Matrix.isZeroOneValued_nat_iff_le_one A).mpr fun i j ↦ h01 (eX i) (eY j)
  have hrow : A.rowSum = fun i ↦ Fintype.card {v : V // f v = eX i} := by
    ext i; rw [Matrix.rowSum_apply]
    simpa only [A, Matrix.of_apply] using
      (Equiv.sum_comp eY fun y ↦ Fintype.card {v : V // f v = eX i ∧ g v = y}).trans
        (sum_card_inter_right f g (eX i))
  have hcol : A.colSum = fun j ↦ Fintype.card {v : V // g v = eY j} := by
    ext j; rw [Matrix.colSum_apply]
    simpa only [A, Matrix.of_apply] using
      (Equiv.sum_comp eX fun x ↦ Fintype.card {v : V // f v = x ∧ g v = eY j}).trans
        (sum_card_inter_left f g (eY j))
  have hrow_anti : Antitone A.rowSum := by rw [hrow]; exact Tuple.antitone_sortDesc r₀
  have hrow_parts : Finset.univ.val.map A.rowSum = (ofSurjection f hf).parts := by
    rw [hrow]; exact map_fiberCard_equiv f hf eX
  have hcol_parts : Finset.univ.val.map A.colSum = (ofSurjection g hg).parts := by
    rw [hcol]; exact map_fiberCard_equiv g hg eY
  have hrow_sort : (ofSurjection f hf).parts.sort (· ≥ ·) = List.ofFn A.rowSum := by
    rw [← hrow_parts]; exact sort_multiset_map_antitone hrow_anti
  have hmaj : Matrix.NatMajorizedBy A.rowSum (Matrix.conjugateTuple m A.colSum) :=
    hA.natMajorizedBy_conjugateTuple
  rw [Matrix.natMajorizedBy_iff_of_antitone hrow_anti
    (Matrix.antitone_conjugateTuple m A.colSum)] at hmaj
  rw [Nat.Partition.dominates_iff]
  intro k
  by_cases hkm : k ≤ m
  · have hf_take : (((ofSurjection f hf).parts.sort (· ≥ ·)).take k).sum =
        TauCeti.prefixSum k A.rowSum := by
      rw [← prefixSum_getD_eq_sum_take _ hkm, hrow_sort]
      congr 1; ext i; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hg_take : (((ofSurjection g hg).conjugate.parts.sort (· ≥ ·)).take k).sum =
        TauCeti.prefixSum k (Matrix.conjugateTuple m A.colSum) := by
      rw [← prefixSum_getD_eq_sum_take _ hkm]
      congr 1; ext i; exact (conjugateTuple_eq_getD_sort_conjugate hcol_parts i).symm
    rw [hf_take, hg_take]; exact hmaj.1 k hkm
  · have hmk : m ≤ k := Nat.le_of_not_le hkm
    have hlen_f : ((ofSurjection f hf).parts.sort (· ≥ ·)).length ≤ k := by
      rw [Multiset.length_sort, card_parts_ofSurjection]; exact hmk
    have hlen_g : ((ofSurjection g hg).conjugate.parts.sort (· ≥ ·)).length ≤ k := by
      rw [Multiset.length_sort, ← YoungDiagram.colLen_zero_ofPartition,
        YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
      have hrow0 : (YoungDiagram.ofPartition (ofSurjection g hg)).rowLen 0 ≤ m := by
        by_contra hgt
        have hpos : 0 < (YoungDiagram.ofPartition (ofSurjection g hg)).colLen m :=
          YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hgt))
        rw [YoungDiagram.colLen_ofPartition, Multiset.card_pos_iff_exists_mem] at hpos
        obtain ⟨p, hp⟩ := hpos
        rw [Multiset.mem_filter, ← hcol_parts, Multiset.mem_map] at hp
        obtain ⟨⟨j, _, rfl⟩, hmj⟩ := hp
        have hjle : A.colSum j ≤ m := by simpa [m] using hA.colSum_le_card j
        omega
      exact hrow0.trans hmk
    rw [List.take_of_length_le hlen_f, List.take_of_length_le hlen_g,
      sum_sort_parts, sum_sort_parts]

open scoped TauCeti.PartitionLex in
/-- **Lexicographic comparison for `{0, 1}`-intersecting surjections**: if two surjections
`f : V → X` and `g : V → Y` have `{0, 1}`-intersection, then `ofSurjection f hf` is
lexicographically at most `(ofSurjection g hg).conjugate`. -/
theorem lex_le_of_zeroOne_surjections {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : V → X} {g : V → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h01 : ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} ≤ 1) :
    ofSurjection f hf ≤ (ofSurjection g hg).conjugate :=
  lex_le_of_dominates (dominates_of_zeroOne_surjections hf hg h01)

/-- **Intersection-cardinality uniqueness for conjugate surjections**: if `f : V → X` and
`g : V → Y` are surjections with `ofSurjection g hg = (ofSurjection f hf).conjugate`, and
`g' : V → Y` has the same fiber cardinalities as `g` with both `(f, g)` and `(f, g')` having
`{0, 1}`-intersection, then every fiber intersection `(f⁻¹(x) ∩ g⁻¹(y))` has the same cardinality
as `(f⁻¹(x) ∩ (g')⁻¹(y))`. -/
theorem card_inter_eq_of_zeroOne_conjugate {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : V → X} {g g' : V → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfib : ∀ y, Fintype.card {v : V // g v = y} = Fintype.card {v : V // g' v = y})
    (hconj : ofSurjection g hg = (ofSurjection f hf).conjugate)
    (h01 : ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} ≤ 1)
    (h01' : ∀ x y, Fintype.card {v : V // f v = x ∧ g' v = y} ≤ 1) :
    ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} =
      Fintype.card {v : V // f v = x ∧ g' v = y} := by
  let A : Matrix X Y ℕ := Matrix.of fun x y ↦ Fintype.card {v : V // f v = x ∧ g v = y}
  let B : Matrix X Y ℕ := Matrix.of fun x y ↦ Fintype.card {v : V // f v = x ∧ g' v = y}
  have hA : A.IsZeroOneValued := (Matrix.isZeroOneValued_nat_iff_le_one A).mpr h01
  have hB : B.IsZeroOneValued := (Matrix.isZeroOneValued_nat_iff_le_one B).mpr h01'
  have hArow : ∀ x, A.rowSum x = Fintype.card {v : V // f v = x} := sum_card_inter_right f g
  have hBrow : ∀ x, B.rowSum x = Fintype.card {v : V // f v = x} := sum_card_inter_right f g'
  have hAcol : ∀ y, A.colSum y = Fintype.card {v : V // g v = y} := sum_card_inter_left f g
  have hBcol : ∀ y, B.colSum y = Fintype.card {v : V // g' v = y} := sum_card_inter_left f g'
  have hrow : A.rowSum = B.rowSum := by ext x; rw [hArow, hBrow]
  have hcol : A.colSum = B.colSum := by ext y; rw [hAcol, hBcol, hfib]
  have hAB : A = B := by
    refine Matrix.eq_of_isZeroOneValued_rowSum_colSum_conjugate hA hB hrow hcol ?_
    set m := Fintype.card X
    set n := Fintype.card Y
    let eX₀ : Fin m ≃ X := (Fintype.equivFin X).symm
    let eY : Fin n ≃ Y := (Fintype.equivFin Y).symm
    let r₀ : Fin m → ℕ := fun i ↦ A.rowSum (eX₀ i)
    let eX : Fin m ≃ X := (Tuple.sortDesc r₀).trans eX₀
    refine ⟨m, n, eX, eY, ?_⟩
    have hrow' : (A.submatrix eX eY).rowSum = fun i ↦ Fintype.card {v : V // f v = eX i} := by
      ext i; rw [Matrix.rowSum_submatrix_equiv, hArow]
    have hcol' : (A.submatrix eX eY).colSum = fun j ↦ Fintype.card {v : V // g v = eY j} := by
      ext j; rw [Matrix.colSum_submatrix_equiv, hAcol]
    have hanti : Antitone (A.submatrix eX eY).rowSum := by
      have : (A.submatrix eX eY).rowSum = r₀ ∘ Tuple.sortDesc r₀ := by
        ext i; simp [r₀, eX, Matrix.rowSum_submatrix_equiv]
      rw [this]; exact Tuple.antitone_sortDesc r₀
    have hrow_parts : Finset.univ.val.map (A.submatrix eX eY).rowSum = (ofSurjection f hf).parts :=
      hrow' ▸ map_fiberCard_equiv f hf eX
    have hcol_parts : Finset.univ.val.map (A.submatrix eX eY).colSum = (ofSurjection g hg).parts :=
      hcol' ▸ map_fiberCard_equiv g hg eY
    have hg_conj : (ofSurjection g hg).conjugate = ofSurjection f hf := by
      rw [hconj, conjugate_conjugate]
    ext i
    rw [conjugateTuple_eq_getD_sort_conjugate hcol_parts i, hg_conj, ← hrow_parts,
      sort_multiset_map_antitone hanti, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  intro x y
  exact congr_fun (congr_fun hAB x) y

/-- **Permutation conjugacy for `{0, 1}`-intersecting conjugate surjections**: under the same
hypotheses as `card_inter_eq_of_zeroOne_conjugate`, there exists a permutation `π : Equiv.Perm V`
preserving every `f`-fiber (`f ∘ π = f`) and intertwining `g'` with `g` (`g' ∘ π = g`). -/
theorem exists_perm_fix_map_of_zeroOne_conjugate {V X Y : Type*} [Fintype V] [Fintype X]
    [Fintype Y] [DecidableEq X] [DecidableEq Y] {f : V → X} {g g' : V → Y}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfib : ∀ y, Fintype.card {v : V // g v = y} = Fintype.card {v : V // g' v = y})
    (hconj : ofSurjection g hg = (ofSurjection f hf).conjugate)
    (h01 : ∀ x y, Fintype.card {v : V // f v = x ∧ g v = y} ≤ 1)
    (h01' : ∀ x y, Fintype.card {v : V // f v = x ∧ g' v = y} ≤ 1) :
    ∃ π : Equiv.Perm V, f ∘ π = f ∧ g' ∘ π = g := by
  have hinter := card_inter_eq_of_zeroOne_conjugate hf hg hfib hconj h01 h01'
  have hpair : ∀ p : X × Y,
      Fintype.card {v : V // (f v, g v) = p} = Fintype.card {v : V // (f v, g' v) = p} := by
    rintro ⟨x, y⟩
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Prod.ext_iff),
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Prod.ext_iff)]
    exact hinter x y
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_card_fiber_eq hpair
  exact ⟨π, funext fun v ↦ congrArg Prod.fst (congr_fun hπ v),
    funext fun v ↦ congrArg Prod.snd (congr_fun hπ v)⟩

end SurjectionTheorems

end Nat.Partition
