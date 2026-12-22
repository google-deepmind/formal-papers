module

public import PaperLib.Combinatorics.Additive.TensorPartitionRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Zero-Anchored Block Elimination and Multi-Coordinate Slice Contractions

Develops higher-order tensor decomposition and slice-contraction lemmas in
`TensorRank.BlockElimination` for eliminating high-rank slice directions over arbitrary fields:

* `TensorRank.BlockElimination.zero_anchored_flattening_bound`: bounds `modeFlatteningRank 0 T` by
  `(2 * L) ^ (2 ^ (d - 2))` from partition-rank bounds `≤ L` on `T` and all `0`-anchored proper
  subtensor slices (`2 ≤ |J| ≤ d - 1`).
* `TensorRank.BlockElimination.split_slice_partitionRank_le_one`: shows any `(Iᶜ, I)`-product with
  `0 ∈ I`, `0 ∈ I'`, `|I| ≤ |I'|`, `I' ≠ I` has partition rank `1` globally and `≤ 1` on `(I', z)`
  slices.
* `TensorRank.BlockElimination.contractionBound` and
  `TensorRank.BlockElimination.contraction_linear_combination_partitionRank`: extracts a nonzero
  low-partition-rank linear combination among any `N + 1` slices on `I` via `(Iᶜ | I)` refinement.
* `TensorRank.BlockElimination.exists_linIndep_covering_bad_locus`: covers the low-rank locus in
  `span(v)` by `r ≤ m` linearly independent vectors whenever `(m + 1) * q ≤ rk (v 0)`.
-/

@[expose] public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank.BlockElimination

/-! ### Private interpolation and subtensor-slice reindexing helpers -/

private lemma exists_interpolating_basis {K : Type u} [Field K] {Y : Type v} [Finite Y]
    {m : ℕ} (b : Fin m → Y → K) :
    ∃ (r : ℕ) (_ : r ≤ m) (y : Fin r → Y) (c : Fin r → Y → K),
      ∀ (s : Fin m) (x : Y), b s x = ∑ u : Fin r, b s (y u) * c u x := by
  classical
  have instFinY : Fintype Y := Fintype.ofFinite Y
  obtain ⟨κ, g0, hg0_inj, hg0_span, hg0_li⟩ := exists_linearIndependent' K b
  have instFinK : Fintype κ := Fintype.ofInjective g0 hg0_inj
  let r := Fintype.card κ
  have hr : r ≤ m := (Fintype.card_le_of_injective g0 hg0_inj).trans_eq (Fintype.card_fin m)
  let e0 : Fin r ≃ κ := (Fintype.equivFin κ).symm
  let e : Fin r → Y → K := fun j ↦ b (g0 (e0 j))
  have he_li : LinearIndependent K e := hg0_li.comp e0 e0.injective
  have he_range : Set.range e = Set.range (b ∘ g0) := by
    ext f
    simp only [Set.mem_range, e, Function.comp]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e0 j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e0.symm k, by simpa using hk⟩⟩
  let M : Matrix (Fin r) Y K := Matrix.of fun j y0 ↦ e j y0
  have hM_row : LinearIndependent K M.row := he_li
  have hM_rk : M.rank = r := by simpa using hM_row.rank_matrix
  obtain ⟨ι, f0, hf0_inj, hf0_span, hf0_li⟩ := exists_linearIndependent' K M.col
  have instFinI : Fintype ι := Fintype.ofInjective f0 hf0_inj
  have hcard_ι : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hf0_li, hf0_span, Matrix.finrank_span_range_col M, hM_rk]
  let ef : Fin r ≃ ι := (Fintype.equivFinOfCardEq hcard_ι).symm
  let y : Fin r → Y := fun u ↦ f0 (ef u)
  let E : Matrix (Fin r) (Fin r) K := Matrix.of fun j u ↦ e j (y u)
  have hE_col : LinearIndependent K E.col :=
    (show E.col = (M.col ∘ f0) ∘ ef from rfl) ▸ hf0_li.comp ef ef.injective
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp <|
    (Matrix.mulVec_injective_iff_isUnit (A := E)).mp <|
      Matrix.mulVec_injective_iff.mpr hE_col
  let c : Fin r → Y → K := fun u x ↦ ∑ j : Fin r, E⁻¹ u j * e j x
  refine ⟨r, hr, y, c, fun s ↦ ?_⟩
  have hmem : b s ∈ Submodule.span K (Set.range e) := by
    rw [he_range, hg0_span]
    exact Submodule.subset_span ⟨s, rfl⟩
  let P : Submodule K (Y → K) :=
    { carrier := {f : Y → K | ∀ x, f x = ∑ u : Fin r, f (y u) * c u x}
      add_mem' := fun hf hg x ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hf x, ← hg x]
      zero_mem' := fun x ↦ by simp
      smul_mem' := fun a f hf x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hf x] }
  have hle : Submodule.span K (Set.range e) ≤ P := by
    rw [Submodule.span_le]
    rintro f ⟨j', rfl⟩ x
    change e j' x = ∑ u : Fin r, e j' (y u) * ∑ j : Fin r, E⁻¹ u j * e j x
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hmul : ∀ j : Fin r,
        ∑ u : Fin r, E j' u * E⁻¹ u j = (1 : Matrix (Fin r) (Fin r) K) j' j :=
      fun j ↦ by rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv E hE_det]
    calc e j' x = ∑ j : Fin r, (1 : Matrix (Fin r) (Fin r) K) j' j * e j x := by
          simp [Matrix.one_apply]
      _ = ∑ j : Fin r, (∑ u : Fin r, E j' u * E⁻¹ u j) * e j x := by
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hmul j]
      _ = ∑ j : Fin r, ∑ u : Fin r, E j' u * E⁻¹ u j * e j x := by
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
  exact hle hmem

private lemma isPartitionRankOne_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {K : Type u} [CommSemiring K] {X₁ : ι₁ → Type v} {X₂ : ι₂ → Type v} (e : ι₁ ≃ ι₂)
    (g : ∀ i : ι₁, X₁ i → X₂ (e i)) {T : (∀ j : ι₂, X₂ j) → K}
    (hT : Function.IsPartitionRankOne T) :
    Function.IsPartitionRankOne
      (fun x : ∀ i : ι₁, X₁ i ↦ T (fun j ↦ cast (congrArg X₂ (e.apply_symm_apply j))
        (g (e.symm j) (x (e.symm j))))) := by
  rw [Function.isPartitionRankOne_iff_bipartition] at hT ⊢
  obtain ⟨A, hA, hAc, f, f', hfac⟩ := hT
  refine ⟨e ⁻¹' A, ?_, ?_,
    fun u ↦ f (fun j ↦ cast (congrArg X₂ (e.apply_symm_apply j.val))
      (g (e.symm j.val) (u ⟨e.symm j.val, by simp⟩))),
    fun v ↦ f' (fun j ↦ cast (congrArg X₂ (e.apply_symm_apply j.val))
      (g (e.symm j.val) (v ⟨e.symm j.val, by
        simp only [Set.mem_compl_iff, Set.mem_preimage, e.apply_symm_apply]
        exact j.property⟩))),
    fun x ↦ hfac _⟩
  · obtain ⟨j, hj⟩ := hA
    exact ⟨e.symm j, by simpa using hj⟩
  · obtain ⟨j, hj⟩ := hAc
    exact ⟨e.symm j, by simpa using hj⟩

private lemma partitionRank_reindex_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {K : Type u} [CommSemiring K] {X₁ : ι₁ → Type v} {X₂ : ι₂ → Type v}
    [∀ j, Finite (X₂ j)]
    (hι : 2 ≤ Fintype.card ι₂) (e : ι₁ ≃ ι₂) (g : ∀ i : ι₁, X₁ i → X₂ (e i))
    (T : (∀ j : ι₂, X₂ j) → K) :
    Function.partitionRank (fun x : ∀ i : ι₁, X₁ i ↦
        T (fun j ↦ cast (congrArg X₂ (e.apply_symm_apply j)) (g (e.symm j) (x (e.symm j))))) ≤
      Function.partitionRank T := by
  obtain ⟨m, S, hm, hS, hT⟩ := Function.hasPartitionRankLe_partitionRank hι T
  refine Function.HasPartitionRankLe.partitionRank_le ⟨m, fun k x ↦ S k
    (fun j ↦ cast (congrArg X₂ (e.apply_symm_apply j)) (g (e.symm j) (x (e.symm j)))),
    hm, fun k ↦ isPartitionRankOne_reindex e g (hS k), funext fun x ↦ ?_⟩
  rw [hT, Finset.sum_apply, Finset.sum_apply]

private def mergeSubset {d : ℕ} {X : Fin d → Type v} (J : Finset (Fin d))
    (y : ∀ i : ↥Jᶜ, X i.val) (z : ∀ i : J, X i.val) : ∀ i : Fin d, X i :=
  fun i ↦ if hi : i ∈ J then z ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩

private lemma mergeSubset_mem {d : ℕ} {X : Fin d → Type v} (J : Finset (Fin d))
    (y : ∀ i : ↥Jᶜ, X i.val) (z : ∀ i : J, X i.val) (i : J) :
    mergeSubset J y z i.val = z i := by
  unfold mergeSubset
  exact dite_eq_left i.property

private lemma mergeSubset_compl {d : ℕ} {X : Fin d → Type v} (J : Finset (Fin d))
    (y : ∀ i : ↥Jᶜ, X i.val) (z : ∀ i : J, X i.val) (i : ↥Jᶜ) :
    mergeSubset J y z i.val = y i := by
  unfold mergeSubset
  exact dite_eq_right (Finset.mem_compl.mp i.property)

private lemma subTensorMerge_apply_mem {d : ℕ} {X : Fin d → Type v} (J : Finset (Fin d))
    (y : ∀ i : ↥Jᶜ, X i.val) (w : ∀ k : Fin J.card, X (J.orderIsoOfFin rfl k).val)
    {i : Fin d} (hi : i ∈ J) :
    HEq (subTensorMerge J y w i) (w ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩)) := by
  let k := (J.orderIsoOfFin rfl).symm ⟨i, hi⟩
  have hk : (J.orderIsoOfFin rfl k).val = i :=
    congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
  have h1 : HEq (subTensorMerge J y w i) (subTensorMerge J y w (J.orderIsoOfFin rfl k).val) :=
    congr_arg_heq (subTensorMerge J y w) hk.symm
  exact h1.trans (heq_of_eq (subTensorMerge_orderIso J y w k))

private def toFinSlice {d : ℕ} {K : Type u} {X : Fin d → Type v} (J : Finset (Fin d))
    (F : (∀ i : J, X i.val) → K) : (∀ k : Fin J.card, X (J.orderIsoOfFin rfl k).val) → K :=
  fun w ↦ F (fun i ↦ cast
    (congrArg (fun p : J ↦ X p.val) ((J.orderIsoOfFin rfl).apply_symm_apply i))
    (w ((J.orderIsoOfFin rfl).symm i)))

private lemma toFinSlice_mergeSubset {d : ℕ} {K : Type u} {X : Fin d → Type v}
    (T : (∀ i : Fin d, X i) → K) (J : Finset (Fin d)) (y : ∀ i : ↥Jᶜ, X i.val) :
    toFinSlice J (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J y z)) = subTensorSlice T J y := by
  funext w
  rw [subTensorSlice_apply]
  dsimp only [toFinSlice]
  congr 1
  funext i
  by_cases hi : i ∈ J
  · rw [mergeSubset_mem J y _ ⟨i, hi⟩]
    refine eq_of_heq ?_
    exact (cast_heq _ _).trans (subTensorMerge_apply_mem J y w hi).symm
  · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
    rw [mergeSubset_compl J y _ ⟨i, hic⟩, subTensorMerge_compl J y w ⟨i, hic⟩]

private lemma partitionRank_toFinSlice_eq {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (J : Finset (Fin d)) (hJ : 2 ≤ J.card)
    (F : (∀ i : J, X i.val) → K) :
    Function.partitionRank (toFinSlice J F) = Function.partitionRank F := by
  let e1 : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
  have hcardJ : 2 ≤ Fintype.card J := by simpa [Fintype.card_coe] using hJ
  have hcardFin : 2 ≤ Fintype.card (Fin J.card) := by simpa using hJ
  refine le_antisymm ?_ ?_
  · have hrew1 : toFinSlice J F = fun w ↦ F (fun j ↦ cast
        (congrArg (fun p : J ↦ X p.val) (e1.apply_symm_apply j)) (w (e1.symm j))) := rfl
    rw [hrew1]
    exact partitionRank_reindex_le hcardJ e1 (fun _ v ↦ v) F
  · let e2 : J ≃ Fin J.card := (J.orderIsoOfFin rfl).symm.toEquiv
    let g : ∀ i : J, X i.val → X (J.orderIsoOfFin rfl (e2 i)).val := fun i v ↦
      cast (congrArg (fun p : J ↦ X p.val) ((J.orderIsoOfFin rfl).apply_symm_apply i).symm) v
    have hrew2 : F = fun z : ∀ i : J, X i.val ↦ (toFinSlice J F)
        (fun k ↦ cast (congrArg (fun t : Fin J.card ↦ X (J.orderIsoOfFin rfl t).val)
          (e2.apply_symm_apply k)) (g (e2.symm k) (z (e2.symm k)))) := by
      funext z
      unfold toFinSlice
      congr 1
      funext i
      refine (eq_of_heq ?_).symm
      have hsym : e2.symm ((J.orderIsoOfFin rfl).symm i) = i :=
        (J.orderIsoOfFin rfl).apply_symm_apply i
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
        (congr_arg_heq z hsym)))
    conv_lhs => rw [hrew2]
    exact partitionRank_reindex_le hcardFin e2 g (toFinSlice J F)

private lemma partitionRank_mergeSubset_eq {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (T : (∀ i : Fin d, X i) → K)
    (J : Finset (Fin d)) (hJ : 2 ≤ J.card) (y : ∀ i : ↥Jᶜ, X i.val) :
    Function.partitionRank (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J y z)) =
      Function.partitionRank (subTensorSlice T J y) := by
  rw [← toFinSlice_mergeSubset T J y, partitionRank_toFinSlice_eq J hJ]

/-! ### 1. Zero-anchored slice-to-flattening bound -/

private def HasZeroBlockDecomp {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} (T : (∀ i, X i) → K) (k M : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ M) (I : Fin m → Finset (Fin d))
    (_ : ∀ s, (⟨0, by omega⟩ : Fin d) ∈ I s)
    (_ : ∀ s, (I s).card ≤ k)
    (a : ∀ s, (∀ i : I s, X i.val) → K)
    (b : ∀ s, (∀ i : ↥(I s)ᶜ, X i.val) → K),
    ∀ x, T x = ∑ s : Fin m, a s (fun i ↦ x i.val) * b s (fun i ↦ x i.val)

private lemma hasZeroBlockDecomp_mono {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {T : (∀ i, X i) → K} {k M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (h : HasZeroBlockDecomp hd T k M₁) : HasZeroBlockDecomp hd T k M₂ := by
  obtain ⟨m, hm, I, hI0, hIc, a, b, hsum⟩ := h
  exact ⟨m, hm.trans hM, I, hI0, hIc, a, b, hsum⟩

private lemma hasZeroBlockDecomp_zero {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} (k : ℕ) :
    HasZeroBlockDecomp hd (0 : (∀ i : Fin d, X i) → K) k 0 :=
  ⟨0, le_rfl, Fin.elim0, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s,
    fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun _ ↦ by simp⟩

private lemma hasZeroBlockDecomp_add {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {T₁ T₂ : (∀ i, X i) → K} {k M₁ M₂ : ℕ}
    (h₁ : HasZeroBlockDecomp hd T₁ k M₁) (h₂ : HasZeroBlockDecomp hd T₂ k M₂) :
    HasZeroBlockDecomp hd (T₁ + T₂) k (M₁ + M₂) := by
  obtain ⟨m₁, hm₁, I₁, hI0₁, hIc₁, a₁, b₁, hsum₁⟩ := h₁
  obtain ⟨m₂, hm₂, I₂, hI0₂, hIc₂, a₂, b₂, hsum₂⟩ := h₂
  let I : Fin (m₁ + m₂) → Finset (Fin d) := fun s ↦
    if hs : s.val < m₁ then I₁ ⟨s.val, hs⟩ else I₂ ⟨s.val - m₁, by omega⟩
  have hI0 : ∀ s, (⟨0, by omega⟩ : Fin d) ∈ I s := fun s ↦ by
    dsimp only [I]
    split_ifs with hs
    · exact hI0₁ ⟨s.val, hs⟩
    · exact hI0₂ ⟨s.val - m₁, by omega⟩
  have hIc : ∀ s, (I s).card ≤ k := fun s ↦ by
    dsimp only [I]
    split_ifs with hs
    · exact hIc₁ ⟨s.val, hs⟩
    · exact hIc₂ ⟨s.val - m₁, by omega⟩
  let a : ∀ s : Fin (m₁ + m₂), (∀ i : I s, X i.val) → K := fun s u ↦
    if hs : s.val < m₁ then
      a₁ ⟨s.val, hs⟩ (fun i ↦ u ⟨i.val, by simp [I, hs, i.property]⟩)
    else
      a₂ ⟨s.val - m₁, by omega⟩ (fun i ↦ u ⟨i.val, by simp [I, hs, i.property]⟩)
  let b : ∀ s : Fin (m₁ + m₂), (∀ i : ↥(I s)ᶜ, X i.val) → K := fun s u ↦
    if hs : s.val < m₁ then
      b₁ ⟨s.val, hs⟩ (fun i ↦ u ⟨i.val, by simp [I, hs]⟩)
    else
      b₂ ⟨s.val - m₁, by omega⟩ (fun i ↦ u ⟨i.val, by simp [I, hs]⟩)
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, I, hI0, hIc, a, b, fun x ↦ ?_⟩
  rw [Pi.add_apply, hsum₁ x, hsum₂ x, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, b, i.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ m₁ + j.val < m₁ := by omega
    have hj : (⟨m₁ + j.val - m₁, by omega⟩ : Fin m₂) = j :=
      Fin.ext (Nat.add_sub_cancel_left m₁ j.val)
    simp only [a, b, Fin.val_natAdd, hnot, ↓reduceDIte]
    rw [hj]

private lemma hasZeroBlockDecomp_sum {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {ι : Type*} (s : Finset ι) (f : ι → (∀ i, X i) → K)
    {k : ℕ} (M : ι → ℕ) (h : ∀ j ∈ s, HasZeroBlockDecomp hd (f j) k (M j)) :
    HasZeroBlockDecomp hd (∑ j ∈ s, f j) k (∑ j ∈ s, M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasZeroBlockDecomp_zero hd (X := X) (K := K) k
  | insert a0 s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasZeroBlockDecomp_add hd (h a0 (Finset.mem_insert_self a0 s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasZeroBlockDecomp_of_partitionRank {d : ℕ} (hd : 2 ≤ d) {K : Type u}
    [CommSemiring K] {X : Fin d → Type v} [∀ i, Finite (X i)]
    (T : (∀ i, X i) → K) {l : ℕ} (hpr : Function.partitionRank T ≤ l) :
    HasZeroBlockDecomp hd T (d - 1) l := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  obtain ⟨f, hf, hT⟩ := (hasPartitionRankLe_fin_iff hd).mp
    ((Function.partitionRank_le_iff hcard).mp hpr)
  rw [hT]
  have hterm : ∀ s : Fin l, HasZeroBlockDecomp hd (f s) (d - 1) 1 := fun s ↦ by
    obtain ⟨J, hJne, hJprop, a, b, hfac⟩ := isPartitionRankOne_fin_iff.mp (hf s)
    let i0 : Fin d := ⟨0, by omega⟩
    by_cases hi0 : i0 ∈ J
    · have hJlt : J.card < d := by
        simpa [Fintype.card_fin] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJprop)
      have hJle : J.card ≤ d - 1 := by omega
      exact ⟨1, le_rfl, fun _ ↦ J, fun _ ↦ hi0, fun _ ↦ hJle,
        fun _ ↦ a, fun _ ↦ b, fun x ↦ by simp [hfac x]⟩
    · have hi0c : i0 ∈ Jᶜ := Finset.mem_compl.mpr hi0
      have hJc : Jᶜ.card ≤ d - 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hpos := hJne.card_pos
        omega
      exact ⟨1, le_rfl, fun _ ↦ Jᶜ, fun _ ↦ hi0c, fun _ ↦ hJc,
        fun _ ↦ b, fun _ u ↦ a (fun i ↦ u ⟨i.val, by simp [i.property]⟩),
        fun x ↦ by simp [hfac x, mul_comm]⟩
  simpa using hasZeroBlockDecomp_sum hd (Finset.univ : Finset (Fin l)) f (fun _ ↦ 1)
    fun s _ ↦ hterm s

private lemma hasZeroBlockDecomp_step {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      2 ≤ J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice T J y) ≤ l)
    {k M : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (hT : HasZeroBlockDecomp hd T k M) :
    HasZeroBlockDecomp hd T (k - 1) (M * (l + M)) := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  obtain ⟨m, hm, I, hI0, hIc, a, b, hsum⟩ := hT
  let Slt : Finset (Fin m) := Finset.univ.filter fun s ↦ (I s).card < k
  let F : Finset (Finset (Fin d)) := (Finset.univ.image I).filter fun J ↦ J.card = k
  let Seq : Finset (Fin d) → Finset (Fin m) := fun J ↦ Finset.univ.filter fun s ↦ I s = J
  have hdisj_SF : Disjoint Slt (F.biUnion Seq) := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    rw [Finset.mem_biUnion] at hs2
    obtain ⟨J, hJF, hsJ⟩ := hs2
    have h1 : (I s).card < k := (Finset.mem_filter.mp hs1).2
    have h2 : J.card = k := (Finset.mem_filter.mp hJF).2
    have h3 : I s = J := (Finset.mem_filter.mp hsJ).2
    rw [h3] at h1
    omega
  have hunion_SF : Slt ∪ F.biUnion Seq = Finset.univ := by
    ext s
    simp only [Slt, F, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_image, iff_true]
    rcases lt_or_eq_of_le (hIc s) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨I s, ⟨⟨s, rfl⟩, heq⟩, rfl⟩
  have hpw_SF : Set.PairwiseDisjoint (F : Set (Finset (Fin d))) Seq := fun J₁ _ J₂ _ hne ↦
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)
  have hpart_card : Slt.card + ∑ J ∈ F, (Seq J).card = m := by
    rw [← Finset.card_biUnion hpw_SF, ← Finset.card_union_of_disjoint hdisj_SF, hunion_SF,
      Finset.card_univ, Fintype.card_fin]
  let term : Fin m → (∀ i, X i) → K := fun s x ↦ a s (fun i ↦ x i.val) * b s (fun i ↦ x i.val)
  have hT_split : T = (∑ s ∈ Slt, term s) + ∑ J ∈ F, ∑ s ∈ Seq J, term s := by
    funext x
    rw [hsum x, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp_rw [Finset.sum_apply, term]
    rw [← Finset.sum_biUnion hpw_SF, ← Finset.sum_union hdisj_SF, hunion_SF]
  have hlt_decomp : HasZeroBlockDecomp hd (∑ s ∈ Slt, term s) (k - 1) Slt.card := by
    have h1 := hasZeroBlockDecomp_sum hd Slt term (k := k - 1) (fun _ ↦ 1) fun s hs ↦ by
      have hlt : (I s).card < k := (Finset.mem_filter.mp hs).2
      have hle_k : (I s).card ≤ k - 1 := by omega
      exact ⟨1, le_rfl, fun _ ↦ I s, fun _ ↦ hI0 s, fun _ ↦ hle_k,
        fun _ ↦ a s, fun _ ↦ b s, fun x ↦ by simp [term]⟩
    simpa using h1
  have hJ_decomp : ∀ J ∈ F,
      HasZeroBlockDecomp hd (∑ s ∈ Seq J, term s) (k - 1) ((Seq J).card * (l + M)) := by
    intro J hJF
    have hJcard : J.card = k := (Finset.mem_filter.mp hJF).2
    obtain ⟨s0, _, hs0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hJF).1
    have hi0J : i0 ∈ J := hs0 ▸ hI0 s0
    let eS : Fin (Seq J).card ≃ Seq J :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (Seq J))).symm
    let aJ : Fin (Seq J).card → (∀ i : J, X i.val) → K := fun idx z ↦
      a (eS idx).val (fun i ↦ z ⟨i.val, by
        have hs : I (eS idx).val = J := (Finset.mem_filter.mp (eS idx).property).2
        simpa [hs] using i.property⟩)
    let bJ : Fin (Seq J).card → (∀ i : ↥Jᶜ, X i.val) → K := fun idx y ↦
      b (eS idx).val (fun i ↦ y ⟨i.val, Finset.mem_compl.mpr (by
        have hs : I (eS idx).val = J := (Finset.mem_filter.mp (eS idx).property).2
        simpa [hs] using Finset.mem_compl.mp i.property)⟩)
    have hTJ_eq : ∀ x, (∑ s ∈ Seq J, term s) x =
        ∑ idx : Fin (Seq J).card, aJ idx (fun i ↦ x i.val) * bJ idx (fun i ↦ x i.val) := fun x ↦ by
      rw [Finset.sum_apply, ← Finset.sum_coe_sort (Seq J), ← Equiv.sum_comp eS]
    obtain ⟨r, hr, y, c, hinterp⟩ := exists_interpolating_basis bJ
    let U : Fin r → (∀ i : J, X i.val) → K := fun u z ↦
      ∑ idx : Fin (Seq J).card, aJ idx z * bJ idx (y u)
    have hTJ_interp : (∑ s ∈ Seq J, term s) =
        ∑ u : Fin r, fun x ↦ U u (fun i ↦ x i.val) * c u (fun i ↦ x i.val) := by
      funext x
      rw [hTJ_eq x, Finset.sum_apply]
      simp_rw [hinterp _ (fun i ↦ x i.val), Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_mul]
    have hU_pr : ∀ u : Fin r, Function.partitionRank (U u) ≤ l + M := fun u ↦ by
      have hU_eq : U u = (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J (y u) z)) +
          ∑ s ∈ Finset.univ \ Seq J,
            fun z : ∀ i : J, X i.val ↦ -term s (mergeSubset J (y u) z) := by
        funext z
        have hmerge_sum : T (mergeSubset J (y u) z) =
            U u z + ∑ s ∈ Finset.univ \ Seq J, term s (mergeSubset J (y u) z) := by
          rw [hsum (mergeSubset J (y u) z)]
          have hsub : Seq J ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hsub, add_comm]
          congr 1
          have hTJ_m : (∑ s ∈ Seq J, term s) (mergeSubset J (y u) z) = U u z := by
            rw [hTJ_eq]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            congr 1
            · exact congrArg (aJ idx) (funext fun i ↦ mergeSubset_mem J (y u) z i)
            · exact congrArg (bJ idx) (funext fun i ↦ mergeSubset_compl J (y u) z i)
          simpa [Finset.sum_apply] using hTJ_m
        rw [Pi.add_apply, Finset.sum_apply, hmerge_sum, Finset.sum_neg_distrib]
        ring
      have hpr1 : Function.partitionRank (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J (y u) z)) ≤
          l := by
        rw [partitionRank_mergeSubset_eq T J (by omega) (y u)]
        exact hslice J hi0J (by omega) (by omega) (y u)
      have hpr_neg : ∀ s ∈ Finset.univ \ Seq J,
          Function.IsPartitionRankOne
            (fun z : ∀ i : J, X i.val ↦ -term s (mergeSubset J (y u) z)) := by
        intro s hs
        have hne : I s ≠ J := fun heq ↦
          (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        rw [Function.isPartitionRankOne_iff_bipartition]
        let A : Set J := {i : J | i.val ∈ I s}
        have hAne : A.Nonempty := ⟨⟨i0, hi0J⟩, hI0 s⟩
        have hAcne : Aᶜ.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          have hsub : J ⊆ I s := fun p hp ↦ by
            have hpA : (⟨p, hp⟩ : J) ∈ A := hempty ▸ Set.mem_univ _
            exact hpA
          have hIsc := hIc s
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        refine ⟨A, hAne, hAcne,
          fun w ↦ -(a s fun p ↦ if hp : p.val ∈ J then w ⟨⟨p.val, hp⟩, p.property⟩
            else y u ⟨p.val, Finset.mem_compl.mpr hp⟩),
          fun w ↦ b s fun p ↦ if hp : p.val ∈ J then w ⟨⟨p.val, hp⟩, Finset.mem_compl.mp p.property⟩
            else y u ⟨p.val, Finset.mem_compl.mpr hp⟩,
          fun z ↦ ?_⟩
        dsimp only [term]
        rw [neg_mul]
        refine congrArg Neg.neg (congrArg₂ (· * ·) ?_ ?_)
        · refine congrArg (a s) (funext fun p ↦ ?_)
          unfold mergeSubset
          split_ifs
          · rfl
          · rfl
        · refine congrArg (b s) (funext fun p ↦ ?_)
          unfold mergeSubset
          split_ifs
          · rfl
          · rfl
      have hpr2 : Function.partitionRank (∑ s ∈ Finset.univ \ Seq J,
          fun z : ∀ i : J, X i.val ↦ -term s (mergeSubset J (y u) z)) ≤ M := by
        have hsum_le := Function.partitionRank_sum_le (Finset.univ \ Seq J)
          (fun s z ↦ -term s (mergeSubset J (y u) z))
        have h1 : ∑ s ∈ Finset.univ \ Seq J,
            Function.partitionRank (fun z : ∀ i : J, X i.val ↦ -term s (mergeSubset J (y u) z)) ≤
            (Finset.univ \ Seq J).card := by
          calc _ ≤ ∑ _s ∈ Finset.univ \ Seq J, 1 :=
                Finset.sum_le_sum fun s hs ↦ (hpr_neg s hs).hasPartitionRankLe_one.partitionRank_le
            _ = (Finset.univ \ Seq J).card := by simp
        exact hsum_le.trans (h1.trans ((Finset.card_le_univ _).trans
          (by simpa [Fintype.card_fin] using hm)))
      rw [hU_eq]
      exact (Function.partitionRank_add_le _ _).trans (Nat.add_le_add hpr1 hpr2)
    have hU_decomp : ∀ u : Fin r,
        HasZeroBlockDecomp hd (fun x ↦ U u (fun i ↦ x i.val) * c u (fun i ↦ x i.val))
          (k - 1) (l + M) := fun u ↦ by
      have hcardJ : 2 ≤ Fintype.card J := by
        simpa [Fintype.card_coe] using (by omega : 2 ≤ J.card)
      obtain ⟨q, S, hq, hS, hUu⟩ := (Function.partitionRank_le_iff hcardJ).mp (hU_pr u)
      have hrew : (fun x : ∀ i : Fin d, X i ↦ U u (fun i ↦ x i.val) * c u (fun i ↦ x i.val)) =
          ∑ t : Fin q,
            fun x : ∀ i : Fin d, X i ↦ S t (fun i ↦ x i.val) * c u (fun i ↦ x i.val) := by
        funext x
        rw [hUu, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
      rw [hrew]
      have hterm_t : ∀ t : Fin q,
          HasZeroBlockDecomp hd (fun x : ∀ i : Fin d, X i ↦
              S t (fun i ↦ x i.val) * c u (fun i ↦ x i.val))
            (k - 1) 1 := fun t ↦ by
        obtain ⟨A, hAne, hAcne, f, g, hfac⟩ :=
          Function.isPartitionRankOne_iff_bipartition.mp (hS t)
        by_cases hmem : (⟨i0, hi0J⟩ : J) ∈ A
        · let A' : Finset (Fin d) := J.filter fun p ↦ ∃ hp : p ∈ J, (⟨p, hp⟩ : J) ∈ A
          have hi0A' : i0 ∈ A' := Finset.mem_filter.mpr ⟨hi0J, hi0J, hmem⟩
          have hA'sub : A' ⊂ J := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ J, fun heq ↦ ?_⟩
            obtain ⟨⟨p, hp⟩, hnp⟩ := hAcne
            have hpA' : p ∈ A' := heq ▸ hp
            exact hnp (Finset.mem_filter.mp hpA').2.2
          have hA'card : A'.card ≤ k - 1 := by
            have hlt := Finset.card_lt_card hA'sub
            omega
          refine ⟨1, le_rfl, fun _ ↦ A', fun _ ↦ hi0A', fun _ ↦ hA'card,
            fun _ w ↦ f fun p ↦ w ⟨p.val.val,
              Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩,
            fun _ w ↦ g (fun p ↦ w ⟨p.val.val, Finset.mem_compl.mpr fun hA'p ↦
              p.property (Finset.mem_filter.mp hA'p).2.2⟩) *
              c u (fun p ↦ w ⟨p.val, Finset.mem_compl.mpr fun hA'p ↦
                Finset.mem_compl.mp p.property (Finset.mem_filter.mp hA'p).1⟩),
            fun x ↦ by simp [hfac, mul_assoc]⟩
        · let B' : Finset (Fin d) := J.filter fun p ↦ ∃ hp : p ∈ J, (⟨p, hp⟩ : J) ∉ A
          have hi0B' : i0 ∈ B' := Finset.mem_filter.mpr ⟨hi0J, hi0J, hmem⟩
          have hB'sub : B' ⊂ J := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ J, fun heq ↦ ?_⟩
            obtain ⟨⟨p, hp⟩, hpA⟩ := hAne
            have hpB' : p ∈ B' := heq ▸ hp
            exact (Finset.mem_filter.mp hpB').2.2 hpA
          have hB'card : B'.card ≤ k - 1 := by
            have hlt := Finset.card_lt_card hB'sub
            omega
          refine ⟨1, le_rfl, fun _ ↦ B', fun _ ↦ hi0B', fun _ ↦ hB'card,
            fun _ w ↦ g fun p ↦ w ⟨p.val.val,
              Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩,
            fun _ w ↦ f (fun p ↦ w ⟨p.val.val, Finset.mem_compl.mpr fun hB'p ↦
              (Finset.mem_filter.mp hB'p).2.2 p.property⟩) *
              c u (fun p ↦ w ⟨p.val, Finset.mem_compl.mpr fun hB'p ↦
                Finset.mem_compl.mp p.property (Finset.mem_filter.mp hB'p).1⟩),
            fun x ↦ ?_⟩
          simp only [Fin.sum_univ_one, hfac]
          ring
      have hsum_t := hasZeroBlockDecomp_sum hd (Finset.univ : Finset (Fin q))
        (fun t x ↦ S t (fun i ↦ x i.val) * c u (fun i ↦ x i.val)) (fun _ ↦ 1)
        fun t _ ↦ hterm_t t
      exact hasZeroBlockDecomp_mono hd (by simpa using hq) hsum_t
    rw [hTJ_interp]
    have hsum_u := hasZeroBlockDecomp_sum hd (Finset.univ : Finset (Fin r))
      (fun u x ↦ U u (fun i ↦ x i.val) * c u (fun i ↦ x i.val)) (fun _ ↦ l + M)
      fun u _ ↦ hU_decomp u
    refine hasZeroBlockDecomp_mono hd ?_ hsum_u
    simpa using Nat.mul_le_mul_right (l + M) hr
  rw [hT_split]
  have hF_decomp := hasZeroBlockDecomp_sum hd F (fun J ↦ ∑ s ∈ Seq J, term s)
    (fun J ↦ (Seq J).card * (l + M)) hJ_decomp
  refine hasZeroBlockDecomp_mono hd ?_ (hasZeroBlockDecomp_add hd hlt_decomp hF_decomp)
  calc Slt.card + ∑ J ∈ F, (Seq J).card * (l + M)
      ≤ Slt.card * (l + M) + ∑ J ∈ F, (Seq J).card * (l + M) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
    _ = (Slt.card + ∑ J ∈ F, (Seq J).card) * (l + M) := by
        rw [← Finset.sum_mul, add_mul]
    _ = m * (l + M) := by rw [hpart_card]
    _ ≤ M * (l + M) := Nat.mul_le_mul_right (l + M) hm

private lemma hasZeroBlockDecomp_one {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hpr : Function.partitionRank T ≤ l)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      2 ≤ J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice T J y) ≤ l) :
    HasZeroBlockDecomp hd T 1 ((2 * l) ^ (2 ^ (d - 2))) := by
  have hiter : ∀ t ≤ d - 2,
      HasZeroBlockDecomp hd T (d - 1 - t) (2 ^ (2 ^ t - 1) * l ^ (2 ^ t)) := by
    intro t ht
    induction t with
    | zero =>
      simpa using hasZeroBlockDecomp_of_partitionRank hd T hpr
    | succ t ih =>
      have hprev := ih (by omega)
      have hk2 : 2 ≤ d - 1 - t := by omega
      have hkd : d - 1 - t ≤ d - 1 := by omega
      have hstep := hasZeroBlockDecomp_step hd T hl hslice hk2 hkd hprev
      rw [show d - 1 - t - 1 = d - 1 - (t + 1) by omega] at hstep
      refine hasZeroBlockDecomp_mono hd ?_ hstep
      set M := 2 ^ (2 ^ t - 1) * l ^ (2 ^ t)
      have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      have hl_le_M : l ≤ M := by
        have h1 : l ≤ l ^ (2 ^ t) := Nat.le_self_pow (by omega) l
        exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ 2 (by decide)))
      calc M * (l + M) ≤ M * (M + M) := Nat.mul_le_mul_left M (Nat.add_le_add_right hl_le_M M)
        _ = 2 * (M * M) := by ring
        _ = 2 ^ (2 ^ (t + 1) - 1) * l ^ (2 ^ (t + 1)) := by
            dsimp only [M]
            have hpow2 : 2 * (2 ^ (2 ^ t - 1) * 2 ^ (2 ^ t - 1)) = 2 ^ (2 ^ (t + 1) - 1) := by
              rw [← pow_add, ← pow_succ']
              congr 1
              rw [pow_succ]
              omega
            have hpowl : l ^ (2 ^ t) * l ^ (2 ^ t) = l ^ (2 ^ (t + 1)) := by
              rw [← pow_add, pow_succ]
              ring_nf
            calc 2 * (2 ^ (2 ^ t - 1) * l ^ (2 ^ t) * (2 ^ (2 ^ t - 1) * l ^ (2 ^ t)))
                = (2 * (2 ^ (2 ^ t - 1) * 2 ^ (2 ^ t - 1))) * (l ^ (2 ^ t) * l ^ (2 ^ t)) := by
                  ring
              _ = 2 ^ (2 ^ (t + 1) - 1) * l ^ (2 ^ (t + 1)) := by rw [hpow2, hpowl]
  have h1 := hiter (d - 2) le_rfl
  rw [show d - 1 - (d - 2) = 1 by omega] at h1
  refine hasZeroBlockDecomp_mono hd ?_ h1
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))

/-- **Zero-anchored slice-to-flattening bound**: if an order-`d` tensor `T` (`d ≥ 2`) over a field
`K` has partition rank at most `L ≥ 1` and every subtensor slice on a subset `J` containing `0`
(`2 ≤ |J| ≤ d - 1`) has partition rank at most `L`, then its mode-`0` flattening rank is at most
`(2 * L) ^ (2 ^ (d - 2))`. -/
theorem zero_anchored_flattening_bound {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Fintype (X i)] (T : (∀ i, X i) → K) {L : ℕ} (hL : 1 ≤ L)
    (hpr : Function.partitionRank T ≤ L)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      2 ≤ J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice T J y) ≤ L) :
    Function.modeFlatteningRank (⟨0, by omega⟩ : Fin d) T ≤ (2 * L) ^ (2 ^ (d - 2)) := by
  let i0 : Fin d := ⟨0, by omega⟩
  obtain ⟨m, hm, I, hI0, hIc, a, b, hsum⟩ := hasZeroBlockDecomp_one hd T hL hpr hslice
  have hIeq : ∀ s : Fin m, I s = {i0} := fun s ↦ by
    have hsub : ({i0} : Finset (Fin d)) ⊆ I s := Finset.singleton_subset_iff.mpr (hI0 s)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hIc s)).symm
  rw [Function.modeFlatteningRank_le_iff_exists_sum_mul]
  refine ⟨m,
    fun s xi ↦ a s (fun i ↦ cast (congrArg X
      (Finset.mem_singleton.mp (hIeq s ▸ i.property)).symm) xi),
    fun s xrest ↦ b s (fun i ↦ xrest ⟨i.val,
      Finset.mem_singleton.not.mp (hIeq s ▸ Finset.mem_compl.mp i.property)⟩),
    hm, fun x ↦ ?_⟩
  rw [hsum x]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg₂ (· * ·) ?_ rfl
  refine congrArg (a s) (funext fun i ↦ ?_)
  have hi : i.val = i0 := Finset.mem_singleton.mp (hIeq s ▸ i.property)
  exact (cast_eq_iff_heq.mpr (congr_arg_heq x hi.symm)).symm

/-! ### 2. Anchored slice-splitting bound -/

/-- **Anchored slice-splitting bound**: if `I, I' ⊆ Fin d` both contain `0` with `I.card ≤ I'.card`,
`I' ≠ I`, `I.card ≤ d - 1`, and `2 ≤ I'.card`, then any product tensor `f(x_{Iᶜ}) * g(x_I)` has
partition rank one globally and restricts to partition rank at most `1` on every `(I', z)` slice. -/
theorem split_slice_partitionRank_le_one {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] {I I' : Finset (Fin d)}
    (hiI : (⟨0, by omega⟩ : Fin d) ∈ I) (hiI' : (⟨0, by omega⟩ : Fin d) ∈ I')
    (hIc : I.card ≤ d - 1) (hI'2 : 2 ≤ I'.card) (hII' : I.card ≤ I'.card) (hne : I' ≠ I)
    (f : (∀ j : ↥Iᶜ, X j.val) → K)
    (g : (∀ k : Fin I.card, X (I.orderIsoOfFin rfl k).val) → K) :
    Function.IsPartitionRankOne
      (fun x : ∀ i : Fin d, X i ↦
        f (fun j ↦ x j.val) * g (fun k ↦ x (I.orderIsoOfFin rfl k).val)) ∧
      ∀ z : ∀ j : ↥I'ᶜ, X j.val,
        Function.partitionRank
          (subTensorSlice
            (fun x : ∀ i : Fin d, X i ↦
              f (fun j ↦ x j.val) * g (fun k ↦ x (I.orderIsoOfFin rfl k).val)) I' z) ≤ 1 := by
  let P : (∀ i : Fin d, X i) → K := fun x ↦
    f (fun j ↦ x j.val) * g (fun k ↦ x (I.orderIsoOfFin rfl k).val)
  have hP1 : Function.IsPartitionRankOne P := by
    rw [isPartitionRankOne_fin_iff]
    have hIprop : I ≠ Finset.univ := fun huniv ↦ by
      have hc : I.card = d := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega
    refine ⟨I, ⟨⟨0, by omega⟩, hiI⟩, hIprop,
      fun u ↦ g (fun k ↦ u (I.orderIsoOfFin rfl k)), f, fun _ ↦ mul_comm _ _⟩
  refine ⟨hP1, fun z ↦ ?_⟩
  rw [← partitionRank_mergeSubset_eq P I' hI'2 z]
  refine (Function.IsPartitionRankOne.hasPartitionRankLe_one ?_).partitionRank_le
  rw [Function.isPartitionRankOne_iff_bipartition]
  let A : Set I' := {i : I' | i.val ∈ Iᶜ}
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : I' ⊆ I := fun p hp ↦ by
      by_contra hpI
      have hm : (⟨p, hp⟩ : I') ∈ A := Finset.mem_compl.mpr hpI
      rw [hemp] at hm
      exact Set.notMem_empty _ hm
    exact hne (Finset.eq_of_subset_of_card_le hsub hII')
  have hAcne : Aᶜ.Nonempty := by
    refine ⟨⟨⟨0, by omega⟩, hiI'⟩, ?_⟩
    simp [A, hiI]
  refine ⟨A, hAne, hAcne,
    fun u ↦ f (fun j ↦ if hj : j.val ∈ I' then u ⟨⟨j.val, hj⟩, j.property⟩
      else z ⟨j.val, Finset.mem_compl.mpr hj⟩),
    fun v ↦ g (fun k ↦
      let p := I.orderIsoOfFin rfl k
      if hp : p.val ∈ I' then v ⟨⟨p.val, hp⟩, by simp [A, p.property]⟩
      else z ⟨p.val, Finset.mem_compl.mpr hp⟩),
    fun w ↦ ?_⟩
  dsimp only [P]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg f (funext fun j ↦ ?_)
    unfold mergeSubset
    split_ifs
    · rfl
    · rfl
  · refine congrArg g (funext fun k ↦ ?_)
    unfold mergeSubset
    split_ifs
    · rfl
    · rfl

/-! ### 3. Iterated `(Iᶜ | I)`-refinement and multi-coordinate contraction dependence -/

/-- Recursive length bound for `t` steps of `(Iᶜ | I)`-block refinement starting at length `M` with
slice partition-rank bound `L`. -/
def contractionBound : ℕ → ℕ → ℕ → ℕ
  | 0, M, _ => M
  | t + 1, M, L => contractionBound t (M * (L + M + 1)) L

private lemma contractionBound_step_eq (t M L : ℕ) :
    contractionBound (t + 1) M L = contractionBound t (M * (L + M + 1)) L := rfl

private lemma contractionBound_mono_mid (t : ℕ) {M₁ M₂ L : ℕ} (h : M₁ ≤ M₂) :
    contractionBound t M₁ L ≤ contractionBound t M₂ L := by
  induction t generalizing M₁ M₂ with
  | zero => exact h
  | succ t ih =>
    apply ih
    exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_left h L) 1)

private def SplitsSet {d : ℕ} (I J : Finset (Fin d)) : Prop :=
  (J ∩ I).Nonempty ∧ (Jᶜ ∩ I).Nonempty

private def HasRefinedDecomp {d : ℕ} {K : Type u} [CommSemiring K] {X : Fin d → Type v}
    (I : Finset (Fin d)) (W : (∀ i, X i) → K) (u M : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ M) (J : Fin m → Finset (Fin d))
    (_ : ∀ s, (J s).Nonempty)
    (_ : ∀ s, J s ≠ Finset.univ)
    (_ : ∀ s, SplitsSet I (J s) ∨ (J s ⊆ Iᶜ ∧ u ≤ (J s).card))
    (a : ∀ s, (∀ i : J s, X i.val) → K)
    (b : ∀ s, (∀ i : ↥(J s)ᶜ, X i.val) → K),
    ∀ x, W x = ∑ s : Fin m, a s (fun i ↦ x i.val) * b s (fun i ↦ x i.val)

private lemma hasRefinedDecomp_mono {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {I : Finset (Fin d)} {W : (∀ i, X i) → K} {u M₁ M₂ : ℕ}
    (hM : M₁ ≤ M₂) (h : HasRefinedDecomp I W u M₁) : HasRefinedDecomp I W u M₂ := by
  obtain ⟨m, hm, J, hJne, hJprop, hJcond, a, b, hsum⟩ := h
  exact ⟨m, hm.trans hM, J, hJne, hJprop, hJcond, a, b, hsum⟩

private lemma hasRefinedDecomp_zero {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} (I : Finset (Fin d)) (u : ℕ) :
    HasRefinedDecomp I (0 : (∀ i : Fin d, X i) → K) u 0 :=
  ⟨0, le_rfl, Fin.elim0, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s,
    fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun _ ↦ by simp⟩

private lemma hasRefinedDecomp_add {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {I : Finset (Fin d)} {W₁ W₂ : (∀ i, X i) → K} {u M₁ M₂ : ℕ}
    (h₁ : HasRefinedDecomp I W₁ u M₁) (h₂ : HasRefinedDecomp I W₂ u M₂) :
    HasRefinedDecomp I (W₁ + W₂) u (M₁ + M₂) := by
  obtain ⟨m₁, hm₁, J₁, hJne₁, hJprop₁, hJcond₁, a₁, b₁, hsum₁⟩ := h₁
  obtain ⟨m₂, hm₂, J₂, hJne₂, hJprop₂, hJcond₂, a₂, b₂, hsum₂⟩ := h₂
  let J : Fin (m₁ + m₂) → Finset (Fin d) := fun s ↦
    if hs : s.val < m₁ then J₁ ⟨s.val, hs⟩ else J₂ ⟨s.val - m₁, by omega⟩
  have hJne : ∀ s, (J s).Nonempty := fun s ↦ by
    dsimp only [J]
    split_ifs with hs
    · exact hJne₁ ⟨s.val, hs⟩
    · exact hJne₂ ⟨s.val - m₁, by omega⟩
  have hJprop : ∀ s, J s ≠ Finset.univ := fun s ↦ by
    dsimp only [J]
    split_ifs with hs
    · exact hJprop₁ ⟨s.val, hs⟩
    · exact hJprop₂ ⟨s.val - m₁, by omega⟩
  have hJcond : ∀ s, SplitsSet I (J s) ∨ (J s ⊆ Iᶜ ∧ u ≤ (J s).card) := fun s ↦ by
    dsimp only [J]
    split_ifs with hs
    · exact hJcond₁ ⟨s.val, hs⟩
    · exact hJcond₂ ⟨s.val - m₁, by omega⟩
  let a : ∀ s : Fin (m₁ + m₂), (∀ i : J s, X i.val) → K := fun s v ↦
    if hs : s.val < m₁ then
      a₁ ⟨s.val, hs⟩ (fun i ↦ v ⟨i.val, by simp [J, hs, i.property]⟩)
    else
      a₂ ⟨s.val - m₁, by omega⟩ (fun i ↦ v ⟨i.val, by simp [J, hs, i.property]⟩)
  let b : ∀ s : Fin (m₁ + m₂), (∀ i : ↥(J s)ᶜ, X i.val) → K := fun s v ↦
    if hs : s.val < m₁ then
      b₁ ⟨s.val, hs⟩ (fun i ↦ v ⟨i.val, by simp [J, hs]⟩)
    else
      b₂ ⟨s.val - m₁, by omega⟩ (fun i ↦ v ⟨i.val, by simp [J, hs]⟩)
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, J, hJne, hJprop, hJcond, a, b, fun x ↦ ?_⟩
  rw [Pi.add_apply, hsum₁ x, hsum₂ x, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, b, i.isLt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ m₁ + j.val < m₁ := by omega
    have hj : (⟨m₁ + j.val - m₁, by omega⟩ : Fin m₂) = j :=
      Fin.ext (Nat.add_sub_cancel_left m₁ j.val)
    simp only [a, b, Fin.val_natAdd, hnot, ↓reduceDIte]
    rw [hj]

private lemma hasRefinedDecomp_sum {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} {I : Finset (Fin d)} {ι : Type*} (s : Finset ι)
    (f : ι → (∀ i, X i) → K) {u : ℕ} (M : ι → ℕ)
    (h : ∀ j ∈ s, HasRefinedDecomp I (f j) u (M j)) :
    HasRefinedDecomp I (∑ j ∈ s, f j) u (∑ j ∈ s, M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRefinedDecomp_zero (X := X) (K := K) I u
  | insert a0 s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasRefinedDecomp_add (h a0 (Finset.mem_insert_self a0 s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma hasRefinedDecomp_one_of_partitionRank {d : ℕ} (hd : 2 ≤ d) {K : Type u}
    [CommSemiring K] {X : Fin d → Type v} [∀ i, Finite (X i)]
    (I : Finset (Fin d)) (W : (∀ i, X i) → K) {M₀ : ℕ} (hW : Function.partitionRank W ≤ M₀) :
    HasRefinedDecomp I W 1 M₀ := by
  classical
  have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
  obtain ⟨f, hf, hEq⟩ := (hasPartitionRankLe_fin_iff hd).mp
    ((Function.partitionRank_le_iff hcard).mp hW)
  rw [hEq]
  have hterm : ∀ s : Fin M₀, HasRefinedDecomp I (f s) 1 1 := fun s ↦ by
    obtain ⟨J₀, hJne, hJprop, a, b, hfac⟩ := isPartitionRankOne_fin_iff.mp (hf s)
    by_cases hA : (J₀ ∩ I).Nonempty
    · by_cases hB : (J₀ᶜ ∩ I).Nonempty
      · exact ⟨1, le_rfl, fun _ ↦ J₀, fun _ ↦ hJne, fun _ ↦ hJprop,
          fun _ ↦ Or.inl ⟨hA, hB⟩, fun _ ↦ a, fun _ ↦ b, fun x ↦ by simp [hfac x]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        have hsub : J₀ᶜ ⊆ Iᶜ := fun p hp ↦ Finset.mem_compl.mpr fun hpI ↦ by
          have hm : p ∈ J₀ᶜ ∩ I := Finset.mem_inter.mpr ⟨hp, hpI⟩
          rw [hB] at hm
          exact Finset.notMem_empty p hm
        have hJc_ne : J₀ᶜ.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
          exact hJprop hemp
        have hJc_prop : J₀ᶜ ≠ Finset.univ := fun huniv ↦ by
          obtain ⟨q, hq⟩ := hJne
          exact Finset.mem_compl.mp (huniv ▸ Finset.mem_univ q) hq
        exact ⟨1, le_rfl, fun _ ↦ J₀ᶜ, fun _ ↦ hJc_ne, fun _ ↦ hJc_prop,
          fun _ ↦ Or.inr ⟨hsub, hJc_ne.card_pos⟩,
          fun _ ↦ b, fun _ v ↦ a (fun i ↦ v ⟨i.val, by simp [i.property]⟩),
          fun x ↦ by simp [hfac x, mul_comm]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hsub : J₀ ⊆ Iᶜ := fun p hp ↦ Finset.mem_compl.mpr fun hpI ↦ by
        have hm : p ∈ J₀ ∩ I := Finset.mem_inter.mpr ⟨hp, hpI⟩
        rw [hA] at hm
        exact Finset.notMem_empty p hm
      exact ⟨1, le_rfl, fun _ ↦ J₀, fun _ ↦ hJne, fun _ ↦ hJprop,
        fun _ ↦ Or.inr ⟨hsub, hJne.card_pos⟩,
        fun _ ↦ a, fun _ ↦ b, fun x ↦ by simp [hfac x]⟩
  simpa using hasRefinedDecomp_sum (Finset.univ : Finset (Fin M₀)) f (fun _ ↦ 1)
    fun s _ ↦ hterm s

private lemma not_splitsSet_of_subset_compl {d : ℕ} {I J : Finset (Fin d)} (h : J ⊆ Iᶜ) :
    ¬ SplitsSet I J := by
  rintro ⟨⟨p, hp⟩, _⟩
  have hpJ : p ∈ J := (Finset.mem_inter.mp hp).1
  have hpI : p ∈ I := (Finset.mem_inter.mp hp).2
  exact Finset.mem_compl.mp (h hpJ) hpI

private lemma hasRefinedDecomp_step {d : ℕ} (hd : 3 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Finite (X i)]
    {I : Finset (Fin d)} (hiI : (⟨0, by omega⟩ : Fin d) ∈ I)
    (hI2 : 2 ≤ I.card) (W : (∀ i : Fin d, X i) → K) {L u M : ℕ}
    (hu1 : 1 ≤ u) (hu_lt : u < Iᶜ.card)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card < J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice W J y) ≤ L)
    (hW : HasRefinedDecomp I W u M) :
    HasRefinedDecomp I W (u + 1) (M * (L + M + 1)) := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  obtain ⟨m, hm, J, hJne, hJprop, hJcond, a, b, hsum⟩ := hW
  let Skeep : Finset (Fin m) := Finset.univ.filter fun s ↦
    SplitsSet I (J s) ∨ (J s ⊆ Iᶜ ∧ u + 1 ≤ (J s).card)
  let F : Finset (Finset (Fin d)) := (Finset.univ.image J).filter fun K₀ ↦
    K₀ ⊆ Iᶜ ∧ K₀.card = u
  let Seq : Finset (Fin d) → Finset (Fin m) := fun K₀ ↦
    Finset.univ.filter fun s ↦ J s = K₀
  have hdisj_SF : Disjoint Skeep (F.biUnion Seq) := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
    rw [Finset.mem_biUnion] at hs2
    obtain ⟨K₀, hKF, hsK⟩ := hs2
    have hK : K₀ ⊆ Iᶜ ∧ K₀.card = u := (Finset.mem_filter.mp hKF).2
    have hJs : J s = K₀ := (Finset.mem_filter.mp hsK).2
    rcases (Finset.mem_filter.mp hs1).2 with hsp | ⟨_, hge⟩
    · exact not_splitsSet_of_subset_compl (hJs ▸ hK.1) hsp
    · rw [hJs, hK.2] at hge
      omega
  have hunion_SF : Skeep ∪ F.biUnion Seq = Finset.univ := by
    ext s
    simp only [Skeep, F, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_image, iff_true]
    rcases hJcond s with hsp | ⟨hsub, hge⟩
    · exact Or.inl (Or.inl hsp)
    · rcases eq_or_lt_of_le hge with heq | hlt
      · exact Or.inr ⟨J s, ⟨⟨s, rfl⟩, hsub, heq.symm⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨hsub, hlt⟩)
  have hpw_SF : Set.PairwiseDisjoint (F : Set (Finset (Fin d))) Seq := fun K₁ _ K₂ _ hne ↦
    Finset.disjoint_left.mpr fun s hs1 hs2 ↦
      hne ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)
  have hpart_card : Skeep.card + ∑ K₀ ∈ F, (Seq K₀).card = m := by
    rw [← Finset.card_biUnion hpw_SF, ← Finset.card_union_of_disjoint hdisj_SF, hunion_SF,
      Finset.card_univ, Fintype.card_fin]
  let term : Fin m → (∀ i, X i) → K := fun s x ↦ a s (fun i ↦ x i.val) * b s (fun i ↦ x i.val)
  have hW_split : W = (∑ s ∈ Skeep, term s) + ∑ K₀ ∈ F, ∑ s ∈ Seq K₀, term s := by
    funext x
    rw [hsum x, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp_rw [Finset.sum_apply, term]
    rw [← Finset.sum_biUnion hpw_SF, ← Finset.sum_union hdisj_SF, hunion_SF]
  have hkeep_decomp : HasRefinedDecomp I (∑ s ∈ Skeep, term s) (u + 1) Skeep.card := by
    have h1 := hasRefinedDecomp_sum Skeep term (u := u + 1) (fun _ ↦ 1) fun s hs ↦
      ⟨1, le_rfl, fun _ ↦ J s, fun _ ↦ hJne s, fun _ ↦ hJprop s,
        fun _ ↦ (Finset.mem_filter.mp hs).2, fun _ ↦ a s, fun _ ↦ b s,
        fun x ↦ by simp [term]⟩
    simpa using h1
  have hK_decomp : ∀ K₀ ∈ F,
      HasRefinedDecomp I (∑ s ∈ Seq K₀, term s) (u + 1) ((Seq K₀).card * (L + M)) := by
    intro K₀ hKF
    have hKsub : K₀ ⊆ Iᶜ := (Finset.mem_filter.mp hKF).2.1
    have hKcard : K₀.card = u := (Finset.mem_filter.mp hKF).2.2
    have hI_sub_Kc : I ⊆ K₀ᶜ := fun p hp ↦
      Finset.mem_compl.mpr fun hpK ↦ Finset.mem_compl.mp (hKsub hpK) hp
    have hi0Kc : i0 ∈ K₀ᶜ := hI_sub_Kc hiI
    have hIc_eq : Iᶜ.card = d - I.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hKc_card : K₀ᶜ.card = d - u := by
      rw [Finset.card_compl, Fintype.card_fin, hKcard]
    have hKc_gt_I : I.card < K₀ᶜ.card := by omega
    have hKc_le : K₀ᶜ.card ≤ d - 1 := by omega
    have hKc_2 : 2 ≤ K₀ᶜ.card := by omega
    let eS : Fin (Seq K₀).card ≃ Seq K₀ :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (Seq K₀))).symm
    let aK : Fin (Seq K₀).card → (∀ i : K₀, X i.val) → K := fun idx y ↦
      a (eS idx).val (fun i ↦ y ⟨i.val, by
        have hs : J (eS idx).val = K₀ := (Finset.mem_filter.mp (eS idx).property).2
        simpa [hs] using i.property⟩)
    let bK : Fin (Seq K₀).card → (∀ i : ↥K₀ᶜ, X i.val) → K := fun idx z ↦
      b (eS idx).val (fun i ↦ z ⟨i.val, Finset.mem_compl.mpr (by
        have hs : J (eS idx).val = K₀ := (Finset.mem_filter.mp (eS idx).property).2
        simpa [hs] using Finset.mem_compl.mp i.property)⟩)
    have hTK_eq : ∀ x, (∑ s ∈ Seq K₀, term s) x =
        ∑ idx : Fin (Seq K₀).card, aK idx (fun i ↦ x i.val) * bK idx (fun i ↦ x i.val) := fun x ↦ by
      rw [Finset.sum_apply, ← Finset.sum_coe_sort (Seq K₀), ← Equiv.sum_comp eS]
    obtain ⟨r, hr, pPt, c, hinterp⟩ := exists_interpolating_basis aK
    let U : Fin r → (∀ i : ↥K₀ᶜ, X i.val) → K := fun v z ↦
      ∑ idx : Fin (Seq K₀).card, aK idx (pPt v) * bK idx z
    have hTK_interp : (∑ s ∈ Seq K₀, term s) =
        ∑ v : Fin r, fun x ↦ c v (fun i ↦ x i.val) * U v (fun i ↦ x i.val) := by
      funext x
      rw [hTK_eq x, Finset.sum_apply]
      have h1 : ∀ idx : Fin (Seq K₀).card,
          aK idx (fun i ↦ x i.val) * bK idx (fun i ↦ x i.val) =
            ∑ v : Fin r, c v (fun i ↦ x i.val) * (aK idx (pPt v) * bK idx (fun i ↦ x i.val)) :=
        fun idx ↦ by
          rw [hinterp idx (fun i ↦ x i.val), Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum]
    let pCompl : Fin r → ∀ i : ↥(K₀ᶜ)ᶜ, X i.val := fun v i ↦
      pPt v ⟨i.val, by simpa using i.property⟩
    have hU_pr : ∀ v : Fin r, Function.partitionRank (U v) ≤ L + M := fun v ↦ by
      have hU_eq : U v =
          (fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ W (mergeSubset K₀ᶜ (pCompl v) z)) +
          ∑ s ∈ Finset.univ \ Seq K₀,
            fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ -term s (mergeSubset K₀ᶜ (pCompl v) z) := by
        funext z
        have hmerge_sum : W (mergeSubset K₀ᶜ (pCompl v) z) =
            U v z + ∑ s ∈ Finset.univ \ Seq K₀, term s (mergeSubset K₀ᶜ (pCompl v) z) := by
          rw [hsum (mergeSubset K₀ᶜ (pCompl v) z)]
          have hsub : Seq K₀ ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hsub, add_comm]
          congr 1
          have hTK_m : (∑ s ∈ Seq K₀, term s) (mergeSubset K₀ᶜ (pCompl v) z) = U v z := by
            rw [hTK_eq]
            refine Finset.sum_congr rfl fun idx _ ↦ congrArg₂ (· * ·) ?_ ?_
            · have hp_eq : (fun i : K₀ ↦ mergeSubset K₀ᶜ (pCompl v) z i.val) = pPt v :=
                funext fun i ↦ mergeSubset_compl K₀ᶜ (pCompl v) z ⟨i.val, by simp⟩
              exact congrArg (aK idx) hp_eq
            · exact congrArg (bK idx) (funext fun i ↦ mergeSubset_mem K₀ᶜ (pCompl v) z i)
          simpa [Finset.sum_apply] using hTK_m
        rw [Pi.add_apply, Finset.sum_apply, hmerge_sum, Finset.sum_neg_distrib]
        ring
      have hpr1 : Function.partitionRank
          (fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ W (mergeSubset K₀ᶜ (pCompl v) z)) ≤ L := by
        rw [partitionRank_mergeSubset_eq W K₀ᶜ hKc_2 (pCompl v)]
        exact hslice K₀ᶜ hi0Kc hKc_gt_I hKc_le (pCompl v)
      have hpr_neg : ∀ s ∈ Finset.univ \ Seq K₀,
          Function.IsPartitionRankOne
            (fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ -term s (mergeSubset K₀ᶜ (pCompl v) z)) := by
        intro s hs
        have hne : J s ≠ K₀ := fun heq ↦
          (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        rw [Function.isPartitionRankOne_iff_bipartition]
        let A : Set ↥K₀ᶜ := {i : ↥K₀ᶜ | i.val ∈ J s}
        have hAne_and_Ac : A.Nonempty ∧ Aᶜ.Nonempty := by
          rcases hJcond s with ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ | ⟨hsubJ, hgeJ⟩
          · have hq₁J : q₁ ∈ J s := (Finset.mem_inter.mp hq₁).1
            have hq₁I : q₁ ∈ I := (Finset.mem_inter.mp hq₁).2
            have hq₂Jc : q₂ ∈ (J s)ᶜ := (Finset.mem_inter.mp hq₂).1
            have hq₂I : q₂ ∈ I := (Finset.mem_inter.mp hq₂).2
            refine ⟨⟨⟨q₁, hI_sub_Kc hq₁I⟩, hq₁J⟩, ⟨⟨q₂, hI_sub_Kc hq₂I⟩, ?_⟩⟩
            exact Finset.mem_compl.mp hq₂Jc
          · have hnot_sub : ¬ J s ⊆ K₀ := fun hsubK ↦
              hne (Finset.eq_of_subset_of_card_le hsubK (hKcard ▸ hgeJ))
            obtain ⟨q₁, hq₁J, hq₁nK⟩ := Finset.not_subset.mp hnot_sub
            have hi0nJ : i0 ∉ J s := fun hi0J ↦ Finset.mem_compl.mp (hsubJ hi0J) hiI
            exact ⟨⟨⟨q₁, Finset.mem_compl.mpr hq₁nK⟩, hq₁J⟩, ⟨⟨i0, hi0Kc⟩, hi0nJ⟩⟩
        refine ⟨A, hAne_and_Ac.1, hAne_and_Ac.2,
          fun w ↦ -(a s fun p ↦ if hp : p.val ∈ K₀ᶜ then w ⟨⟨p.val, hp⟩, p.property⟩
            else pCompl v ⟨p.val, Finset.mem_compl.mpr hp⟩),
          fun w ↦ b s fun p ↦ if hp : p.val ∈ K₀ᶜ then
              w ⟨⟨p.val, hp⟩, Finset.mem_compl.mp p.property⟩
            else pCompl v ⟨p.val, Finset.mem_compl.mpr hp⟩,
          fun z ↦ ?_⟩
        dsimp only [term]
        rw [neg_mul]
        refine congrArg Neg.neg (congrArg₂ (· * ·) ?_ ?_)
        · refine congrArg (a s) (funext fun p ↦ ?_)
          unfold mergeSubset
          split_ifs
          · rfl
          · rfl
        · refine congrArg (b s) (funext fun p ↦ ?_)
          unfold mergeSubset
          split_ifs
          · rfl
          · rfl
      have hpr2 : Function.partitionRank (∑ s ∈ Finset.univ \ Seq K₀,
          fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ -term s (mergeSubset K₀ᶜ (pCompl v) z)) ≤ M := by
        have hsum_le := Function.partitionRank_sum_le (Finset.univ \ Seq K₀)
          (fun s z ↦ -term s (mergeSubset K₀ᶜ (pCompl v) z))
        have h1 : ∑ s ∈ Finset.univ \ Seq K₀,
            Function.partitionRank
              (fun z : ∀ i : ↥K₀ᶜ, X i.val ↦ -term s (mergeSubset K₀ᶜ (pCompl v) z)) ≤
            (Finset.univ \ Seq K₀).card := by
          calc _ ≤ ∑ _s ∈ Finset.univ \ Seq K₀, 1 :=
                Finset.sum_le_sum fun s hs ↦ (hpr_neg s hs).hasPartitionRankLe_one.partitionRank_le
            _ = (Finset.univ \ Seq K₀).card := by simp
        exact hsum_le.trans (h1.trans ((Finset.card_le_univ _).trans
          (by simpa [Fintype.card_fin] using hm)))
      rw [hU_eq]
      exact (Function.partitionRank_add_le _ _).trans (Nat.add_le_add hpr1 hpr2)
    have hU_decomp : ∀ v : Fin r,
        HasRefinedDecomp I (fun x ↦ c v (fun i ↦ x i.val) * U v (fun i ↦ x i.val))
          (u + 1) (L + M) := fun v ↦ by
      have hcardKc : 2 ≤ Fintype.card ↥K₀ᶜ := by rwa [Fintype.card_coe]
      obtain ⟨q, S, hq, hS, hUv⟩ := (Function.partitionRank_le_iff hcardKc).mp (hU_pr v)
      have hrew : (fun x : ∀ i : Fin d, X i ↦ c v (fun i ↦ x i.val) * U v (fun i ↦ x i.val)) =
          ∑ t : Fin q,
            fun x : ∀ i : Fin d, X i ↦ c v (fun i ↦ x i.val) * S t (fun i ↦ x i.val) := by
        funext x
        rw [hUv, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
      rw [hrew]
      have hterm_t : ∀ t : Fin q,
          HasRefinedDecomp I (fun x : ∀ i : Fin d, X i ↦
              c v (fun i ↦ x i.val) * S t (fun i ↦ x i.val))
            (u + 1) 1 := fun t ↦ by
        obtain ⟨A, hAne, hAcne, f, g, hfac⟩ :=
          Function.isPartitionRankOne_iff_bipartition.mp (hS t)
        let A' : Finset (Fin d) := K₀ᶜ.filter fun p ↦ ∃ hp : p ∈ K₀ᶜ, (⟨p, hp⟩ : ↥K₀ᶜ) ∈ A
        let B' : Finset (Fin d) := K₀ᶜ.filter fun p ↦ ∃ hp : p ∈ K₀ᶜ, (⟨p, hp⟩ : ↥K₀ᶜ) ∉ A
        have hA'ne : A'.Nonempty := by
          obtain ⟨⟨p, hp⟩, hpA⟩ := hAne
          exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp, hpA⟩⟩
        have hB'ne : B'.Nonempty := by
          obtain ⟨⟨p, hp⟩, hnpA⟩ := hAcne
          exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp, hnpA⟩⟩
        have hdisjKA' : Disjoint K₀ A' := Finset.disjoint_left.mpr fun p hpK hpA' ↦
          Finset.mem_compl.mp (Finset.mem_filter.mp hpA').1 hpK
        have hdisjKB' : Disjoint K₀ B' := Finset.disjoint_left.mpr fun p hpK hpB' ↦
          Finset.mem_compl.mp (Finset.mem_filter.mp hpB').1 hpK
        have hcompl_KA' : (K₀ ∪ A')ᶜ = B' := by
          ext p
          rw [Finset.mem_compl, Finset.mem_union]
          simp only [A', B', Finset.mem_filter]
          constructor
          · intro hn
            have hpKc : p ∈ K₀ᶜ := Finset.mem_compl.mpr fun hpK ↦ hn (Or.inl hpK)
            exact ⟨hpKc, hpKc, fun hpA ↦ hn (Or.inr ⟨hpKc, hpKc, hpA⟩)⟩
          · rintro ⟨hpKc, _, hnpA⟩ (hpK | ⟨_, _, hpA⟩)
            · exact Finset.mem_compl.mp hpKc hpK
            · exact hnpA hpA
        have hcompl_KB' : (K₀ ∪ B')ᶜ = A' := by
          ext p
          rw [Finset.mem_compl, Finset.mem_union]
          simp only [A', B', Finset.mem_filter]
          constructor
          · intro hn
            have hpKc : p ∈ K₀ᶜ := Finset.mem_compl.mpr fun hpK ↦ hn (Or.inl hpK)
            exact ⟨hpKc, hpKc, Classical.not_not.mp fun hnpA ↦ hn (Or.inr ⟨hpKc, hpKc, hnpA⟩)⟩
          · rintro ⟨hpKc, _, hpA⟩ (hpK | ⟨_, _, hnpA⟩)
            · exact Finset.mem_compl.mp hpKc hpK
            · exact hnpA hpA
        have hKA'_prop : K₀ ∪ A' ≠ Finset.univ := fun huniv ↦ by
          obtain ⟨p, hpB⟩ := hB'ne
          exact Finset.mem_compl.mp (hcompl_KA'.symm ▸ hpB) (huniv ▸ Finset.mem_univ p)
        have hKB'_prop : K₀ ∪ B' ≠ Finset.univ := fun huniv ↦ by
          obtain ⟨p, hpA⟩ := hA'ne
          exact Finset.mem_compl.mp (hcompl_KB'.symm ▸ hpA) (huniv ▸ Finset.mem_univ p)
        by_cases honlyA : (A' ∩ I).Nonempty ∧ ¬ (B' ∩ I).Nonempty
        · have hBI : B' ∩ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp honlyA.2
          have hB'sub : B' ⊆ Iᶜ := fun p hpB ↦ Finset.mem_compl.mpr fun hpI ↦
            Finset.notMem_empty p (hBI ▸ Finset.mem_inter.mpr ⟨hpB, hpI⟩)
          have hKB'card : u + 1 ≤ (K₀ ∪ B').card := by
            rw [Finset.card_union_of_disjoint hdisjKB', hKcard]
            have hbpos := hB'ne.card_pos
            omega
          refine ⟨1, le_rfl, fun _ ↦ K₀ ∪ B',
            fun _ ↦ hB'ne.mono Finset.subset_union_right, fun _ ↦ hKB'_prop,
            fun _ ↦ Or.inr ⟨Finset.union_subset hKsub hB'sub, hKB'card⟩,
            fun _ u1 ↦ c v (fun i ↦ u1 ⟨i.val, Finset.mem_union_left _ i.property⟩) *
              g (fun p ↦ u1 ⟨p.val.val, Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩)⟩),
            fun _ u2 ↦ f (fun p ↦ u2 ⟨p.val.val, by
              rw [hcompl_KB']
              exact Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩),
            fun x ↦ ?_⟩
          simp only [Fin.sum_univ_one, hfac]
          ring
        · have hcond_KA' : SplitsSet I (K₀ ∪ A') ∨ (K₀ ∪ A' ⊆ Iᶜ ∧ u + 1 ≤ (K₀ ∪ A').card) := by
            by_cases hAI : (A' ∩ I).Nonempty
            · have hBI : (B' ∩ I).Nonempty := Classical.not_not.mp fun hnB ↦ honlyA ⟨hAI, hnB⟩
              refine Or.inl ⟨hAI.mono (Finset.inter_subset_inter_right Finset.subset_union_right),
                ?_⟩
              rwa [hcompl_KA']
            · have hAI_emp : A' ∩ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAI
              have hA'sub : A' ⊆ Iᶜ := fun p hpA ↦ Finset.mem_compl.mpr fun hpI ↦
                Finset.notMem_empty p (hAI_emp ▸ Finset.mem_inter.mpr ⟨hpA, hpI⟩)
              have hKA'card : u + 1 ≤ (K₀ ∪ A').card := by
                rw [Finset.card_union_of_disjoint hdisjKA', hKcard]
                have hapos := hA'ne.card_pos
                omega
              exact Or.inr ⟨Finset.union_subset hKsub hA'sub, hKA'card⟩
          refine ⟨1, le_rfl, fun _ ↦ K₀ ∪ A',
            fun _ ↦ hA'ne.mono Finset.subset_union_right, fun _ ↦ hKA'_prop,
            fun _ ↦ hcond_KA',
            fun _ u1 ↦ c v (fun i ↦ u1 ⟨i.val, Finset.mem_union_left _ i.property⟩) *
              f (fun p ↦ u1 ⟨p.val.val, Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩)⟩),
            fun _ u2 ↦ g (fun p ↦ u2 ⟨p.val.val, by
              rw [hcompl_KA']
              exact Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩),
            fun x ↦ ?_⟩
          simp only [Fin.sum_univ_one, hfac, mul_assoc]
      have hsum_t := hasRefinedDecomp_sum (Finset.univ : Finset (Fin q))
        (fun t x ↦ c v (fun i ↦ x i.val) * S t (fun i ↦ x i.val)) (fun _ ↦ 1)
        fun t _ ↦ hterm_t t
      exact hasRefinedDecomp_mono (by simpa using hq) hsum_t
    rw [hTK_interp]
    have hsum_v := hasRefinedDecomp_sum (Finset.univ : Finset (Fin r))
      (fun v x ↦ c v (fun i ↦ x i.val) * U v (fun i ↦ x i.val)) (fun _ ↦ L + M)
      fun v _ ↦ hU_decomp v
    refine hasRefinedDecomp_mono ?_ hsum_v
    simpa using Nat.mul_le_mul_right (L + M) hr
  rw [hW_split]
  have hF_decomp := hasRefinedDecomp_sum F (fun K₀ ↦ ∑ s ∈ Seq K₀, term s)
    (fun K₀ ↦ (Seq K₀).card * (L + M)) hK_decomp
  refine hasRefinedDecomp_mono ?_ (hasRefinedDecomp_add hkeep_decomp hF_decomp)
  calc Skeep.card + ∑ K₀ ∈ F, (Seq K₀).card * (L + M)
      ≤ Skeep.card * (L + M + 1) + ∑ K₀ ∈ F, (Seq K₀).card * (L + M + 1) := by
        refine Nat.add_le_add
          (Nat.le_mul_of_pos_right _ (by omega))
          (Finset.sum_le_sum fun K₀ _ ↦ Nat.mul_le_mul_left _ (by omega))
    _ = (Skeep.card + ∑ K₀ ∈ F, (Seq K₀).card) * (L + M + 1) := by
        rw [← Finset.sum_mul, add_mul]
    _ = m * (L + M + 1) := by rw [hpart_card]
    _ ≤ M * (L + M + 1) := Nat.mul_le_mul_right (L + M + 1) hm

private lemma hasRefinedDecomp_full {d : ℕ} (hd : 3 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Finite (X i)]
    {I : Finset (Fin d)} (hiI : (⟨0, by omega⟩ : Fin d) ∈ I)
    (hI2 : 2 ≤ I.card) (hId : I.card ≤ d - 1)
    (W : (∀ i : Fin d, X i) → K) {M₀ L : ℕ}
    (hW : Function.partitionRank W ≤ M₀)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card < J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice W J y) ≤ L) :
    HasRefinedDecomp I W Iᶜ.card (contractionBound (d - I.card - 1) M₀ L) := by
  have hIc_eq : Iᶜ.card = d - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hIc_pos : 1 ≤ Iᶜ.card := by omega
  have hiter : ∀ t : ℕ, t ≤ Iᶜ.card - 1 → ∀ M : ℕ,
      HasRefinedDecomp I W (Iᶜ.card - t) M →
      HasRefinedDecomp I W Iᶜ.card (contractionBound t M L) := by
    intro t ht
    induction t with
    | zero =>
      intro M hM
      simpa [contractionBound] using hM
    | succ t ih =>
      intro M hM
      have hu1 : 1 ≤ Iᶜ.card - (t + 1) := by omega
      have hu_lt : Iᶜ.card - (t + 1) < Iᶜ.card := by omega
      have hstep := hasRefinedDecomp_step hd hiI hI2 W hu1 hu_lt hslice hM
      rw [show Iᶜ.card - (t + 1) + 1 = Iᶜ.card - t by omega] at hstep
      rw [contractionBound_step_eq]
      exact ih (by omega) (M * (L + M + 1)) hstep
  have hinit := hasRefinedDecomp_one_of_partitionRank (by omega) I W hW
  rw [show (1 : ℕ) = Iᶜ.card - (d - I.card - 1) by omega] at hinit
  exact hiter (d - I.card - 1) (by omega) M₀ hinit

/-- **Multi-coordinate contraction linear dependence**: if `W` has partition rank at most `M₀` and
every `0`-anchored slice on `I.card < J.card ≤ d - 1` has partition rank at most `L`, then for
`N = contractionBound (d - I.card - 1) M₀ L` and any `N + 1` complementary tuples `w`, some nonzero
linear combination of the slices `subTensorSlice W I (w t)` has partition rank at most
`N * (N + 1)`. -/
theorem contraction_linear_combination_partitionRank {d : ℕ} (hd : 3 ≤ d)
    {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Finite (X i)]
    {I : Finset (Fin d)} (hiI : (⟨0, by omega⟩ : Fin d) ∈ I)
    (hI2 : 2 ≤ I.card) (hId : I.card ≤ d - 1)
    (W : (∀ i : Fin d, X i) → K) {M₀ L : ℕ}
    (hW : Function.partitionRank W ≤ M₀)
    (hslice : ∀ (J : Finset (Fin d)), (⟨0, by omega⟩ : Fin d) ∈ J →
      I.card < J.card → J.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Jᶜ, X i.val, Function.partitionRank (subTensorSlice W J y) ≤ L)
    (w : Fin (contractionBound (d - I.card - 1) M₀ L + 1) → ∀ j : ↥Iᶜ, X j.val) :
    ∃ c : Fin (contractionBound (d - I.card - 1) M₀ L + 1) → K,
      c ≠ 0 ∧
      Function.partitionRank
        (∑ t : Fin (contractionBound (d - I.card - 1) M₀ L + 1),
          c t • subTensorSlice W I (w t)) ≤
        contractionBound (d - I.card - 1) M₀ L *
          (contractionBound (d - I.card - 1) M₀ L + 1) := by
  classical
  revert w
  set N := contractionBound (d - I.card - 1) M₀ L
  intro w
  obtain ⟨m, hm, J, _, _, hJcond, a, b, hsum⟩ :=
    hasRefinedDecomp_full hd hiI hI2 hId W hW hslice
  let M₁ : Finset (Fin m) := Finset.univ.filter fun s ↦ J s = Iᶜ
  let M₂ : Finset (Fin m) := Finset.univ.filter fun s ↦ J s ≠ Iᶜ
  have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun s hs1 hs2 ↦
    (Finset.mem_filter.mp hs2).2 (Finset.mem_filter.mp hs1).2
  have hunion : M₁ ∪ M₂ = Finset.univ := by
    ext s
    simp [M₁, M₂, em]
  let Lmap : (Fin (N + 1) → K) →ₗ[K] (M₁ → K) :=
    { toFun := fun c s ↦ ∑ t : Fin (N + 1),
        c t * a s.val (fun i ↦ w t ⟨i.val, (Finset.mem_filter.mp s.property).2 ▸ i.property⟩)
      map_add' := fun c₁ c₂ ↦ by
        ext s
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext s
        simp [mul_assoc, Finset.mul_sum] }
  have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker Lmap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Lmap
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hrange_le : Module.finrank K (LinearMap.range Lmap) ≤ M₁.card := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range Lmap)
    have hM₁_le : M₁.card ≤ N :=
      (Finset.card_le_univ _).trans (by simpa [Fintype.card_fin] using hm)
    omega
  have hker_ne : LinearMap.ker Lmap ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc_ne, ?_⟩
  let Fsum : (∀ i : I, X i.val) → K :=
    fun z ↦ ∑ t : Fin (N + 1), c t * W (mergeSubset I (w t) z)
  have htoFin : toFinSlice I Fsum =
      ∑ t : Fin (N + 1), c t • subTensorSlice W I (w t) := by
    funext u
    rw [Finset.sum_apply]
    dsimp only [toFinSlice, Fsum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (c t * ·) ?_
    have hcongr := congrFun (toFinSlice_mergeSubset W I (w t)) u
    dsimp only [toFinSlice] at hcongr
    exact hcongr
  rw [← htoFin, partitionRank_toFinSlice_eq I hI2]
  let piece : Fin m → Fin (N + 1) → (∀ i : I, X i.val) → K := fun s t z ↦
    c t * (a s (fun i ↦ mergeSubset I (w t) z i.val) * b s (fun i ↦ mergeSubset I (w t) z i.val))
  have hFsum_clean : Fsum = ∑ s ∈ M₂, ∑ t : Fin (N + 1), piece s t := by
    funext z
    simp only [Fsum, Finset.sum_apply, piece]
    simp_rw [hsum, Finset.mul_sum]
    rw [Finset.sum_comm, ← hunion, Finset.sum_union hdisj]
    have hM₁_zero : ∑ s ∈ M₁, ∑ t : Fin (N + 1),
        c t * (a s (fun i ↦ mergeSubset I (w t) z i.val) *
          b s (fun i ↦ mergeSubset I (w t) z i.val)) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hJs : J s = Iᶜ := (Finset.mem_filter.mp hs).2
      let bz : K := b s (fun i ↦ z ⟨i.val, by
        have hni : i.val ∉ Iᶜ := hJs ▸ Finset.mem_compl.mp i.property
        exact Classical.not_not.mp (Finset.mem_compl.not.mp hni)⟩)
      have hterm_eq : ∀ t : Fin (N + 1),
          c t * (a s (fun i ↦ mergeSubset I (w t) z i.val) *
            b s (fun i ↦ mergeSubset I (w t) z i.val)) =
          (c t * a s (fun i ↦ w t ⟨i.val, hJs ▸ i.property⟩)) * bz := fun t ↦ by
        rw [← mul_assoc]
        refine congrArg₂ (· * ·) (congrArg (c t * ·) ?_) ?_
        · exact congrArg (a s)
            (funext fun i ↦ mergeSubset_compl I (w t) z ⟨i.val, hJs ▸ i.property⟩)
        · refine congrArg (b s) (funext fun i ↦ ?_)
          have hiI' : i.val ∈ I :=
            Classical.not_not.mp
              (Finset.mem_compl.not.mp (hJs ▸ Finset.mem_compl.mp i.property))
          exact mergeSubset_mem I (w t) z ⟨i.val, hiI'⟩
      simp_rw [hterm_eq, ← Finset.sum_mul]
      have hzero : ∑ t : Fin (N + 1), c t * a s (fun i ↦ w t ⟨i.val, hJs ▸ i.property⟩) = 0 :=
        congrFun (LinearMap.mem_ker.mp hc_ker) ⟨s, hs⟩
      rw [hzero, zero_mul]
    rw [hM₁_zero, zero_add]
  rw [hFsum_clean]
  have hpiece_pr : ∀ s ∈ M₂, ∀ t : Fin (N + 1), Function.partitionRank (piece s t) ≤ 1 := by
    intro s hs t
    have hne : J s ≠ Iᶜ := (Finset.mem_filter.mp hs).2
    have hsp : SplitsSet I (J s) := by
      rcases hJcond s with h1 | ⟨hsub, hge⟩
      · exact h1
      · exfalso
        exact hne (Finset.eq_of_subset_of_card_le hsub hge)
    refine (Function.IsPartitionRankOne.hasPartitionRankLe_one ?_).partitionRank_le
    rw [Function.isPartitionRankOne_iff_bipartition]
    let A : Set I := {i : I | i.val ∈ J s}
    have hAne : A.Nonempty := by
      obtain ⟨p, hp⟩ := hsp.1
      exact ⟨⟨p, (Finset.mem_inter.mp hp).2⟩, (Finset.mem_inter.mp hp).1⟩
    have hAcne : Aᶜ.Nonempty := by
      obtain ⟨p, hp⟩ := hsp.2
      exact ⟨⟨p, (Finset.mem_inter.mp hp).2⟩, Finset.mem_compl.mp (Finset.mem_inter.mp hp).1⟩
    refine ⟨A, hAne, hAcne,
      fun u1 ↦ c t * a s (fun p ↦ if hp : p.val ∈ I then u1 ⟨⟨p.val, hp⟩, p.property⟩
        else w t ⟨p.val, Finset.mem_compl.mpr hp⟩),
      fun u2 ↦ b s (fun p ↦ if hp : p.val ∈ I then
          u2 ⟨⟨p.val, hp⟩, Finset.mem_compl.mp p.property⟩
        else w t ⟨p.val, Finset.mem_compl.mpr hp⟩),
      fun z ↦ ?_⟩
    dsimp only [piece]
    rw [mul_assoc]
    refine congrArg (c t * ·) (congrArg₂ (· * ·) ?_ ?_)
    · refine congrArg (a s) (funext fun p ↦ ?_)
      unfold mergeSubset
      split_ifs
      · rfl
      · rfl
    · refine congrArg (b s) (funext fun p ↦ ?_)
      unfold mergeSubset
      split_ifs
      · rfl
      · rfl
  have hM₂_le : M₂.card ≤ N :=
    (Finset.card_le_univ _).trans (by simpa [Fintype.card_fin] using hm)
  calc Function.partitionRank (∑ s ∈ M₂, ∑ t : Fin (N + 1), piece s t)
      ≤ ∑ s ∈ M₂, Function.partitionRank (∑ t : Fin (N + 1), piece s t) :=
        Function.partitionRank_sum_le M₂ _
    _ ≤ ∑ s ∈ M₂, ∑ t : Fin (N + 1), Function.partitionRank (piece s t) :=
        Finset.sum_le_sum fun s _ ↦ Function.partitionRank_sum_le Finset.univ _
    _ ≤ ∑ _s ∈ M₂, ∑ _t : Fin (N + 1), 1 :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t _ ↦ hpiece_pr s hs t
    _ = M₂.card * (N + 1) := by simp
    _ ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) hM₂_le

/-! ### 4. Subadditive rank-drop basis extraction -/

private lemma rk_sum_le {V : Type*} [AddCommMonoid V] (rk : V → ℕ) (hrk0 : rk 0 = 0)
    (hrk_add : ∀ x y, rk (x + y) ≤ rk x + rk y) {ι : Type*} (s : Finset ι) (f : ι → V) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hrk0]
  | insert a0 s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hrk_add _ _).trans (Nat.add_le_add_left ih _)

/-- **Subadditive rank-drop basis extraction**: given linearly independent vectors
`v : Fin (m + 1) → Fin s → K` over a field `K` and a subadditive scalar-nonincreasing functional
`rk : (Fin s → K) → ℕ` with `(m + 1) * q ≤ rk (v 0)` (`1 ≤ q`), there exist `r ≤ m` linearly
independent vectors `w` in `span(range v)` whose span contains every combination `∑ i, α i • v i`
satisfying `rk (∑ i, α i • v i) < q`. -/
theorem exists_linIndep_covering_bad_locus {K : Type u} [Field K] {s m q : ℕ}
    {v : Fin (m + 1) → Fin s → K} (hv : LinearIndependent K v)
    (rk : (Fin s → K) → ℕ) (hrk0 : rk 0 = 0)
    (hrk_add : ∀ x y, rk (x + y) ≤ rk x + rk y)
    (hrk_smul : ∀ (a : K) x, rk (a • x) ≤ rk x)
    (hhigh : (m + 1) * q ≤ rk (v 0)) (hq : 1 ≤ q) :
    ∃ (r : ℕ) (_ : r ≤ m) (w : Fin r → Fin s → K),
      LinearIndependent K w ∧
      (∀ j : Fin r, w j ∈ Submodule.span K (Set.range v)) ∧
      ∀ α : Fin (m + 1) → K,
        rk (∑ i : Fin (m + 1), α i • v i) < q →
        ∃ β : Fin r → K, ∑ i : Fin (m + 1), α i • v i = ∑ j : Fin r, β j • w j := by
  classical
  let V : Submodule K (Fin s → K) := Submodule.span K (Set.range v)
  have hfinV : Module.finrank K V = m + 1 := by
    simpa [V, Fintype.card_fin] using finrank_span_eq_card hv
  let Sbad : Set V := {x : V | rk x.val < q}
  set W : Submodule K V := Submodule.span K Sbad with hW_def
  let v0V : V := ⟨v 0, Submodule.subset_span ⟨0, rfl⟩⟩
  have hv0_not_W : v0V ∉ W := by
    intro hv0W
    obtain ⟨κ, g0, _, hg0_span, hg0_li⟩ :=
      exists_linearIndependent' K (fun p : Sbad ↦ (p : V))
    have hRangeEq : Set.range (fun p : Sbad ↦ (p : V)) = Sbad := by
      ext x
      simp
    rw [hRangeEq] at hg0_span
    have instFinK : Finite κ := hg0_li.finite
    have instFintypeK : Fintype κ := Fintype.ofFinite κ
    have hcard_le : Fintype.card κ ≤ m + 1 := by
      have h1 : Fintype.card κ = Module.finrank K W := by
        rw [hW_def, ← hg0_span, finrank_span_eq_card hg0_li]
      have h2 : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
      omega
    have hex_comb : ∀ u ∈ Submodule.span K (Set.range ((fun p : Sbad ↦ (p : V)) ∘ g0)),
        ∃ c : κ → K, u = ∑ k : κ, c k • (g0 k : V) := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨k0, rfl⟩
        exact ⟨Pi.single k0 1, by simp [Pi.single_apply]⟩
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        exact ⟨cx + cy, by simp [add_smul, Finset.sum_add_distrib]⟩
      · rintro a x _ ⟨cx, rfl⟩
        exact ⟨a • cx, by simp [mul_smul, Finset.smul_sum]⟩
    obtain ⟨c, hc⟩ := hex_comb v0V (by rwa [hg0_span, ← hW_def])
    have hv0_eq : v 0 = ∑ k : κ, c k • (g0 k).val.val := by
      have hval := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, SetLike.val_smul] using hval
    have hrk_le : rk (v 0) ≤ Fintype.card κ * (q - 1) := by
      rw [hv0_eq]
      calc rk (∑ k : κ, c k • (g0 k).val.val)
          ≤ ∑ k : κ, rk (c k • (g0 k).val.val) := rk_sum_le rk hrk0 hrk_add Finset.univ _
        _ ≤ ∑ k : κ, rk (g0 k).val.val := Finset.sum_le_sum fun k _ ↦ hrk_smul (c k) _
        _ ≤ ∑ _k : κ, (q - 1) := Finset.sum_le_sum fun k _ ↦ by
            have hlt : rk (g0 k).val.val < q := (g0 k).property
            omega
        _ = Fintype.card κ * (q - 1) := by simp
    have hbound : Fintype.card κ * (q - 1) ≤ (m + 1) * (q - 1) :=
      Nat.mul_le_mul_right (q - 1) hcard_le
    have hlt_strict : (m + 1) * (q - 1) < (m + 1) * q :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hW_ne : W ≠ ⊤ := fun htop ↦ hv0_not_W (htop ▸ Submodule.mem_top)
  have hW_finrank_lt : Module.finrank K W < m + 1 :=
    (Submodule.finrank_lt hW_ne).trans_eq hfinV
  let r := Module.finrank K W
  have hr_le : r ≤ m := by omega
  let bW : Module.Basis (Fin r) K W := Module.finBasis K W
  let w : Fin r → Fin s → K := fun j ↦ ((bW j : W) : V).val
  have hw_li : LinearIndependent K w := by
    have hliW : LinearIndependent K (fun j : Fin r ↦ (bW j : V)) :=
      bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact hliW.map' V.subtype (Submodule.ker_subtype V)
  refine ⟨r, hr_le, w, hw_li, fun j ↦ ((bW j : W) : V).property, fun α hα ↦ ?_⟩
  let xV : V := ⟨∑ i : Fin (m + 1), α i • v i,
    V.sum_mem fun i _ ↦ V.smul_mem (α i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hxW : xV ∈ W := Submodule.subset_span hα
  refine ⟨fun j ↦ bW.repr ⟨xV, hxW⟩ j, ?_⟩
  let φ : W →ₗ[K] (Fin s → K) := V.subtype.comp W.subtype
  have hrepr := congrArg φ (bW.sum_repr ⟨xV, hxW⟩).symm
  rw [map_sum] at hrepr
  simpa only [φ, LinearMap.comp_apply, Submodule.coe_subtype, map_smul, xV, w] using hrepr

end TensorRank.BlockElimination
