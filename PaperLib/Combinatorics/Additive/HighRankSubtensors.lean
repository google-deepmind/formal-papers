module

public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank

import PaperLib.Combinatorics.Additive.SubtensorRank.DisjointSubtensor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Karam's High-Rank Subtensor Pillar and Slice-to-Tensor-Rank Theorem

Formalizes two higher-order tensor rank theorems from T. Karam (2026), *High-rank subtensors of
high-rank tensors*, Advances in Combinatorics 2026:10 (`arXiv:2207.08030`):
1. **Disjoint-rank subtensors theorem** (Theorem 1.5, proved unconditionally under standard Lean
   axioms): for every tensor order `d ≥ 2`, high essential partition rank forces high disjoint
   partition rank via a monotone threshold `Λ_d : ℕ → ℕ` independent of the ground field and index
   set.
2. **Slice partition-rank to tensor-rank bound** (Proposition 11.4 / Corollary 11.8, proved
   unconditionally under standard Lean axioms): if an order-`d` tensor (`d ≥ 2`) over a field `K`
   and all of its intermediate subtensor slices of orders `2 ≤ |I| ≤ d - 1` have partition rank at
   most `l ≥ 1`, then its tensor rank is at most `(2 * l) ^ (2 ^ (d - 1)) ≤ (4 * l ^ 3) ^ (2 ^ d)`.

Also establishes three unmarked companion results under standard Lean axioms: the unconditional
`l = 1` equivalence `1 ≤ disjointPartitionRank T ↔ 1 ≤ essentialPartitionRank T` for all orders
`d ≥ 2`, failure of any disjoint-partition-rank lower bound in terms of ordinary `partitionRank`
alone, and failure of any tensor-rank upper bound in terms of `partitionRank` alone at order `3`
when the intermediate slice hypothesis is omitted.

## Main declarations

* `TensorRank.one_le_disjointPartitionRank_iff`
* `TensorRank.essentialPartitionRank_diagTensorTwo_eq_zero`,
  `TensorRank.disjointPartitionRank_diagTensorTwo_eq_zero`,
  `TensorRank.not_exists_disjointPartitionRank_of_partitionRank`
* `TensorRank.sliceIdentityThree`, `TensorRank.partitionRank_sliceIdentityThree_le_one`,
  `TensorRank.le_tensorRank_sliceIdentityThree`,
  `TensorRank.not_tensorRank_le_without_slice_bound`
* `TensorRank.karam_tensorRank_le_of_slice_partitionRank`
* `TensorRank.karam_disjointPartitionRank_of_essentialPartitionRank`
* `TensorRank.disjointRankMinorsBound`, `TensorRank.disjointRankMinorsBound_mono`,
  `TensorRank.le_disjointPartitionRank_of_disjointRankMinorsBound_le`
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank

/-! ### Unmarked base cases and hypothesis-sharpness counterexamples -/

section StandardAxiomsCases

/-- **Unconditional `l = 1` base case (`d ≥ 2`)**: for any commutative ring `K` and finite index
type `α`, an order-`d` tensor has disjoint partition rank at least `1` if and only if it has
essential partition rank at least `1`. -/
theorem one_le_disjointPartitionRank_iff {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommRing K]
    {α : Type v} [Finite α] (T : (Fin d → α) → K) :
    1 ≤ disjointPartitionRank T ↔ 1 ≤ essentialPartitionRank T := by
  refine ⟨fun h ↦ h.trans (disjointPartitionRank_le_essentialPartitionRank T), fun h ↦ ?_⟩
  by_contra hlt
  have hnot_diag : ¬ IsDiagSupported (-T) := by
    intro hdiag
    have hepr0 : essentialPartitionRank T ≤ 0 :=
      essentialPartitionRank_le_iff.mpr ⟨-T, hdiag, by simp⟩
    omega
  rw [isDiagSupported_iff] at hnot_diag
  push Not at hnot_diag
  obtain ⟨x, hinj, hneg_ne⟩ := hnot_diag
  have hx_ne : T x ≠ 0 := fun h0 ↦ hneg_ne (by simp [h0])
  classical
  let X : Fin d → Finset α := fun i ↦ {x i}
  have hdisj : Pairwise (Disjoint on X) := fun i j hij ↦ by
    simp only [Function.onFun, X, Finset.disjoint_singleton]
    exact fun heq ↦ hij (hinj heq)
  let x₀ : ∀ i : Fin d, X i := fun i ↦ ⟨x i, Finset.mem_singleton_self (x i)⟩
  let T_X : (∀ i : Fin d, X i) → K := fun z ↦ T (fun i ↦ (z i).val)
  have hTX_ne : T_X ≠ 0 := fun h0 ↦ hx_ne (congrFun h0 x₀)
  have hpr_pos : 1 ≤ Function.partitionRank T_X := by
    by_contra hpr0
    have hle0 : Function.partitionRank T_X ≤ 0 := by omega
    have hcard : 2 ≤ Fintype.card (Fin d) := by simpa using hd
    have hz : T_X = 0 :=
      hasPartitionRankLe_zero_iff.mp ((Function.partitionRank_le_iff hcard).mp hle0)
    exact hTX_ne hz
  have hdpr : 1 ≤ disjointPartitionRank T :=
    le_disjointPartitionRank_iff.mpr ⟨X, hdisj, hpr_pos⟩
  exact hlt hdpr

/-- The `m × m` diagonal identity tensor is diagonally supported, so its essential partition rank
is `0`. -/
theorem essentialPartitionRank_diagTensorTwo_eq_zero (m : ℕ) (K : Type u) [CommRing K] :
    essentialPartitionRank (diagTensorTwo m K) = 0 := by
  refine Nat.eq_zero_of_le_zero <| essentialPartitionRank_le_iff.mpr
    ⟨-diagTensorTwo m K, isDiagSupported_iff.mpr fun x hx ↦ ?_, by simp⟩
  have h01 : x 0 ≠ x 1 := fun h ↦ by
    have : (0 : Fin 2) = 1 := hx h
    exact Fin.zero_ne_one this
  simp [diagTensorTwo_apply, h01]

/-- The `m × m` diagonal identity tensor has disjoint partition rank `0`. -/
theorem disjointPartitionRank_diagTensorTwo_eq_zero (m : ℕ) (K : Type u) [CommRing K] :
    disjointPartitionRank (diagTensorTwo m K) = 0 :=
  Nat.eq_zero_of_le_zero <|
    (disjointPartitionRank_le_essentialPartitionRank (diagTensorTwo m K)).trans_eq
      (essentialPartitionRank_diagTensorTwo_eq_zero m K)

/-- **Necessity of `essentialPartitionRank`**: no threshold on ordinary `Function.partitionRank` can
force even `1 ≤ disjointPartitionRank`, since `diagTensorTwo m F` has partition rank `m` and
disjoint partition rank `0`. -/
theorem not_exists_disjointPartitionRank_of_partitionRank (F : Type u) [Field F] :
    ∀ M : ℕ, ∃ (m : ℕ) (T : (Fin 2 → Fin m) → F),
      M ≤ Function.partitionRank T ∧ disjointPartitionRank T = 0 := fun M ↦
  ⟨M, diagTensorTwo M F, (partitionRank_diagTensorTwo M F).symm.le,
    disjointPartitionRank_diagTensorTwo_eq_zero M F⟩

/-- Order-`3` tensor on `Fin (m + 1)` supported on the `0`-th first-coordinate slice as an
`(m + 1) × (m + 1)` identity matrix: `1` when `x 0 = 0 ∧ x 1 = x 2`, and `0` otherwise. -/
def sliceIdentityThree (m : ℕ) (R : Type u) [Zero R] [One R] : (Fin 3 → Fin (m + 1)) → R :=
  fun x ↦ if x 0 = 0 ∧ x 1 = x 2 then 1 else 0

lemma sliceIdentityThree_def (m : ℕ) (R : Type u) [Zero R] [One R] :
    sliceIdentityThree m R = fun x ↦ if x 0 = 0 ∧ x 1 = x 2 then 1 else 0 := by rfl

@[simp] lemma sliceIdentityThree_apply (m : ℕ) (R : Type u) [Zero R] [One R]
    (x : Fin 3 → Fin (m + 1)) :
    sliceIdentityThree m R x = if x 0 = 0 ∧ x 1 = x 2 then 1 else 0 := by rfl

/-- `sliceIdentityThree m R` factors across `{0}` and `{1, 2}`, hence has partition rank at most
`1`. -/
theorem partitionRank_sliceIdentityThree_le_one (m : ℕ) (R : Type u) [CommSemiring R] :
    Function.partitionRank (sliceIdentityThree m R) ≤ 1 := by
  have hpr1 : Function.IsPartitionRankOne (sliceIdentityThree m R) := by
    rw [isPartitionRankOne_fin_iff]
    refine ⟨{0}, ⟨0, Finset.mem_singleton_self 0⟩, by decide,
      fun a ↦ if a ⟨0, Finset.mem_singleton_self 0⟩ = 0 then 1 else 0,
      fun b ↦ if b ⟨1, by decide⟩ = b ⟨2, by decide⟩ then 1 else 0, fun x ↦ ?_⟩
    by_cases h0 : x 0 = 0 <;> by_cases h12 : x 1 = x 2 <;>
      simp [sliceIdentityThree_apply, h0, h12]
  rw [Function.partitionRank_le_iff (by decide : 2 ≤ Fintype.card (Fin 3)),
    hasPartitionRankLe_fin_iff (by decide : 2 ≤ 3)]
  exact ⟨![sliceIdentityThree m R], fun j ↦ by fin_cases j; exact hpr1, by simp⟩

/-- Over any field `F`, `sliceIdentityThree m F` has tensor rank at least `m + 1`, witnessed by its
order-`2` slice along `I = {1, 2}` at `x 0 = 0`. -/
theorem le_tensorRank_sliceIdentityThree (m : ℕ) (F : Type u) [Field F] :
    m + 1 ≤ tensorRank (sliceIdentityThree m F) := by
  let I : Finset (Fin 3) := {1, 2}
  have hI_ne : I.Nonempty := ⟨1, by simp [I]⟩
  have hI_card : I.card = 2 := by decide
  let y : ∀ _ : ↥Iᶜ, Fin (m + 1) := fun _ ↦ 0
  have hslice_le := tensorRank_subTensorSlice_le (sliceIdentityThree m F) I hI_ne y
  let castDom : (Fin 2 → Fin (m + 1)) → ∀ j : Fin I.card, Fin (m + 1) :=
    fun z j ↦ z (Fin.cast hI_card j)
  have hpull : tensorRank (fun z : Fin 2 → Fin (m + 1) ↦
        subTensorSlice (sliceIdentityThree m F) I y (castDom z)) ≤
      tensorRank (subTensorSlice (sliceIdentityThree m F) I y) := by
    have hcast_tr : ∀ (k : ℕ) (hk : k = 2) (S : (Fin k → Fin (m + 1)) → F),
        tensorRank (fun z : Fin 2 → Fin (m + 1) ↦ S (fun j ↦ z (Fin.cast hk j))) =
          tensorRank S := by
      rintro _ rfl _; rfl
    exact (hcast_tr I.card hI_card (subTensorSlice (sliceIdentityThree m F) I y)).le
  have henum : (I.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 3) = 1 ∧
      (I.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 3) = 2 := by
    set a₀ : Fin 3 := I.orderEmbOfFin rfl ⟨0, by decide⟩
    set a₁ : Fin 3 := I.orderEmbOfFin rfl ⟨1, by decide⟩
    have hm₀ : a₀ ∈ I := Finset.orderEmbOfFin_mem I rfl ⟨0, by decide⟩
    have hm₁ : a₁ ∈ I := Finset.orderEmbOfFin_mem I rfl ⟨1, by decide⟩
    have hlt : a₀ < a₁ := (I.orderEmbOfFin rfl).strictMono (by decide)
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hm₀ hm₁
    rcases hm₀ with ha₀ | ha₀ <;> rcases hm₁ with ha₁ | ha₁ <;> simp_all
  have henum0 := henum.1
  have henum1 := henum.2
  have hpull_eq : (fun z : Fin 2 → Fin (m + 1) ↦
      subTensorSlice (sliceIdentityThree m F) I y (castDom z)) = diagTensorTwo (m + 1) F := by
    ext z
    rw [subTensorSlice_apply, sliceIdentityThree_apply, diagTensorTwo_apply]
    have h0compl : (0 : Fin 3) ∈ Iᶜ := by decide
    have hm0 : subTensorMerge (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y (castDom z) 0 = 0 :=
      subTensorMerge_compl (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y (castDom z) ⟨0, h0compl⟩
    have hm1 : subTensorMerge (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y (castDom z) 1 = z 0 := by
      have key := subTensorMerge_orderEmb (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y
        (castDom z) ⟨0, by decide⟩
      simpa [henum0, castDom] using key
    have hm2 : subTensorMerge (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y (castDom z) 2 = z 1 := by
      have key := subTensorMerge_orderEmb (X := fun _ : Fin 3 ↦ Fin (m + 1)) I y
        (castDom z) ⟨1, by decide⟩
      simpa [henum1, castDom] using key
    simp [hm0, hm1, hm2]
  have hdiag_tr : tensorRank (diagTensorTwo (m + 1) F) = m + 1 := by
    rw [← partitionRank_two_eq_tensorRank, partitionRank_diagTensorTwo]
  rw [hpull_eq, hdiag_tr] at hpull
  exact hpull.trans hslice_le

/-- **Necessity of the subtensor-slice bound**: without bounding order-`2` subtensor slices,
`Function.partitionRank T ≤ 1` at order `3` does not imply `tensorRank T ≤ (4 * 1 ^ 3) ^ (2 ^ 3)`.
-/
theorem not_tensorRank_le_without_slice_bound (F : Type u) [Field F] :
    ∃ (m : ℕ) (T : (Fin 3 → Fin (m + 1)) → F),
      Function.partitionRank T ≤ 1 ∧ (4 * 1 ^ 3) ^ (2 ^ 3) < tensorRank T := by
  let B := (4 * 1 ^ 3) ^ (2 ^ 3)
  refine ⟨B, sliceIdentityThree B F, partitionRank_sliceIdentityThree_le_one B F, ?_⟩
  have hle := le_tensorRank_sliceIdentityThree B F
  omega

end StandardAxiomsCases

/-! ### Proof of Karam's slice partition-rank to tensor-rank bound -/

section SlicePartitionToTensorRank

private lemma exists_interpolating_basis {K : Type u} [Field K] {Y : Type v} [Finite Y]
    {m : ℕ} (b : Fin m → Y → K) :
    ∃ (r : ℕ) (_ : r ≤ m) (y : Fin r → Y) (c : Fin r → Y → K),
      ∀ (s : Fin m) (x : Y), b s x = ∑ u : Fin r, b s (y u) * c u x := by
  classical
  have _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨κ, g0, hg0_inj, hg0_span, hg0_li⟩ := exists_linearIndependent' K b
  have _ : Fintype κ := Fintype.ofInjective g0 hg0_inj
  let r := Fintype.card κ
  have hr : r ≤ m := (Fintype.card_le_of_injective g0 hg0_inj).trans_eq (Fintype.card_fin m)
  let e0 : Fin r ≃ κ := (Fintype.equivFin κ).symm
  let e : Fin r → Y → K := fun j ↦ b (g0 (e0 j))
  have he_li : LinearIndependent K e := hg0_li.comp e0 e0.injective
  have he_range : Set.range e = Set.range (b ∘ g0) := by
    ext f; simp only [Set.mem_range, e, Function.comp]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e0 j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e0.symm k, by simpa using hk⟩⟩
  let M : Matrix (Fin r) Y K := Matrix.of fun j y ↦ e j y
  have hM_row : LinearIndependent K M.row := he_li
  have hM_rk : M.rank = r := by simpa using hM_row.rank_matrix
  obtain ⟨ι, f0, hf0_inj, hf0_span, hf0_li⟩ := exists_linearIndependent' K M.col
  have _ : Fintype ι := Fintype.ofInjective f0 hf0_inj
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
    rw [he_range, hg0_span]; exact Submodule.subset_span ⟨s, rfl⟩
  let P : Submodule K (Y → K) :=
    { carrier := {f : Y → K | ∀ x, f x = ∑ u : Fin r, f (y u) * c u x}
      add_mem' := fun hf hg x ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hf x, ← hg x]
      zero_mem' := fun x ↦ by simp
      smul_mem' := fun a f hf x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hf x] }
  have hle : Submodule.span K (Set.range e) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨j', rfl⟩ x
    change e j' x = ∑ u : Fin r, e j' (y u) * ∑ j : Fin r, E⁻¹ u j * e j x
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hmul : ∀ j : Fin r, ∑ u : Fin r, E j' u * E⁻¹ u j = (1 : Matrix (Fin r) (Fin r) K) j' j :=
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
  · obtain ⟨j, hj⟩ := hA; exact ⟨e.symm j, by simpa using hj⟩
  · obtain ⟨j, hj⟩ := hAc; exact ⟨e.symm j, by simpa using hj⟩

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
  unfold mergeSubset; exact dite_eq_left i.property

private lemma mergeSubset_compl {d : ℕ} {X : Fin d → Type v} (J : Finset (Fin d))
    (y : ∀ i : ↥Jᶜ, X i.val) (z : ∀ i : J, X i.val) (i : ↥Jᶜ) :
    mergeSubset J y z i.val = y i := by
  unfold mergeSubset; exact dite_eq_right (Finset.mem_compl.mp i.property)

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

private lemma partitionRank_mergeSubset_le {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K)
    (J : Finset (Fin d)) (hJ : 2 ≤ J.card) (y : ∀ i : ↥Jᶜ, X i.val) :
    Function.partitionRank (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J y z)) ≤
      Function.partitionRank (subTensorSlice T J y) := by
  let e : J ≃ Fin J.card := (J.orderIsoOfFin rfl).symm.toEquiv
  let g : ∀ i : J, X i.val → X (J.orderIsoOfFin rfl (e i)) := fun i v ↦
    cast (congrArg (fun p : J ↦ X p.val) ((J.orderIsoOfFin rfl).apply_symm_apply i).symm) v
  have hcard : 2 ≤ Fintype.card (Fin J.card) := by simpa using hJ
  have hrew : (fun z : ∀ i : J, X i.val ↦ T (mergeSubset J y z)) =
      fun z : ∀ i : J, X i.val ↦ subTensorSlice T J y
        (fun j ↦ cast (congrArg (fun k : Fin J.card ↦ X (J.orderIsoOfFin rfl k))
          (e.apply_symm_apply j)) (g (e.symm j) (z (e.symm j)))) := by
    funext z; rw [subTensorSlice_apply]; congr 1; funext i
    by_cases hi : i ∈ J
    · rw [mergeSubset_mem J y z ⟨i, hi⟩]
      refine (eq_of_heq ((subTensorMerge_apply_mem J y _ hi).trans ?_)).symm
      have h2 : e.symm ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩) = ⟨i, hi⟩ :=
        (J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩
      exact (cast_heq _ _).trans ((cast_heq _ _).trans (congr_arg_heq z h2))
    · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
      rw [mergeSubset_compl J y z ⟨i, hic⟩, subTensorMerge_compl J y _ ⟨i, hic⟩]
  rw [hrew]
  exact partitionRank_reindex_le hcard e g (subTensorSlice T J y)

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
    dsimp only [I]; split_ifs with hs
    · exact hI0₁ ⟨s.val, hs⟩
    · exact hI0₂ ⟨s.val - m₁, by omega⟩
  have hIc : ∀ s, (I s).card ≤ k := fun s ↦ by
    dsimp only [I]; split_ifs with hs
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
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasZeroBlockDecomp_add hd (h a (Finset.mem_insert_self a s))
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
      exact ⟨1, le_rfl, fun _ ↦ J, fun _ ↦ hi0, fun _ ↦ by dsimp only; omega,
        fun _ ↦ a, fun _ ↦ b, fun x ↦ by simp [hfac x]⟩
    · have hi0c : i0 ∈ Jᶜ := Finset.mem_compl.mpr hi0
      have hJc : Jᶜ.card ≤ d - 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have := hJne.card_pos; omega
      exact ⟨1, le_rfl, fun _ ↦ Jᶜ, fun _ ↦ hi0c, fun _ ↦ hJc,
        fun _ ↦ b, fun _ u ↦ a (fun i ↦ u ⟨i.val, by simp [i.property]⟩),
        fun x ↦ by simp [hfac x, mul_comm]⟩
  simpa using hasZeroBlockDecomp_sum hd (Finset.univ : Finset (Fin l)) f (fun _ ↦ 1)
    fun s _ ↦ hterm s

private lemma hasZeroBlockDecomp_step {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {X : Fin d → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hslice : ∀ (I : Finset (Fin d)), 2 ≤ I.card → I.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Iᶜ, X i, Function.partitionRank (subTensorSlice T I y) ≤ l)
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
    rw [h3] at h1; omega
  have hunion_SF : Slt ∪ F.biUnion Seq = Finset.univ := by
    ext s; simp only [Slt, F, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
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
      exact ⟨1, le_rfl, fun _ ↦ I s, fun _ ↦ hI0 s, fun _ ↦ by dsimp only; omega,
        fun _ ↦ a s, fun _ ↦ b s, fun x ↦ by simp [term]⟩
    simpa using h1
  have hJ_decomp : ∀ J ∈ F,
      HasZeroBlockDecomp hd (∑ s ∈ Seq J, term s) (k - 1) ((Seq J).card * (l + M)) := by
    intro J hJF
    have hJcard : J.card = k := (Finset.mem_filter.mp hJF).2
    obtain ⟨s0, _, hs0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hJF).1
    have hi0J : i0 ∈ J := hs0 ▸ hI0 s0
    let eS : Fin (Seq J).card ≃ Seq J := (Fintype.equivFinOfCardEq (Fintype.card_coe (Seq J))).symm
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
          l :=
        (partitionRank_mergeSubset_le T J (by omega) (y u)).trans
          (hslice J (by omega) (by omega) (y u))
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
            have : (⟨p, hp⟩ : J) ∈ A := hempty ▸ Set.mem_univ _
            exact this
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
        exact congrArg Neg.neg (congrArg₂ (· * ·)
          (congrArg (a s) (funext fun p ↦ by unfold mergeSubset; split_ifs <;> rfl))
          (congrArg (b s) (funext fun p ↦ by unfold mergeSubset; split_ifs <;> rfl)))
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
        funext x; rw [hUu, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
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
            have := Finset.card_lt_card hA'sub; omega
          refine ⟨1, le_rfl, fun _ ↦ A', fun _ ↦ hi0A', fun _ ↦ hA'card,
            fun _ w ↦ f fun p ↦ w
              ⟨p.val.val, Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩,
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
            have := Finset.card_lt_card hB'sub; omega
          refine ⟨1, le_rfl, fun _ ↦ B', fun _ ↦ hi0B', fun _ ↦ hB'card,
            fun _ w ↦ g fun p ↦ w
              ⟨p.val.val, Finset.mem_filter.mpr ⟨p.val.property, p.val.property, p.property⟩⟩,
            fun _ w ↦ f (fun p ↦ w ⟨p.val.val, Finset.mem_compl.mpr fun hB'p ↦
              (Finset.mem_filter.mp hB'p).2.2 p.property⟩) *
              c u (fun p ↦ w ⟨p.val, Finset.mem_compl.mpr fun hB'p ↦
                Finset.mem_compl.mp p.property (Finset.mem_filter.mp hB'p).1⟩),
            fun x ↦ by simp [hfac]; ring⟩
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
    (hslice : ∀ (I : Finset (Fin d)), 2 ≤ I.card → I.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Iᶜ, X i, Function.partitionRank (subTensorSlice T I y) ≤ l) :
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
              rw [pow_succ]; omega
            have hpowl : l ^ (2 ^ t) * l ^ (2 ^ t) = l ^ (2 ^ (t + 1)) := by
              rw [← pow_add, pow_succ]; ring_nf
            calc 2 * (2 ^ (2 ^ t - 1) * l ^ (2 ^ t) * (2 ^ (2 ^ t - 1) * l ^ (2 ^ t)))
                = (2 * (2 ^ (2 ^ t - 1) * 2 ^ (2 ^ t - 1))) * (l ^ (2 ^ t) * l ^ (2 ^ t)) := by
                  ring
              _ = 2 ^ (2 ^ (t + 1) - 1) * l ^ (2 ^ (t + 1)) := by rw [hpow2, hpowl]
  have h1 := hiter (d - 2) le_rfl
  rw [show d - 1 - (d - 2) = 1 by omega] at h1
  refine hasZeroBlockDecomp_mono hd ?_ h1
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))

private lemma tensorRank_mul_first_le {d : ℕ} (hd : 1 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin (d + 1) → Type v} [∀ i, Finite (X i)]
    (c : X 0 → K) (S : (∀ i : Fin d, X i.succ) → K) :
    tensorRank (fun x : ∀ i : Fin (d + 1), X i ↦ c (x 0) * S (fun i ↦ x i.succ)) ≤
      tensorRank S := by
  obtain ⟨f, hf, hS⟩ := hasTensorRankLe_iff.mp (hasTensorRankLe_tensorRank hd S)
  choose a ha using fun t ↦ isTensorRankOne_iff.mp (hf t)
  refine (tensorRank_le_iff (by omega : 1 ≤ d + 1)).mpr <| hasTensorRankLe_iff.mpr
    ⟨fun t x ↦ c (x 0) * f t (fun i ↦ x i.succ),
     fun t ↦ isTensorRankOne_iff.mpr ⟨Fin.cons c (a t), fun x ↦ by
       dsimp only; rw [ha t, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]⟩,
     funext fun x ↦ by
       dsimp only; rw [congrFun hS _, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]⟩

private lemma tensorRank_le_of_hasZeroBlockDecomp_one {d : ℕ} (hd : 2 ≤ d) {K : Type u} [Field K]
    {X : Fin (d + 1) → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) {M B : ℕ}
    (h1 : HasZeroBlockDecomp (by omega : 2 ≤ d + 1) T 1 M)
    (hB : ∀ p : X 0, tensorRank (fun x' : ∀ i : Fin d, X i.succ ↦ T (Fin.cons p x')) ≤ B) :
    tensorRank T ≤ M * B := by
  obtain ⟨m, hm, I, hI0, hIc, a, b, hsum⟩ := h1
  have hIeq : ∀ s : Fin m, I s = {0} := fun s ↦ by
    have hsub : ({0} : Finset (Fin (d + 1))) ⊆ I s := Finset.singleton_subset_iff.mpr (hI0 s)
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hIc s)).symm
  let u : Fin m → X 0 → K := fun s x0 ↦ a s (fun i ↦ cast (congrArg X (by
    have : i.val ∈ ({0} : Finset (Fin (d + 1))) := hIeq s ▸ i.property
    exact (Finset.mem_singleton.mp this).symm)) x0)
  let v : Fin m → (∀ i : Fin d, X i.succ) → K := fun s x' ↦ b s (fun i ↦ by
    have hne : i.val ≠ 0 := by
      have : i.val ∉ ({0} : Finset (Fin (d + 1))) := hIeq s ▸ Finset.mem_compl.mp i.property
      exact Finset.mem_singleton.not.mp this
    exact cast (congrArg X (Fin.succ_pred i.val hne)) (x' (i.val.pred hne)))
  have hT_uv : ∀ x, T x = ∑ s : Fin m, u s (x 0) * v s (fun i ↦ x i.succ) := fun x ↦ by
    rw [hsum x]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    · exact congrArg (a s) (funext fun i ↦ by
        have hi : i.val = 0 := Finset.mem_singleton.mp (hIeq s ▸ i.property)
        exact (cast_eq_iff_heq.mpr (congr_arg_heq x hi.symm)).symm)
    · exact congrArg (b s) (funext fun i ↦ by
        have hne : i.val ≠ 0 :=
          Finset.mem_singleton.not.mp (hIeq s ▸ Finset.mem_compl.mp i.property)
        exact (cast_eq_iff_heq.mpr (congr_arg_heq x (Fin.succ_pred i.val hne))).symm)
  obtain ⟨r, hr, p, c, hinterp⟩ := exists_interpolating_basis u
  have hT_slices : T = ∑ k : Fin r, fun x : ∀ i : Fin (d + 1), X i ↦
      c k (x 0) * T (Fin.cons (p k) (fun i ↦ x i.succ)) := by
    funext x
    rw [hT_uv x, Finset.sum_apply]
    simp_rw [hinterp _ (x 0), Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hT_uv (Fin.cons (p k) (fun i ↦ x i.succ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.cons_zero, Fin.cons_succ]; ring
  rw [hT_slices]
  calc tensorRank (∑ k : Fin r, fun x ↦ c k (x 0) * T (Fin.cons (p k) (fun i ↦ x i.succ)))
      ≤ ∑ k : Fin r, tensorRank (fun x ↦ c k (x 0) * T (Fin.cons (p k) (fun i ↦ x i.succ))) :=
        tensorRank_sum_le (by omega) Finset.univ _
    _ ≤ ∑ k : Fin r, B :=
        Finset.sum_le_sum fun k _ ↦
          (tensorRank_mul_first_le (by omega) (c k) _).trans (hB (p k))
    _ = r * B := by simp
    _ ≤ M * B := Nat.mul_le_mul_right B (hr.trans hm)

private lemma partitionRank_cons_slice_le {d : ℕ} {K : Type u} [CommSemiring K]
    {X : Fin (d + 1) → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K)
    (p : X 0) (J : Finset (Fin d)) (hJ : 2 ≤ J.card) (y : ∀ i : ↥Jᶜ, X i.val.succ) :
    Function.partitionRank (subTensorSlice (fun x' : ∀ i : Fin d, X i.succ ↦ T (Fin.cons p x'))
        J y) ≤
      Function.partitionRank (subTensorSlice T (J.map (Fin.succEmb d))
        (fun i ↦ if hi : i.val = 0 then cast (congrArg X hi.symm) p
          else cast (congrArg X (Fin.succ_pred i.val hi))
            (y ⟨i.val.pred hi, Finset.mem_compl.mpr fun hm ↦
              Finset.mem_compl.mp i.property
                (Finset.mem_map.mpr ⟨i.val.pred hi, hm, Fin.succ_pred i.val hi⟩)⟩))) := by
  classical
  let I : Finset (Fin (d + 1)) := J.map (Fin.succEmb d)
  let y' : ∀ i : ↥Iᶜ, X i.val := fun i ↦
    if hi : i.val = 0 then cast (congrArg X hi.symm) p
    else cast (congrArg X (Fin.succ_pred i.val hi))
      (y ⟨i.val.pred hi, Finset.mem_compl.mpr fun hm ↦
        Finset.mem_compl.mp i.property
          (Finset.mem_map.mpr ⟨i.val.pred hi, hm, Fin.succ_pred i.val hi⟩)⟩)
  let eJI : J ≃ I :=
    { toFun := fun j ↦ ⟨j.val.succ, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
      invFun := fun i ↦
        have hne : i.val ≠ 0 := by
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
          exact hj ▸ Fin.succ_ne_zero j
        ⟨i.val.pred hne, by
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.mp i.property
          have : i.val.pred hne = j :=
            Fin.succ_injective _ (by simpa [Fin.succ_pred] using hjeq.symm)
          exact this ▸ hj⟩
      left_inv := fun j ↦ Subtype.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.val (by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property; exact hj ▸ Fin.succ_ne_zero j)) }
  let e : Fin J.card ≃ Fin I.card :=
    (J.orderIsoOfFin rfl).toEquiv.trans (eJI.trans (I.orderIsoOfFin rfl).symm.toEquiv)
  have he_val : ∀ k : Fin J.card,
      (I.orderIsoOfFin rfl (e k)).val = (J.orderIsoOfFin rfl k).val.succ := fun k ↦ by
    dsimp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv]
    have h1 := (I.orderIsoOfFin rfl).apply_symm_apply (eJI (J.orderIsoOfFin rfl k))
    exact congrArg Subtype.val h1
  let g : ∀ k : Fin J.card, X (J.orderIsoOfFin rfl k).val.succ →
      X (I.orderIsoOfFin rfl (e k)).val := fun k v ↦ cast (congrArg X (he_val k).symm) v
  have hrew : subTensorSlice (fun x' : ∀ i : Fin d, X i.succ ↦ T (Fin.cons p x')) J y =
      fun z ↦ subTensorSlice T I y'
        (fun k ↦ cast (congrArg (fun t : Fin I.card ↦ X (I.orderIsoOfFin rfl t).val)
          (e.apply_symm_apply k)) (g (e.symm k) (z (e.symm k)))) := by
    funext z
    rw [subTensorSlice_apply, subTensorSlice_apply]
    congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · have h0 : (0 : Fin (d + 1)) ∉ I := by
        simp only [I, Finset.mem_map, not_exists, not_and]
        intro j _; exact Fin.succ_ne_zero j
      have h0c : (0 : Fin (d + 1)) ∈ Iᶜ := Finset.mem_compl.mpr h0
      rw [Fin.cons_zero, subTensorMerge_compl I y' _ ⟨0, h0c⟩]
      simp [y']
    · intro j
      rw [Fin.cons_succ]
      by_cases hj : j ∈ J
      · have hjI : j.succ ∈ I := Finset.mem_map.mpr ⟨j, hj, rfl⟩
        have hLHS := subTensorMerge_apply_mem (X := fun r : Fin d ↦ X r.succ) J y z hj
        have hRHS := subTensorMerge_apply_mem I y'
          (fun t ↦ cast (congrArg (fun t : Fin I.card ↦ X (I.orderIsoOfFin rfl t).val)
            (e.apply_symm_apply t)) (g (e.symm t) (z (e.symm t)))) hjI
        have hsym : e.symm ((I.orderIsoOfFin rfl).symm ⟨j.succ, hjI⟩) =
            (J.orderIsoOfFin rfl).symm ⟨j, hj⟩ := by
          apply e.injective
          rw [e.apply_symm_apply]
          dsimp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv]
          rw [(J.orderIsoOfFin rfl).apply_symm_apply]
          rfl
        exact eq_of_heq (hLHS.trans ((hRHS.trans ((cast_heq _ _).trans ((cast_heq _ _).trans
          (congr_arg_heq z hsym)))).symm))
      · have hjI : j.succ ∉ I := by
          simp only [I, Finset.mem_map, not_exists, not_and]
          intro r hr heq; exact hj ((Fin.succ_injective _ heq) ▸ hr)
        have hjc : j ∈ Jᶜ := Finset.mem_compl.mpr hj
        have hjIc : j.succ ∈ Iᶜ := Finset.mem_compl.mpr hjI
        rw [subTensorMerge_compl (X := fun r : Fin d ↦ X r.succ) J y z ⟨j, hjc⟩,
          subTensorMerge_compl I y' _ ⟨j.succ, hjIc⟩]
        simp only [y', Fin.succ_ne_zero, ↓reduceDIte]
        have hp : (⟨j.succ.pred (Fin.succ_ne_zero j), Finset.mem_compl.mpr fun hm ↦
            Finset.mem_compl.mp hjIc
              (Finset.mem_map.mpr ⟨j.succ.pred (Fin.succ_ne_zero j), hm,
                Fin.succ_pred j.succ (Fin.succ_ne_zero j)⟩)⟩ : ↥Jᶜ) = ⟨j, hjc⟩ :=
          Subtype.ext (by simp)
        exact (eq_of_heq ((cast_heq _ _).trans (congr_arg_heq y hp))).symm
  rw [hrew]
  have hIcard : 2 ≤ Fintype.card (Fin I.card) := by
    rw [Fintype.card_fin]; simpa [I, Finset.card_map] using hJ
  exact partitionRank_reindex_le (X₂ := fun k : Fin I.card ↦ X (I.orderIsoOfFin rfl k).val)
    hIcard e g _

private lemma partitionRank_cons_top_le {d : ℕ} (hd : 2 ≤ d) {K : Type u} [CommSemiring K]
    {X : Fin (d + 1) → Type v} [∀ i, Finite (X i)] (T : (∀ i, X i) → K) (p : X 0) :
    Function.partitionRank (fun x' : ∀ i : Fin d, X i.succ ↦ T (Fin.cons p x')) ≤
      Function.partitionRank (subTensorSlice T ({0}ᶜ) (fun i ↦ cast (congrArg X
        (Finset.mem_singleton.mp (by simpa using i.property)).symm) p)) := by
  classical
  let I : Finset (Fin (d + 1)) := {0}ᶜ
  let y' : ∀ i : ↥Iᶜ, X i.val := fun i ↦
    cast (congrArg X (Finset.mem_singleton.mp (by simpa [I] using i.property)).symm) p
  let e0 : Fin d ≃ I :=
    { toFun := fun j ↦ ⟨j.succ, by simp [I]⟩
      invFun := fun i ↦ i.val.pred (Finset.mem_singleton.not.mp (Finset.mem_compl.mp i.property))
      left_inv := fun j ↦ by simp
      right_inv := fun i ↦
        Subtype.ext (Fin.succ_pred i.val
          (Finset.mem_singleton.not.mp (Finset.mem_compl.mp i.property))) }
  let e : Fin d ≃ Fin I.card := e0.trans (I.orderIsoOfFin rfl).symm.toEquiv
  have he_val : ∀ j : Fin d, (I.orderIsoOfFin rfl (e j)).val = j.succ := fun j ↦ by
    dsimp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv]
    exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply (e0 j))
  let g : ∀ j : Fin d, X j.succ → X (I.orderIsoOfFin rfl (e j)).val := fun j v ↦
    cast (congrArg X (he_val j).symm) v
  have hrew : (fun x' : ∀ i : Fin d, X i.succ ↦ T (Fin.cons p x')) =
      fun x' ↦ subTensorSlice T I y'
        (fun k ↦ cast (congrArg (fun t : Fin I.card ↦ X (I.orderIsoOfFin rfl t).val)
          (e.apply_symm_apply k)) (g (e.symm k) (x' (e.symm k)))) := by
    funext x'
    rw [subTensorSlice_apply]; congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · have h0c : (0 : Fin (d + 1)) ∈ Iᶜ := by simp [I]
      rw [Fin.cons_zero, subTensorMerge_compl I y' _ ⟨0, h0c⟩]
      rfl
    · intro j
      have hjI : j.succ ∈ I := by simp [I]
      rw [Fin.cons_succ]
      have hRHS := subTensorMerge_apply_mem I y'
        (fun k ↦ cast (congrArg (fun t : Fin I.card ↦ X (I.orderIsoOfFin rfl t).val)
          (e.apply_symm_apply k)) (g (e.symm k) (x' (e.symm k)))) hjI
      have hsym : e.symm ((I.orderIsoOfFin rfl).symm ⟨j.succ, hjI⟩) = j := by
        apply e.injective; rw [e.apply_symm_apply]; rfl
      exact (eq_of_heq (hRHS.trans ((cast_heq _ _).trans ((cast_heq _ _).trans
        (congr_arg_heq x' hsym))))).symm
  rw [hrew]
  have hIcard : 2 ≤ Fintype.card (Fin I.card) := by
    rw [Fintype.card_fin, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  exact partitionRank_reindex_le (X₂ := fun k : Fin I.card ↦ X (I.orderIsoOfFin rfl k).val)
    hIcard e g _

private lemma tensorRank_le_two_mul_pow {n : ℕ} {K : Type u} [Field K]
    {X : Fin (n + 2) → Type v} [∀ i, Finite (X i)]
    (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hpr : Function.partitionRank T ≤ l)
    (hslice : ∀ (I : Finset (Fin (n + 2))), 2 ≤ I.card → I.card ≤ n + 1 →
      ∀ y : ∀ i : ↥Iᶜ, X i, Function.partitionRank (subTensorSlice T I y) ≤ l) :
    tensorRank T ≤ (2 * l) ^ (2 ^ (n + 1)) := by
  induction n with
  | zero =>
    rw [← partitionRank_two_eq_tensorRank]
    have h1 : l ≤ 2 * l := Nat.le_mul_of_pos_left l (by decide)
    exact hpr.trans (h1.trans (Nat.le_self_pow (by decide) (2 * l)))
  | succ n ih =>
    have hB : ∀ p : X 0,
        tensorRank (fun x' : ∀ i : Fin (n + 2), X i.succ ↦ T (Fin.cons p x')) ≤
          (2 * l) ^ (2 ^ (n + 1)) := fun p ↦ by
      refine ih (fun x' ↦ T (Fin.cons p x')) ?_ ?_
      · refine (partitionRank_cons_top_le (by omega) T p).trans ?_
        have hc : ({0}ᶜ : Finset (Fin (n + 3))).card = n + 2 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega
        exact hslice ({0}ᶜ) (by omega) (by omega) _
      · intro J hJ2 hJn y
        refine (partitionRank_cons_slice_le T p J hJ2 y).trans ?_
        have hc : (J.map (Fin.succEmb (n + 2))).card = J.card := Finset.card_map _
        exact hslice (J.map (Fin.succEmb (n + 2))) (by omega) (by omega) _
    have h1 := hasZeroBlockDecomp_one (by omega : 2 ≤ n + 3) T hl hpr hslice
    have hbound := tensorRank_le_of_hasZeroBlockDecomp_one (by omega : 2 ≤ n + 2) T h1 hB
    simpa [Nat.add_sub_cancel, ← pow_add, pow_succ, mul_two] using hbound

/-- **Karam (2026), Proposition 11.4 / Corollary 11.8** (*Advances in Combinatorics* 2026:10,
`arXiv:2207.08030`): if an order-`d` tensor `T` (`d ≥ 2`) over a field `K` has partition rank at
most `l ≥ 1` and every subtensor slice on `2 ≤ |I| ≤ d - 1` coordinates has partition rank at most
`l`, then `tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ d)`. Proved unconditionally under standard Lean axioms
with the sharper intermediate bound `(2 * l) ^ (2 ^ (d - 1))`. -/
theorem karam_tensorRank_le_of_slice_partitionRank {d : ℕ} (hd : 2 ≤ d)
    {K : Type u} [Field K] {X : Fin d → Type v} [∀ i, Finite (X i)]
    (T : (∀ i, X i) → K) {l : ℕ} (hl : 1 ≤ l)
    (hpr : Function.partitionRank T ≤ l)
    (hslice : ∀ (I : Finset (Fin d)), 2 ≤ I.card → I.card ≤ d - 1 →
      ∀ y : ∀ i : ↥Iᶜ, X i, Function.partitionRank (subTensorSlice T I y) ≤ l) :
    tensorRank T ≤ (4 * l ^ 3) ^ (2 ^ d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsharp := tensorRank_le_two_mul_pow T hl hpr hslice
  have hbase : 2 * l ≤ 4 * l ^ 3 := by
    have h1 : l ≤ l ^ 3 := Nat.le_self_pow (by decide) l
    calc 2 * l ≤ 4 * l := Nat.mul_le_mul_right l (by decide)
      _ ≤ 4 * l ^ 3 := Nat.mul_le_mul_left 4 h1
  have hexp : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hsharp.trans <| (Nat.pow_le_pow_left hbase _).trans <|
    Nat.pow_le_pow_right (by have : 1 ≤ l ^ 3 := Nat.one_le_pow 3 l hl; omega) hexp

end SlicePartitionToTensorRank

/-! ### Karam's disjoint-rank subtensors pillar -/

section Pillars

/-- **Karam (2026), Theorem 1.5** (*Advances in Combinatorics* 2026:10, `arXiv:2207.08030`): for
every tensor order `d ≥ 2`, there exists a monotone function `Λ : ℕ → ℕ` such that every order-`d`
tensor `T : (Fin d → α) → K` over a field `K` on a finite index type `α` with
`Λ l ≤ essentialPartitionRank T` has `l ≤ disjointPartitionRank T`. -/
theorem karam_disjointPartitionRank_of_essentialPartitionRank {d : ℕ} (hd : 2 ≤ d) :
    ∃ Λ : ℕ → ℕ, Monotone Λ ∧
      ∀ {K : Type u} [Field K] {α : Type v} [Fintype α] (l : ℕ) (T : (Fin d → α) → K),
        Λ l ≤ essentialPartitionRank T → l ≤ disjointPartitionRank T :=
  DisjointSubtensor.exists_essentialPartitionRank_bound_of_disjointPartitionRank hd

/-- Canonical monotone threshold function `Λ_d : ℕ → ℕ` extracted from
`karam_disjointPartitionRank_of_essentialPartitionRank` in the base field universe `Type`. -/
noncomputable def disjointRankMinorsBound {d : ℕ} (hd : 2 ≤ d) : ℕ → ℕ :=
  Classical.choose (karam_disjointPartitionRank_of_essentialPartitionRank.{0, 0} hd)

/-- `disjointRankMinorsBound hd` is monotone nondecreasing on `ℕ`. -/
theorem disjointRankMinorsBound_mono {d : ℕ} (hd : 2 ≤ d) :
    Monotone (disjointRankMinorsBound hd) :=
  (Classical.choose_spec (karam_disjointPartitionRank_of_essentialPartitionRank.{0, 0} hd)).1

private lemma essentialPartitionRank_congr_equiv {d : ℕ} {K : Type u} [CommSemiring K]
    {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (T : (Fin d → α) → K) :
    essentialPartitionRank (fun y : Fin d → β ↦ T (fun i ↦ e.symm (y i))) =
      essentialPartitionRank T := by
  let T' : (Fin d → β) → K := fun y ↦ T (fun i ↦ e.symm (y i))
  refine le_antisymm ?_ ?_
  · obtain ⟨V, hV, hEq⟩ :=
      essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T))
    refine essentialPartitionRank_le_iff.mpr
      ⟨fun y ↦ V (fun i ↦ e.symm (y i)),
        isDiagSupported_iff.mpr fun y hy ↦ (isDiagSupported_iff.mp hV) _ (e.symm.injective.comp hy),
        ?_⟩
    have hcomp : T' + (fun y : Fin d → β ↦ V (fun i ↦ e.symm (y i))) =
        fun y ↦ (T + V) (fun i ↦ e.symm (y i)) := rfl
    rw [hcomp]
    exact (Function.partitionRank_comp_le (T + V) (fun _ ↦ e.symm)).trans hEq
  · obtain ⟨W, hW, hEq⟩ :=
      essentialPartitionRank_le_iff.mp (le_refl (essentialPartitionRank T'))
    refine essentialPartitionRank_le_iff.mpr
      ⟨fun x ↦ W (fun i ↦ e (x i)),
        isDiagSupported_iff.mpr fun x hx ↦ (isDiagSupported_iff.mp hW) _ (e.injective.comp hx), ?_⟩
    have hcomp : T + (fun x : Fin d → α ↦ W (fun i ↦ e (x i))) =
        fun x ↦ (T' + W) (fun i ↦ e (x i)) := by
      ext x; simp [T']
    rw [hcomp]
    exact (Function.partitionRank_comp_le (T' + W) (fun _ ↦ e)).trans hEq

private lemma disjointPartitionRank_congr_equiv {d : ℕ} {K : Type u} [CommSemiring K]
    {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (T : (Fin d → α) → K) :
    disjointPartitionRank (fun y : Fin d → β ↦ T (fun i ↦ e.symm (y i))) =
      disjointPartitionRank T := by
  let T' : (Fin d → β) → K := fun y ↦ T (fun i ↦ e.symm (y i))
  refine le_antisymm ?_ ?_
  · obtain ⟨Y, hdisjY, hleY⟩ :=
      le_disjointPartitionRank_iff.mp (le_refl (disjointPartitionRank T'))
    let X : Fin d → Finset α := fun i ↦ (Y i).map e.symm.toEmbedding
    have hdisjX : Pairwise (Disjoint on X) := fun i j hij ↦
      Finset.disjoint_left.mpr fun a ha hb ↦ by
        obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_map.mp hb
        have hbEq : b₁ = b₂ := e.symm.injective heq.symm
        exact Finset.disjoint_left.mp (hdisjY hij) hb₁ (hbEq ▸ hb₂)
    refine le_disjointPartitionRank_iff.mpr ⟨X, hdisjX, hleY.trans ?_⟩
    let g : ∀ i : Fin d, Y i → X i := fun i u ↦
      ⟨e.symm u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
    let TX : (∀ i, X i) → K := fun v ↦ T (fun i ↦ (v i).val)
    have hEq : (fun u : ∀ i, Y i ↦ T' (fun i ↦ (u i).val)) =
        fun u : ∀ i, Y i ↦ TX (fun i ↦ g i (u i)) := rfl
    rw [hEq]
    exact Function.partitionRank_comp_le TX g
  · obtain ⟨X, hdisjX, hleX⟩ :=
      le_disjointPartitionRank_iff.mp (le_refl (disjointPartitionRank T))
    let Y : Fin d → Finset β := fun i ↦ (X i).map e.toEmbedding
    have hdisjY : Pairwise (Disjoint on Y) := fun i j hij ↦
      Finset.disjoint_left.mpr fun b ha hb ↦ by
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_map.mp hb
        have haEq : a₁ = a₂ := e.injective heq.symm
        exact Finset.disjoint_left.mp (hdisjX hij) ha₁ (haEq ▸ ha₂)
    refine le_disjointPartitionRank_iff.mpr ⟨Y, hdisjY, hleX.trans ?_⟩
    let g : ∀ i : Fin d, X i → Y i := fun i u ↦
      ⟨e u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
    let TY : (∀ i, Y i) → K := fun v ↦ T' (fun i ↦ (v i).val)
    have hEq : (fun u : ∀ i, X i ↦ T (fun i ↦ (u i).val)) =
        fun u : ∀ i, X i ↦ TY (fun i ↦ g i (u i)) := by
      ext u; simp [TY, T', g]
    rw [hEq]
    exact Function.partitionRank_comp_le TY g

/-- Every order-`d` tensor (`d ≥ 2`) over a field `K : Type` on a finite index type `α : Type v` in
any universe satisfies `l ≤ disjointPartitionRank T` whenever
`disjointRankMinorsBound hd l ≤ essentialPartitionRank T`. -/
theorem le_disjointPartitionRank_of_disjointRankMinorsBound_le {d : ℕ} (hd : 2 ≤ d)
    {K : Type} [Field K] {α : Type v} [Finite α] (l : ℕ) (T : (Fin d → α) → K)
    (h : disjointRankMinorsBound hd l ≤ essentialPartitionRank T) :
    l ≤ disjointPartitionRank T := by
  let _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let T' : (Fin d → Fin (Fintype.card α)) → K := fun y ↦ T (fun i ↦ e.symm (y i))
  have hepr : essentialPartitionRank T' = essentialPartitionRank T :=
    essentialPartitionRank_congr_equiv e T
  have hdpr : disjointPartitionRank T' = disjointPartitionRank T :=
    disjointPartitionRank_congr_equiv e T
  rw [← hdpr]
  exact (Classical.choose_spec
    (karam_disjointPartitionRank_of_essentialPartitionRank.{0, 0} hd)).2 l T' (h.trans_eq hepr.symm)

end Pillars

end TensorRank
