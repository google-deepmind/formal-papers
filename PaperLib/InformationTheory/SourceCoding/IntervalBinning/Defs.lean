/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Contiguous Interval Partitions and Binned Entropy

Contiguous interval partitions `PaperLib.InformationTheory.IntervalPartition T` of
`{0, ..., T - 1}`, canonical constructors and combinators (`single`, `discrete`, `reverse`,
`bind`), bin weights, partial entropies, binned bit costs, conditional block distributions
`blockPMF`, and exact mixture-decomposition and entropy-comparison theorems. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.IntervalPartition`,
  `PaperLib.InformationTheory.IntervalPartition.binSet`,
  `PaperLib.InformationTheory.IntervalPartition.length`,
  `PaperLib.InformationTheory.IntervalPartition.IsTrivial`: contiguous interval partitions of
  `{0, ..., T - 1}`, bin support finsets, bin lengths, and singleton-bin predicate.
- `PaperLib.InformationTheory.IntervalPartition.single`,
  `PaperLib.InformationTheory.IntervalPartition.discrete`,
  `PaperLib.InformationTheory.IntervalPartition.reverse`,
  `PaperLib.InformationTheory.IntervalPartition.blockEmbed`,
  `PaperLib.InformationTheory.IntervalPartition.bind`,
  `PaperLib.InformationTheory.IntervalPartition.blockPMF`: canonical interval partitions,
  order reversal, block coordinate embeddings, partition gluing, and conditional block laws.
- `PaperLib.InformationTheory.IntervalPartition.weight`,
  `PaperLib.InformationTheory.IntervalPartition.partialEntropyBase`,
  `PaperLib.InformationTheory.IntervalPartition.binBitCostBase`,
  `PaperLib.InformationTheory.IntervalPartition.bitCostBase`: bin probability weights,
  partial base-`D` Shannon entropies, and binned bit costs.

## Main results

- `PaperLib.InformationTheory.IntervalPartition.sum_length`,
  `PaperLib.InformationTheory.IntervalPartition.sum_weight`,
  `PaperLib.InformationTheory.IntervalPartition.sum_partialEntropyBase`: partition sum laws
  for bin lengths, weights, and partial entropies.
- `PaperLib.InformationTheory.IntervalPartition.binBitCostBase_eq_partialEntropyBase_of_isTrivial`,
  `PaperLib.InformationTheory.IntervalPartition.partialEntropyBase_le_binBitCostBase`,
  `PaperLib.InformationTheory.IntervalPartition.pmfEntropyBase_le_bitCostBase`,
  `PaperLib.InformationTheory.IntervalPartition.binBitCostBase_sub_partialEntropyBase_le`,
  `PaperLib.InformationTheory.IntervalPartition.bitCostBase_discrete`,
  `PaperLib.InformationTheory.IntervalPartition.bitCostBase_single_sub_le`: trivial-bin
  exactness, binwise and global Gibbs' inequalities, and extreme-partition redundancy bounds.
- `PaperLib.InformationTheory.IntervalPartition.bitCostBase_bind_sub_pmfEntropyBase`,
  `PaperLib.InformationTheory.IntervalPartition.bitCostBase_bind_sub_pmfEntropyBase_blockPMF`,
  `PaperLib.InformationTheory.IntervalPartition.bitCostBase_bind_sub_pmfEntropyBase_of_forall`,
  `PaperLib.InformationTheory.IntervalPartition.exists_fin_four_partition_strict_bitCost_gap`:
  exact grouping-axiom mixture decomposition under gluing and a strict-gap witness on `Fin 4`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Chapter 5, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
* T. C. Hu and A. C. Tucker, *Optimal Computer Search Trees and Variable-Length Alphabetical
  Codes* (1971), *SIAM Journal on Applied Mathematics*, `doi:10.1137/0121057`.
* C. E. Shannon, *A Mathematical Theory of Communication* (1948), *The Bell System Technical
  Journal*, `doi:10.1002/j.1538-7305.1948.tb01338.x`.
* Martin Loncaric, Niels Jeppesen, Ben Zinberg, *Pcodec: Better Compression for Numerical
  Sequences*, arXiv:2502.06112 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory (pmfEntropyBase pmfEntropyBase_def klFun klFun_nonneg klFun_apply)

namespace PaperLib.InformationTheory

/-! ### Contiguous interval partitions of `Fin T` -/

/-- A contiguous interval partition of `{0, ..., T - 1}` into `numBins` nonempty intervals
`[lower i, upper i]`. -/
@[ext] structure IntervalPartition (T : ℕ) where
  /-- Number of contiguous bins in the partition. -/
  numBins : ℕ
  /-- Left endpoint (inclusive) of bin `i`. -/
  lower : Fin numBins → ℕ
  /-- Right endpoint (inclusive) of bin `i`. -/
  upper : Fin numBins → ℕ
  /-- Every bin is nonempty (`lower i ≤ upper i`). -/
  lower_le_upper : ∀ i, lower i ≤ upper i
  /-- Empty alphabet (`T = 0`) corresponds to zero bins (`numBins = 0`). -/
  empty_iff : numBins = 0 ↔ T = 0
  /-- The first bin starts at `0` when `0 < numBins`. -/
  lower_zero : ∀ h : 0 < numBins, lower ⟨0, h⟩ = 0
  /-- The last bin ends at `T - 1` when `0 < numBins`. -/
  upper_last : ∀ h : 0 < numBins, upper ⟨numBins - 1, Nat.sub_lt h Nat.one_pos⟩ = T - 1
  /-- Adjacent bins are contiguous: `lower (i + 1) = upper i + 1`. -/
  succ_lower : ∀ (i : ℕ) (hi : i + 1 < numBins),
    lower ⟨i + 1, hi⟩ = upper ⟨i, Nat.lt_of_succ_lt hi⟩ + 1

namespace IntervalPartition

section StructureLemmas

variable {T : ℕ}

/-- Extensionality for `IntervalPartition T` from equal bin counts and pointwise equal
endpoints. -/
theorem ext_of_numBins_eq {B₁ B₂ : IntervalPartition T} (hnum : B₁.numBins = B₂.numBins)
    (hlo : ∀ i : Fin B₁.numBins, B₁.lower i = B₂.lower ⟨i.val, hnum ▸ i.isLt⟩)
    (hhi : ∀ i : Fin B₁.numBins, B₁.upper i = B₂.upper ⟨i.val, hnum ▸ i.isLt⟩) : B₁ = B₂ := by
  rcases B₁ with ⟨n₁, l₁, u₁, _, _, _, _, _⟩
  rcases B₂ with ⟨n₂, l₂, u₂, _, _, _, _, _⟩
  dsimp only at hnum hlo hhi
  subst hnum
  have hl : l₁ = l₂ := funext fun i ↦ hlo i
  have hu : u₁ = u₂ := funext fun i ↦ hhi i
  subst hl hu
  rfl

private lemma upper_lt_lower_add (B : IntervalPartition T) :
    ∀ (k i : ℕ) (hik : i + k + 1 < B.numBins),
      B.upper ⟨i, by omega⟩ < B.lower ⟨i + k + 1, hik⟩
  | 0, i, hik => by
      rw [B.succ_lower i hik]
      exact Nat.lt_succ_self _
  | k + 1, i, hik => by
      have hik' : i + k + 1 < B.numBins := by omega
      have h1 : B.upper ⟨i, by omega⟩ < B.lower ⟨i + k + 1, hik'⟩ :=
        upper_lt_lower_add B k i hik'
      have h2 : B.lower ⟨i + k + 1, hik'⟩ ≤ B.upper ⟨i + k + 1, hik'⟩ :=
        B.lower_le_upper ⟨i + k + 1, hik'⟩
      have hik1 : (i + k + 1) + 1 < B.numBins := hik
      have h3 : B.upper ⟨i + k + 1, hik'⟩ < B.lower ⟨(i + k + 1) + 1, hik1⟩ := by
        rw [B.succ_lower (i + k + 1) hik1]
        exact Nat.lt_succ_self _
      exact lt_of_lt_of_le h1 (le_trans h2 h3.le)

/-- For `i < j`, the upper endpoint of bin `i` is strictly less than the lower endpoint of
bin `j`. -/
theorem upper_lt_of_lt (B : IntervalPartition T) {i j : Fin B.numBins} (hij : i < j) :
    B.upper i < B.lower j := by
  let k : ℕ := j.val - i.val - 1
  have hk : i.val + k + 1 = j.val := by omega
  have hik : i.val + k + 1 < B.numBins := hk ▸ j.isLt
  have h := upper_lt_lower_add B k i.val hik
  have hj : (⟨i.val + k + 1, hik⟩ : Fin B.numBins) = j := Fin.ext hk
  have hi : (⟨i.val, by omega⟩ : Fin B.numBins) = i := rfl
  rwa [hi, hj] at h

/-- The lower endpoints `B.lower` are strictly increasing. -/
theorem lower_strictMono (B : IntervalPartition T) : StrictMono B.lower := by
  intro i j hij
  exact lt_of_le_of_lt (B.lower_le_upper i) (B.upper_lt_of_lt hij)

/-- The upper endpoints `B.upper` are strictly increasing. -/
theorem upper_strictMono (B : IntervalPartition T) : StrictMono B.upper := by
  intro i j hij
  exact lt_of_lt_of_le (B.upper_lt_of_lt hij) (B.lower_le_upper j)

/-- When `0 < T`, the partition has at least one bin (`0 < B.numBins`). -/
theorem numBins_pos (B : IntervalPartition T) (hT : 0 < T) : 0 < B.numBins :=
  Nat.pos_of_ne_zero fun h ↦ by have := B.empty_iff.mp h; omega

/-- Every bin upper endpoint is strictly less than `T`. -/
theorem upper_lt (B : IntervalPartition T) (i : Fin B.numBins) : B.upper i < T := by
  have hpos : 0 < B.numBins := Nat.zero_lt_of_lt i.isLt
  have hT : 0 < T := Nat.pos_of_ne_zero fun h ↦ by have := B.empty_iff.mpr h; omega
  let last : Fin B.numBins := ⟨B.numBins - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hle : B.upper i ≤ B.upper last :=
    B.upper_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
  rw [B.upper_last hpos] at hle
  omega

/-- Every bin lower endpoint is strictly less than `T`. -/
theorem lower_lt (B : IntervalPartition T) (i : Fin B.numBins) : B.lower i < T :=
  lt_of_le_of_lt (B.lower_le_upper i) (B.upper_lt i)

/-- The number of bins is at most `T`. -/
theorem numBins_le (B : IntervalPartition T) : B.numBins ≤ T := by
  let f : Fin B.numBins → Fin T := fun i ↦ ⟨B.upper i, B.upper_lt i⟩
  have hf : Function.Injective f :=
    fun i j h ↦ B.upper_strictMono.injective (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective f hf

/-- The subset of `Fin T` belonging to bin `i` of `B`. -/
def binSet (B : IntervalPartition T) (i : Fin B.numBins) : Finset (Fin T) :=
  Finset.univ.filter (fun x : Fin T ↦ B.lower i ≤ x.val ∧ x.val ≤ B.upper i)

/-- Definitional unfolding of `IntervalPartition.binSet`. -/
lemma binSet_def (B : IntervalPartition T) (i : Fin B.numBins) :
    B.binSet i = Finset.univ.filter (fun x : Fin T ↦ B.lower i ≤ x.val ∧ x.val ≤ B.upper i) := by
  rfl

/-- Membership characterization for `IntervalPartition.binSet`. -/
@[simp, grind =] lemma mem_binSet_iff (B : IntervalPartition T) (i : Fin B.numBins) (x : Fin T) :
    x ∈ B.binSet i ↔ B.lower i ≤ x.val ∧ x.val ≤ B.upper i := by
  simp [binSet]

/-- Every bin `B.binSet i` is nonempty. -/
theorem nonempty_binSet (B : IntervalPartition T) (i : Fin B.numBins) : (B.binSet i).Nonempty :=
  ⟨⟨B.lower i, B.lower_lt i⟩, (B.mem_binSet_iff i _).mpr ⟨le_rfl, B.lower_le_upper i⟩⟩

/-- Distinct bins of `B` are pairwise disjoint. -/
theorem pairwiseDisjoint_binSet (B : IntervalPartition T) :
    (Set.univ : Set (Fin B.numBins)).PairwiseDisjoint B.binSet := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  rw [B.mem_binSet_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsep := B.upper_lt_of_lt hlt
    omega
  · have hsep := B.upper_lt_of_lt hlt
    omega

/-- The bins of `B` cover all of `Fin T`. -/
theorem biUnion_binSet (B : IntervalPartition T) :
    Finset.univ.biUnion B.binSet = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, B.mem_binSet_iff, true_and, iff_true]
  have hT : 0 < T := Nat.zero_lt_of_lt x.isLt
  have hpos : 0 < B.numBins := B.numBins_pos hT
  let S : Finset (Fin B.numBins) := Finset.univ.filter (fun i : Fin B.numBins ↦ B.lower i ≤ x.val)
  have hS_ne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [B.lower_zero hpos]; exact Nat.zero_le _⟩⟩
  let i : Fin B.numBins := S.max' hS_ne
  have hi_mem : i ∈ S := S.max'_mem hS_ne
  have hi_lo : B.lower i ≤ x.val := (Finset.mem_filter.mp hi_mem).2
  have hi_lt : i.val < B.numBins := i.isLt
  refine ⟨i, hi_lo, ?_⟩
  by_contra hnot
  have hgt : B.upper i < x.val := Nat.lt_of_not_ge hnot
  have hi_succ : i.val + 1 < B.numBins := by
    by_contra hge
    have hilast : i = ⟨B.numBins - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
      ext
      change (S.max' hS_ne).val = B.numBins - 1
      omega
    have hup : B.upper i = T - 1 := hilast ▸ B.upper_last hpos
    rw [hup] at hgt
    omega
  let j : Fin B.numBins := ⟨i.val + 1, hi_succ⟩
  have hj_lo : B.lower j ≤ x.val := by
    rw [show B.lower j = B.upper i + 1 from B.succ_lower i.val hi_succ]
    omega
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lo⟩
  have hj_le : j ≤ i := S.le_max' j hj_mem
  have hj_val : i.val + 1 ≤ i.val := hj_le
  omega

/-- The integer length (cardinality) `upper i - lower i + 1` of bin `i`. -/
def length (B : IntervalPartition T) (i : Fin B.numBins) : ℕ :=
  B.upper i - B.lower i + 1

/-- Definitional unfolding of `IntervalPartition.length`. -/
lemma length_def (B : IntervalPartition T) (i : Fin B.numBins) :
    B.length i = B.upper i - B.lower i + 1 := by rfl

/-- Every bin has strictly positive length (`0 < B.length i`). -/
theorem length_pos (B : IntervalPartition T) (i : Fin B.numBins) : 0 < B.length i :=
  Nat.succ_pos _

/-- Offsetting a natural number `x < B.length j` by `B.lower j` stays strictly below `T`. -/
theorem add_lt_of_lt_length (B : IntervalPartition T) (j : Fin B.numBins) {x : ℕ}
    (hx : x < B.length j) : B.lower j + x < T := by
  rw [B.length_def] at hx
  have hle : B.lower j ≤ B.upper j := B.lower_le_upper j
  have hlt : B.upper j < T := B.upper_lt j
  omega

/-- The cardinality of `B.binSet i` equals `B.length i`. -/
theorem card_binSet (B : IntervalPartition T) (i : Fin B.numBins) :
    (B.binSet i).card = B.length i := by
  have hle : B.lower i ≤ B.upper i := B.lower_le_upper i
  have hlt : B.upper i < T := B.upper_lt i
  have hT_pos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hcard_icc : (Finset.Icc (B.lower i) (B.upper i)).card = B.length i := by
    rw [Nat.card_Icc, B.length_def]
    omega
  rw [← hcard_icc]
  refine Finset.card_nbij' (fun x : Fin T ↦ x.val)
    (fun n ↦ if hn : n < T then ⟨n, hn⟩ else ⟨0, hT_pos⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, B.mem_binSet_iff] at hx
    exact Finset.mem_Icc.mpr hx
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    have hnT : n < T := lt_of_le_of_lt hn.2 hlt
    simp [B.mem_binSet_iff, hnT, hn.1, hn.2]
  · intro x _
    simp
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    have hnT : n < T := lt_of_le_of_lt hn.2 hlt
    simp [hnT]

/-- The bin lengths of `B` sum to `T`. -/
theorem sum_length (B : IntervalPartition T) : ∑ i : Fin B.numBins, B.length i = T := by
  calc
    ∑ i : Fin B.numBins, B.length i
      = ∑ i : Fin B.numBins, (B.binSet i).card :=
        Finset.sum_congr rfl fun i _ ↦ (B.card_binSet i).symm
    _ = (Finset.univ.biUnion B.binSet).card :=
        (Finset.card_biUnion (by simpa using B.pairwiseDisjoint_binSet)).symm
    _ = (Finset.univ : Finset (Fin T)).card := by rw [B.biUnion_binSet]
    _ = T := Finset.card_fin T

/-- A bin `i` is trivial if it is a singleton (`B.length i = 1`). -/
def IsTrivial (B : IntervalPartition T) (i : Fin B.numBins) : Prop :=
  B.length i = 1

/-- Definitional unfolding of `IntervalPartition.IsTrivial`. -/
lemma isTrivial_def (B : IntervalPartition T) (i : Fin B.numBins) :
    B.IsTrivial i = (B.length i = 1) := by rfl

/-- Equivalence characterization of `IntervalPartition.IsTrivial`. -/
@[simp, grind =] lemma isTrivial_iff (B : IntervalPartition T) (i : Fin B.numBins) :
    B.IsTrivial i ↔ B.length i = 1 := by rfl

/-- A bin is trivial if and only if its lower and upper endpoints coincide. -/
theorem isTrivial_iff_lower_eq_upper (B : IntervalPartition T) (i : Fin B.numBins) :
    B.IsTrivial i ↔ B.lower i = B.upper i := by
  rw [B.isTrivial_iff, B.length_def]
  have hle : B.lower i ≤ B.upper i := B.lower_le_upper i
  omega

end StructureLemmas

/-! ### Constructors and operations on `IntervalPartition` -/

section Constructors

/-- The single-bin partition of `{0, ..., T - 1}` (`0 < T`). -/
@[expose] def single (T : ℕ) (hT : 0 < T) : IntervalPartition T where
  numBins := 1
  lower := fun _ ↦ 0
  upper := fun _ ↦ T - 1
  lower_le_upper := by intro _; exact Nat.zero_le _
  empty_iff := by omega
  lower_zero := by intro _; rfl
  upper_last := by intro _; rfl
  succ_lower := by intro i hi; omega

@[simp] lemma single_numBins (T : ℕ) (hT : 0 < T) : (single T hT).numBins = 1 := by rfl

@[simp] lemma single_lower (T : ℕ) (hT : 0 < T) (i : Fin (single T hT).numBins) :
    (single T hT).lower i = 0 := by rfl

@[simp] lemma single_upper (T : ℕ) (hT : 0 < T) (i : Fin (single T hT).numBins) :
    (single T hT).upper i = T - 1 := by rfl

@[simp] lemma single_length (T : ℕ) (hT : 0 < T) (i : Fin (single T hT).numBins) :
    (single T hT).length i = T := by
  simp [length_def]
  omega

@[simp] lemma single_binSet (T : ℕ) (hT : 0 < T) (i : Fin (single T hT).numBins) :
    (single T hT).binSet i = Finset.univ := by
  ext x
  simp only [mem_binSet_iff, Finset.mem_univ, iff_true]
  rw [single_lower, single_upper]
  omega

/-- The discrete partition of `{0, ..., T - 1}` into `T` singleton bins `[i, i]`. -/
@[expose] def discrete (T : ℕ) : IntervalPartition T where
  numBins := T
  lower := fun i ↦ i.val
  upper := fun i ↦ i.val
  lower_le_upper := by intro _; exact le_rfl
  empty_iff := by rfl
  lower_zero := by intro _; rfl
  upper_last := by intro _; rfl
  succ_lower := by intro _ _; rfl

@[simp] lemma discrete_numBins (T : ℕ) : (discrete T).numBins = T := by rfl

@[simp] lemma discrete_lower (T : ℕ) (i : Fin (discrete T).numBins) :
    (discrete T).lower i = i.val := by rfl

@[simp] lemma discrete_upper (T : ℕ) (i : Fin (discrete T).numBins) :
    (discrete T).upper i = i.val := by rfl

@[simp] lemma discrete_length (T : ℕ) (i : Fin (discrete T).numBins) :
    (discrete T).length i = 1 := by
  simp [length_def]

lemma isTrivial_discrete (T : ℕ) (i : Fin (discrete T).numBins) :
    (discrete T).IsTrivial i := by
  simp [isTrivial_iff]

@[simp] lemma discrete_binSet (T : ℕ) (i : Fin (discrete T).numBins) :
    (discrete T).binSet i = {⟨i.val, i.isLt⟩} := by
  ext x
  simp only [mem_binSet_iff, Finset.mem_singleton, Fin.ext_iff]
  rw [discrete_lower, discrete_upper]
  omega

/-- Reversal of an interval partition `B : IntervalPartition T`, mapping bin `i` to
`[T - 1 - B.upper (Fin.rev i), T - 1 - B.lower (Fin.rev i)]`. -/
@[expose, reducible] def reverse {T : ℕ} (B : IntervalPartition T) : IntervalPartition T where
  numBins := B.numBins
  lower := fun i ↦ T - 1 - B.upper (Fin.rev i)
  upper := fun i ↦ T - 1 - B.lower (Fin.rev i)
  lower_le_upper := by
    intro i
    exact Nat.sub_le_sub_left (B.lower_le_upper (Fin.rev i)) (T - 1)
  empty_iff := by exact B.empty_iff
  lower_zero := by
    intro h
    have hrev : Fin.rev ⟨0, h⟩ = ⟨B.numBins - 1, Nat.sub_lt h Nat.one_pos⟩ := by
      ext
      simp [Fin.rev]
    rw [hrev, B.upper_last h, Nat.sub_self]
  upper_last := by
    intro h
    have hrev : Fin.rev ⟨B.numBins - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨0, h⟩ := by
      ext
      simp [Fin.rev]
      omega
    rw [hrev, B.lower_zero h, Nat.sub_zero]
  succ_lower := by
    intro i hi
    let k : ℕ := B.numBins - 1 - (i + 1)
    have hk1 : k + 1 < B.numBins := by omega
    have hk0 : k < B.numBins := Nat.lt_of_succ_lt hk1
    have hrev1 : Fin.rev ⟨i + 1, hi⟩ = ⟨k, hk0⟩ := by
      ext
      simp only [Fin.val_rev, k]
      omega
    have hrev0 : Fin.rev ⟨i, Nat.lt_of_succ_lt hi⟩ = ⟨k + 1, hk1⟩ := by
      ext
      simp only [Fin.val_rev, k]
      omega
    have hsucc : B.lower ⟨k + 1, hk1⟩ = B.upper ⟨k, hk0⟩ + 1 := B.succ_lower k hk1
    have hup_lt : B.upper ⟨k + 1, hk1⟩ < T := B.upper_lt ⟨k + 1, hk1⟩
    have hle : B.lower ⟨k + 1, hk1⟩ ≤ B.upper ⟨k + 1, hk1⟩ := B.lower_le_upper ⟨k + 1, hk1⟩
    rw [hrev1, hrev0, hsucc]
    omega

@[simp] lemma reverse_numBins {T : ℕ} (B : IntervalPartition T) :
    B.reverse.numBins = B.numBins := by rfl

lemma reverse_lower {T : ℕ} (B : IntervalPartition T) (i : Fin B.numBins) :
    B.reverse.lower i = T - 1 - B.upper (Fin.rev i) := by rfl

lemma reverse_upper {T : ℕ} (B : IntervalPartition T) (i : Fin B.numBins) :
    B.reverse.upper i = T - 1 - B.lower (Fin.rev i) := by rfl

@[simp] lemma reverse_length {T : ℕ} (B : IntervalPartition T) (i : Fin B.numBins) :
    B.reverse.length i = B.length (Fin.rev i) := by
  simp only [length_def]
  have hle : B.lower (Fin.rev i) ≤ B.upper (Fin.rev i) := B.lower_le_upper (Fin.rev i)
  have hlt : B.upper (Fin.rev i) < T := B.upper_lt (Fin.rev i)
  omega

@[simp] lemma reverse_binSet {T : ℕ} (B : IntervalPartition T) (i : Fin B.numBins) :
    B.reverse.binSet i = (B.binSet (Fin.rev i)).map ⟨Fin.rev, Fin.rev_injective⟩ := by
  ext x
  simp only [mem_binSet_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  have hx : x.val < T := x.isLt
  have hlt : B.upper (Fin.rev i) < T := B.upper_lt (Fin.rev i)
  have hle : B.lower (Fin.rev i) ≤ B.upper (Fin.rev i) := B.lower_le_upper (Fin.rev i)
  have hrev_x : (Fin.rev x).val = T - 1 - x.val := by
    rw [Fin.val_rev, Nat.sub_sub, add_comm]
  constructor
  · intro h
    refine ⟨Fin.rev x, ⟨?_, ?_⟩, Fin.rev_rev x⟩ <;> · rw [hrev_x]; omega
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hrev_y : (Fin.rev y).val = T - 1 - y.val := by
      rw [Fin.val_rev, Nat.sub_sub, add_comm]
    rw [hrev_y]
    omega

@[simp] lemma reverse_reverse {T : ℕ} (B : IntervalPartition T) :
    B.reverse.reverse = B := by
  refine ext_of_numBins_eq (B₁ := B.reverse.reverse) (B₂ := B) rfl ?_ ?_ <;> intro i
  · simp only [Fin.rev_rev]
    have hlt : B.upper i < T := B.upper_lt i
    have hle : B.lower i ≤ B.upper i := B.lower_le_upper i
    exact Nat.sub_sub_self (by omega)
  · simp only [Fin.rev_rev]
    have hlt : B.upper i < T := B.upper_lt i
    exact Nat.sub_sub_self (by omega)

/-- Order-preserving embedding of bin `j`'s local coordinates `Fin (Q.length j)` into `Fin T`. -/
def blockEmbed {T : ℕ} (Q : IntervalPartition T) (j : Fin Q.numBins) :
    Fin (Q.length j) ↪ Fin T where
  toFun x := ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩
  inj' := by
    intro x y h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp] lemma blockEmbed_apply {T : ℕ} (Q : IntervalPartition T) (j : Fin Q.numBins)
    (x : Fin (Q.length j)) :
    (Q.blockEmbed j x : ℕ) = Q.lower j + x.val := by rfl

/-- The image of `Finset.univ : Finset (Fin (Q.length j))` under `Q.blockEmbed j` is
`Q.binSet j`. -/
theorem map_univ_blockEmbed {T : ℕ} (Q : IntervalPartition T) (j : Fin Q.numBins) :
    Finset.univ.map (Q.blockEmbed j) = Q.binSet j := by
  ext y
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Q.mem_binSet_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x.val < Q.upper j - Q.lower j + 1 := x.isLt
    have hle : Q.lower j ≤ Q.upper j := Q.lower_le_upper j
    simp only [blockEmbed_apply]
    omega
  · rintro ⟨hy1, hy2⟩
    have hx : y.val - Q.lower j < Q.length j := by
      rw [Q.length_def]
      omega
    refine ⟨⟨y.val - Q.lower j, hx⟩, Fin.ext ?_⟩
    simp only [blockEmbed_apply]
    omega

private lemma sum_fin_castLE_succ {m : ℕ} (n : Fin m → ℕ) (a : ℕ) (ha : a + 1 ≤ m) :
    (∑ r : Fin (a + 1), n (Fin.castLE ha r)) =
      (∑ r : Fin a, n (Fin.castLE (Nat.le_of_succ_le ha) r)) + n ⟨a, ha⟩ := by
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma bind_empty_iff {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) :
    (∑ j : Fin Q.numBins, (B j).numBins) = 0 ↔ T = 0 := by
  constructor
  · intro hsum
    by_contra hT
    have hQ : 0 < Q.numBins := Q.numBins_pos (Nat.pos_of_ne_zero hT)
    let j₀ : Fin Q.numBins := ⟨0, hQ⟩
    have hle : (B j₀).numBins ≤ ∑ j : Fin Q.numBins, (B j).numBins :=
      Finset.single_le_sum (f := fun j : Fin Q.numBins ↦ (B j).numBins)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    have hB0 : (B j₀).numBins = 0 := by omega
    have hlen0 : Q.length j₀ = 0 := (B j₀).empty_iff.mp hB0
    exact (Q.length_pos j₀).ne' hlen0
  · intro hT
    have hQ0 : Q.numBins = 0 := Q.empty_iff.mpr hT
    rw [Finset.sum_eq_zero]
    intro j _
    exact Fin.elim0 (hQ0 ▸ j)

private lemma bind_lower_zero {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (h : 0 < ∑ j : Fin Q.numBins, (B j).numBins) :
    let k := finSigmaFinEquiv.symm ⟨0, h⟩
    Q.lower k.1 + (B k.1).lower k.2 = 0 := by
  have hT : T ≠ 0 := fun h0 ↦ by have := (bind_empty_iff Q B).mpr h0; omega
  have hQ : 0 < Q.numBins := Q.numBins_pos (Nat.pos_of_ne_zero hT)
  let j₀ : Fin Q.numBins := ⟨0, hQ⟩
  have hB₀ : 0 < (B j₀).numBins := (B j₀).numBins_pos (Q.length_pos j₀)
  let i₀ : Fin (B j₀).numBins := ⟨0, hB₀⟩
  have heq : finSigmaFinEquiv ⟨j₀, i₀⟩ = ⟨0, h⟩ := by
    ext
    simp [finSigmaFinEquiv_apply, j₀, i₀]
  have hsymm : finSigmaFinEquiv.symm ⟨0, h⟩ = ⟨j₀, i₀⟩ :=
    finSigmaFinEquiv.symm_apply_eq.mpr heq.symm
  dsimp only
  rw [hsymm, Q.lower_zero hQ, (B j₀).lower_zero hB₀]

private lemma bind_upper_last {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (h : 0 < ∑ j : Fin Q.numBins, (B j).numBins) :
    let N := ∑ j : Fin Q.numBins, (B j).numBins
    let k := finSigmaFinEquiv.symm ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩
    Q.lower k.1 + (B k.1).upper k.2 = T - 1 := by
  set N := ∑ j : Fin Q.numBins, (B j).numBins
  have hT : T ≠ 0 := fun h0 ↦ by have := (bind_empty_iff Q B).mpr h0; omega
  have hQ : 0 < Q.numBins := Q.numBins_pos (Nat.pos_of_ne_zero hT)
  let jLast : Fin Q.numBins := ⟨Q.numBins - 1, Nat.sub_lt hQ Nat.one_pos⟩
  have hBLast : 0 < (B jLast).numBins := (B jLast).numBins_pos (Q.length_pos jLast)
  let iLast : Fin (B jLast).numBins := ⟨(B jLast).numBins - 1, Nat.sub_lt hBLast Nat.one_pos⟩
  have hle : (Q.numBins - 1) + 1 ≤ Q.numBins := by omega
  have hN_eq : N = (∑ r : Fin (Q.numBins - 1),
      (B (Fin.castLE (Nat.sub_le Q.numBins 1) r)).numBins) + (B jLast).numBins := by
    have hsum := sum_fin_castLE_succ (fun j ↦ (B j).numBins) (Q.numBins - 1) hle
    have hcast : (∑ r : Fin ((Q.numBins - 1) + 1), (B (Fin.castLE hle r)).numBins) = N :=
      Finset.sum_equiv (finCongr (by omega)) (fun _ ↦ by simp) fun r _ ↦ rfl
    rw [hcast] at hsum
    exact hsum
  have heq : finSigmaFinEquiv ⟨jLast, iLast⟩ = ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩ := by
    ext
    rw [finSigmaFinEquiv_apply]
    dsimp only
    have hsum_rfl : (∑ r : Fin jLast.val, (B (Fin.castLE jLast.isLt.le r)).numBins) =
        ∑ r : Fin (Q.numBins - 1), (B (Fin.castLE (Nat.sub_le Q.numBins 1) r)).numBins := rfl
    have hi_val : iLast.val = (B jLast).numBins - 1 := rfl
    rw [hsum_rfl, hi_val]
    change (∑ r : Fin (Q.numBins - 1),
      (B (Fin.castLE (Nat.sub_le Q.numBins 1) r)).numBins) + ((B jLast).numBins - 1) = N - 1
    omega
  have hsymm : finSigmaFinEquiv.symm ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩ = ⟨jLast, iLast⟩ :=
    finSigmaFinEquiv.symm_apply_eq.mpr heq.symm
  dsimp only
  rw [hsymm]
  dsimp only
  rw [(B jLast).upper_last hBLast, Q.length_def]
  have hle_lu : Q.lower jLast ≤ Q.upper jLast := Q.lower_le_upper jLast
  have hup : Q.upper jLast = T - 1 := Q.upper_last hQ
  omega

private lemma bind_succ_lower {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (k : ℕ) (hk : k + 1 < ∑ j : Fin Q.numBins, (B j).numBins) :
    let kSucc := finSigmaFinEquiv.symm ⟨k + 1, hk⟩
    let kFin := finSigmaFinEquiv.symm ⟨k, Nat.lt_of_succ_lt hk⟩
    Q.lower kSucc.1 + (B kSucc.1).lower kSucc.2 =
      (Q.lower kFin.1 + (B kFin.1).upper kFin.2) + 1 := by
  let N := ∑ j : Fin Q.numBins, (B j).numBins
  let kFin : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  let kSucc : Fin N := ⟨k + 1, hk⟩
  rcases hsymm_fin : finSigmaFinEquiv.symm kFin with ⟨j, i⟩
  have hk_val : k = (∑ r : Fin j.val, (B (Fin.castLE j.isLt.le r)).numBins) + i.val := by
    have h := congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply kFin)
    rw [hsymm_fin, finSigmaFinEquiv_apply] at h
    exact h.symm
  by_cases hi : i.val + 1 < (B j).numBins
  · let i' : Fin (B j).numBins := ⟨i.val + 1, hi⟩
    have heq : finSigmaFinEquiv ⟨j, i'⟩ = kSucc := by
      ext
      rw [finSigmaFinEquiv_apply]
      change (∑ r : Fin j.val, (B (Fin.castLE j.isLt.le r)).numBins) + (i.val + 1) = k + 1
      omega
    have hsymm : finSigmaFinEquiv.symm kSucc = ⟨j, i'⟩ :=
      finSigmaFinEquiv.symm_apply_eq.mpr heq.symm
    have hkSucc_eq : (⟨k + 1, hk⟩ : Fin N) = kSucc := rfl
    dsimp only
    rw [hkSucc_eq, hsymm]
    dsimp only
    rw [(B j).succ_lower i.val hi]
    have hcongr : (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin (B j).numBins) = i := rfl
    rw [hcongr]
    omega
  · have hj : j.val + 1 < Q.numBins := by
      by_contra hge
      have hj_eq : j.val + 1 = Q.numBins := by omega
      have hsum := sum_fin_castLE_succ (fun r ↦ (B r).numBins) j.val hj_eq.le
      have hcast : (∑ r : Fin (j.val + 1), (B (Fin.castLE hj_eq.le r)).numBins) = N :=
        Finset.sum_equiv (finCongr hj_eq) (fun _ ↦ by simp) fun r _ ↦ rfl
      rw [hcast] at hsum
      have hjeq : (⟨j.val, hj_eq.le⟩ : Fin Q.numBins) = j := rfl
      have hsum_rfl : (∑ r : Fin j.val, (B (Fin.castLE (Nat.le_of_succ_le hj_eq.le) r)).numBins) =
          ∑ r : Fin j.val, (B (Fin.castLE j.isLt.le r)).numBins := rfl
      rw [hjeq, hsum_rfl] at hsum
      omega
    let j' : Fin Q.numBins := ⟨j.val + 1, hj⟩
    have hB' : 0 < (B j').numBins := (B j').numBins_pos (Q.length_pos j')
    let i' : Fin (B j').numBins := ⟨0, hB'⟩
    have heq : finSigmaFinEquiv ⟨j', i'⟩ = kSucc := by
      ext
      rw [finSigmaFinEquiv_apply]
      have hsum := sum_fin_castLE_succ (fun r ↦ (B r).numBins) j.val hj.le
      have hjeq : (⟨j.val, hj.le⟩ : Fin Q.numBins) = j := rfl
      have hsum_rfl : (∑ r : Fin j.val, (B (Fin.castLE (Nat.le_of_succ_le hj.le) r)).numBins) =
          ∑ r : Fin j.val, (B (Fin.castLE j.isLt.le r)).numBins := rfl
      rw [hjeq, hsum_rfl] at hsum
      change (∑ r : Fin (j.val + 1), (B (Fin.castLE hj.le r)).numBins) + 0 = k + 1
      rw [hsum]
      omega
    have hsymm : finSigmaFinEquiv.symm kSucc = ⟨j', i'⟩ :=
      finSigmaFinEquiv.symm_apply_eq.mpr heq.symm
    have hBj : 0 < (B j).numBins := Nat.zero_lt_of_lt i.isLt
    have hi_last : i = ⟨(B j).numBins - 1, Nat.sub_lt hBj Nat.one_pos⟩ := by
      ext
      change i.val = (B j).numBins - 1
      omega
    have hkSucc_eq : (⟨k + 1, hk⟩ : Fin N) = kSucc := rfl
    dsimp only
    rw [hkSucc_eq, hsymm]
    dsimp only
    rw [(B j').lower_zero hB', Q.succ_lower j.val hj, hi_last, (B j).upper_last hBj, Q.length_def]
    have hcongr : (⟨j.val, Nat.lt_of_succ_lt hj⟩ : Fin Q.numBins) = j := rfl
    rw [hcongr]
    have hle : Q.lower j ≤ Q.upper j := Q.lower_le_upper j
    omega

/-- Gluing a family of sub-partitions `B j : IntervalPartition (Q.length j)` along an outer
partition `Q : IntervalPartition T`. -/
@[expose, reducible] def bind {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) : IntervalPartition T where
  numBins := ∑ j : Fin Q.numBins, (B j).numBins
  lower k :=
    let p := finSigmaFinEquiv.symm k
    Q.lower p.1 + (B p.1).lower p.2
  upper k :=
    let p := finSigmaFinEquiv.symm k
    Q.lower p.1 + (B p.1).upper p.2
  lower_le_upper := by
    intro k
    exact Nat.add_le_add_left ((B _).lower_le_upper _) _
  empty_iff := by exact bind_empty_iff Q B
  lower_zero := by intro h; exact bind_lower_zero Q B h
  upper_last := by intro h; exact bind_upper_last Q B h
  succ_lower := by intro k hk; exact bind_succ_lower Q B k hk

@[simp] lemma bind_numBins {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) :
    (Q.bind B).numBins = ∑ j : Fin Q.numBins, (B j).numBins := by rfl

lemma bind_lower {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).lower (finSigmaFinEquiv ⟨j, i⟩) = Q.lower j + (B j).lower i := by
  dsimp [bind]
  rw [finSigmaFinEquiv.symm_apply_apply]

lemma bind_upper {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).upper (finSigmaFinEquiv ⟨j, i⟩) = Q.lower j + (B j).upper i := by
  dsimp [bind]
  rw [finSigmaFinEquiv.symm_apply_apply]

@[simp] lemma bind_length {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩) = (B j).length i := by
  rw [length_def, bind_lower, bind_upper, (B j).length_def]
  omega

@[simp] lemma bind_binSet {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).binSet (finSigmaFinEquiv ⟨j, i⟩) = ((B j).binSet i).map (Q.blockEmbed j) := by
  ext y
  simp only [mem_binSet_iff, Finset.mem_map]
  rw [finSigmaFinEquiv.symm_apply_apply]
  dsimp only
  constructor
  · rintro ⟨hy1, hy2⟩
    have hlt : (B j).upper i < Q.length j := (B j).upper_lt i
    have hx : y.val - Q.lower j < Q.length j := by omega
    refine ⟨⟨y.val - Q.lower j, hx⟩, ⟨?_, ?_⟩, Fin.ext ?_⟩
    · dsimp only [Fin.val_mk]; omega
    · dsimp only [Fin.val_mk]; omega
    · simp only [blockEmbed_apply]
      omega
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    simp only [blockEmbed_apply]
    omega

/-- Image characterization of each bin set of `Q.bind B`. -/
theorem bind_binSet_eq_image {T : ℕ} (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).binSet (finSigmaFinEquiv ⟨j, i⟩) =
      ((B j).binSet i).image fun x : Fin (Q.length j) ↦
        ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩ := by
  rw [bind_binSet, Finset.map_eq_image]
  rfl

/-- Summation over bins of `Q.bind B` splits into a double sum over `j` and `i`. -/
theorem sum_bind {T : ℕ} {M : Type*} [AddCommMonoid M] (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (f : Fin (Q.bind B).numBins → M) :
    (∑ k : Fin (Q.bind B).numBins, f k) =
      ∑ j : Fin Q.numBins, ∑ i : Fin (B j).numBins, f (finSigmaFinEquiv ⟨j, i⟩) := by
  rw [← finSigmaFinEquiv.sum_comp f, Fintype.sum_sigma]

end Constructors

/-! ### Bin weights, partial entropies, and binned bit costs -/

section BitCost

variable {T : ℕ}

/-- Total probability mass assigned by `p : PMF (Fin T)` to bin `i` of `B`. -/
def weight (B : IntervalPartition T) (p : PMF (Fin T)) (i : Fin B.numBins) : ℝ :=
  ∑ x ∈ B.binSet i, (p x).toReal

/-- Definitional unfolding of `IntervalPartition.weight`. -/
lemma weight_def (B : IntervalPartition T) (p : PMF (Fin T)) (i : Fin B.numBins) :
    B.weight p i = ∑ x ∈ B.binSet i, (p x).toReal := by rfl

/-- Bin weights are nonnegative. -/
theorem weight_nonneg (B : IntervalPartition T) (p : PMF (Fin T)) (i : Fin B.numBins) :
    0 ≤ B.weight p i :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Bin weights are at most `1`. -/
theorem weight_le_one (B : IntervalPartition T) (p : PMF (Fin T)) (i : Fin B.numBins) :
    B.weight p i ≤ 1 := by
  rw [B.weight_def, ← p.sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Bin weights sum to `1` across all bins of `B`. -/
theorem sum_weight (B : IntervalPartition T) (p : PMF (Fin T)) :
    ∑ i : Fin B.numBins, B.weight p i = 1 := by
  calc
    ∑ i : Fin B.numBins, B.weight p i
      = ∑ i : Fin B.numBins, ∑ x ∈ B.binSet i, (p x).toReal := rfl
    _ = ∑ x ∈ Finset.univ.biUnion B.binSet, (p x).toReal :=
        (Finset.sum_biUnion (by simpa using B.pairwiseDisjoint_binSet)).symm
    _ = ∑ x : Fin T, (p x).toReal := by rw [B.biUnion_binSet]
    _ = 1 := p.sum_toReal_eq_one

private lemma map_rev_apply (p : PMF (Fin T)) (x : Fin T) :
    p.map Fin.rev x = p (Fin.rev x) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.rev x)]
  · simp [Fin.rev_rev]
  · intro y _ hy
    have hne : x ≠ Fin.rev y := fun h ↦ hy (by rw [h, Fin.rev_rev])
    simp [hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Reversing `B` transforms bin weights by pushing forward `p` along `Fin.rev`. -/
theorem weight_reverse (B : IntervalPartition T) (p : PMF (Fin T)) (i : Fin B.numBins) :
    B.reverse.weight p i = B.weight (p.map Fin.rev) (Fin.rev i) := by
  rw [B.reverse.weight_def, B.reverse_binSet, Finset.sum_map, B.weight_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [map_rev_apply]

/-- Base-`D` partial Shannon entropy of `p` restricted to bin `i` of `B`. -/
def partialEntropyBase (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) : ℝ :=
  (∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal) / Real.log D

/-- Definitional unfolding of `IntervalPartition.partialEntropyBase`. -/
lemma partialEntropyBase_def (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) :
    B.partialEntropyBase D p i =
      (∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal) / Real.log D := by rfl

/-- Partial entropies are nonnegative for every base `D`. -/
theorem partialEntropyBase_nonneg (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) : 0 ≤ B.partialEntropyBase D p i := by
  rw [B.partialEntropyBase_def]
  have hsum : 0 ≤ ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal :=
    Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_nonneg hsum (Real.log_natCast_nonneg D)

/-- Partial entropies across all bins of `B` sum to `pmfEntropyBase D p`. -/
theorem sum_partialEntropyBase (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T)) :
    ∑ i : Fin B.numBins, B.partialEntropyBase D p i = pmfEntropyBase D p := by
  rw [pmfEntropyBase_def]
  simp only [partialEntropyBase_def, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_biUnion (by simpa using B.pairwiseDisjoint_binSet), B.biUnion_binSet]

/-- Base-`D` bit cost contributed by bin `i` of `B` under `p`:
`(w_i * log(length i) + negMulLog(w_i)) / log D`. -/
def binBitCostBase (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) : ℝ :=
  (B.weight p i * Real.log (B.length i) + Real.negMulLog (B.weight p i)) / Real.log D

/-- Definitional unfolding of `IntervalPartition.binBitCostBase`. -/
lemma binBitCostBase_def (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) :
    B.binBitCostBase D p i =
      (B.weight p i * Real.log (B.length i) + Real.negMulLog (B.weight p i)) /
        Real.log D := by rfl

/-- When `B.weight p i ≠ 0`, `B.binBitCostBase D p i` factors as
`w_i * (log(length i) / log D - log(w_i) / log D)`. -/
theorem binBitCostBase_eq_of_ne_zero (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    {i : Fin B.numBins} (_hw : B.weight p i ≠ 0) :
    B.binBitCostBase D p i =
      B.weight p i * (Real.log (B.length i) / Real.log D -
        Real.log (B.weight p i) / Real.log D) := by
  rw [B.binBitCostBase_def, Real.negMulLog_def]
  ring

/-- When `B.weight p i = 0`, `B.binBitCostBase D p i = 0`. -/
@[simp] lemma binBitCostBase_of_eq_zero (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    {i : Fin B.numBins} (hw : B.weight p i = 0) :
    B.binBitCostBase D p i = 0 := by
  rw [B.binBitCostBase_def, hw, zero_mul, Real.negMulLog_zero, add_zero, zero_div]

/-- Every bin bit cost is nonnegative. -/
theorem binBitCostBase_nonneg (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T))
    (i : Fin B.numBins) : 0 ≤ B.binBitCostBase D p i := by
  rw [B.binBitCostBase_def]
  have hw0 : 0 ≤ B.weight p i := B.weight_nonneg p i
  have hw1 : B.weight p i ≤ 1 := B.weight_le_one p i
  have hlogL : 0 ≤ Real.log (B.length i) := Real.log_natCast_nonneg _
  have hnum : 0 ≤ B.weight p i * Real.log (B.length i) + Real.negMulLog (B.weight p i) :=
    add_nonneg (mul_nonneg hw0 hlogL) (Real.negMulLog_nonneg hw0 hw1)
  rcases eq_or_ne D 0 with rfl | _
  · simp
  · exact div_nonneg hnum (Real.log_natCast_nonneg D)

/-- Total base-`D` binned bit cost of `B` under `p`. -/
def bitCostBase (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T)) : ℝ :=
  ∑ i : Fin B.numBins, B.binBitCostBase D p i

/-- Definitional unfolding of `IntervalPartition.bitCostBase`. -/
lemma bitCostBase_def (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T)) :
    B.bitCostBase D p = ∑ i : Fin B.numBins, B.binBitCostBase D p i := by rfl

/-- Total binned bit cost is nonnegative. -/
theorem bitCostBase_nonneg (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T)) :
    0 ≤ B.bitCostBase D p :=
  Finset.sum_nonneg fun i _ ↦ B.binBitCostBase_nonneg D p i

/-- Reversing `B` transforms `bitCostBase` by pushing forward `p` along `Fin.rev`. -/
theorem bitCostBase_reverse (B : IntervalPartition T) (D : ℕ) (p : PMF (Fin T)) :
    B.reverse.bitCostBase D p = B.bitCostBase D (p.map Fin.rev) := by
  rw [B.reverse.bitCostBase_def, B.bitCostBase_def]
  have hterm : ∀ i : Fin B.numBins,
      B.reverse.binBitCostBase D p i = B.binBitCostBase D (p.map Fin.rev) (Fin.rev i) := by
    intro i
    simp only [binBitCostBase_def, B.weight_reverse, B.reverse_length]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact Equiv.sum_comp (Fin.revPerm : Fin B.numBins ≃ Fin B.numBins)
    (fun j ↦ B.binBitCostBase D (p.map Fin.rev) j)

/-- On a trivial (singleton) bin `i`, `B.binBitCostBase D p i = B.partialEntropyBase D p i`. -/
theorem binBitCostBase_eq_partialEntropyBase_of_isTrivial (B : IntervalPartition T) (D : ℕ)
    (p : PMF (Fin T)) {i : Fin B.numBins} (hi : B.IsTrivial i) :
    B.binBitCostBase D p i = B.partialEntropyBase D p i := by
  have hlen : B.length i = 1 := (B.isTrivial_iff i).mp hi
  have hlu : B.lower i = B.upper i := (B.isTrivial_iff_lower_eq_upper i).mp hi
  let x₀ : Fin T := ⟨B.lower i, B.lower_lt i⟩
  have hbin : B.binSet i = {x₀} := by
    ext x
    simp only [B.mem_binSet_iff, Finset.mem_singleton, Fin.ext_iff, x₀]
    omega
  have hw : B.weight p i = (p x₀).toReal := by
    rw [B.weight_def, hbin, Finset.sum_singleton]
  have hent : ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal = Real.negMulLog (p x₀).toReal := by
    rw [hbin, Finset.sum_singleton]
  rw [B.binBitCostBase_def, B.partialEntropyBase_def, hlen, Nat.cast_one, Real.log_one, mul_zero,
    zero_add, hw, hent]

private lemma sum_negMulLog_binSet_le (B : IntervalPartition T) (p : PMF (Fin T))
    (i : Fin B.numBins) :
    ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal ≤
      B.weight p i * Real.log (B.length i) + Real.negMulLog (B.weight p i) := by
  set w : ℝ := B.weight p i
  set L : ℝ := (B.length i : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (B.length_pos i)
  rcases eq_or_ne w 0 with hw0 | hw_ne
  · have hpx0 : ∀ x ∈ B.binSet i, (p x).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hw0
    have hlhs : ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hpx0 x hx]
    rw [hlhs, hw0, zero_mul, Real.negMulLog_zero, add_zero]
  · have hw_pos : 0 < w := lt_of_le_of_ne (B.weight_nonneg p i) (Ne.symm hw_ne)
    set m : ℝ := w / L
    have hm_pos : 0 < m := div_pos hw_pos hL_pos
    have hkl_nn : 0 ≤ ∑ x ∈ B.binSet i, m * klFun ((p x).toReal / m) :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg hm_pos.le (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hm_pos.le))
    have hterm : ∀ x ∈ B.binSet i, m * klFun ((p x).toReal / m) =
        -Real.negMulLog (p x).toReal - (p x).toReal * Real.log m + m - (p x).toReal := by
      intro x _
      rcases eq_or_ne (p x).toReal 0 with hpx0 | hpx_ne
      · simp [klFun_apply, hpx0]
      · have hpx_pos : 0 < (p x).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx_ne)
        rw [klFun_apply, Real.negMulLog_def, Real.log_div hpx_pos.ne' hm_pos.ne']
        field_simp [hm_pos.ne']
    have hsum_kl : ∑ x ∈ B.binSet i, m * klFun ((p x).toReal / m) =
        (w * Real.log L + Real.negMulLog w) -
          ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := by
      calc
        ∑ x ∈ B.binSet i, m * klFun ((p x).toReal / m)
          = ∑ x ∈ B.binSet i,
              (-Real.negMulLog (p x).toReal - (p x).toReal * Real.log m + m - (p x).toReal) :=
            Finset.sum_congr rfl hterm
        _ = -(∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal) -
              (∑ x ∈ B.binSet i, (p x).toReal) * Real.log m +
              (B.binSet i).card * m - ∑ x ∈ B.binSet i, (p x).toReal := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
              ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        _ = -(∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal) - w * (Real.log w - Real.log L) +
              L * (w / L) - w := by
            rw [← B.weight_def p i, B.card_binSet i, Real.log_div hw_pos.ne' hL_pos.ne']
        _ = (w * Real.log L + Real.negMulLog w) -
              ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := by
            rw [Real.negMulLog_def, mul_div_cancel₀ _ hL_pos.ne']
            ring
    linarith

/-- For `2 ≤ D`, the partial entropy of each bin is at most its binned bit cost. -/
theorem partialEntropyBase_le_binBitCostBase (B : IntervalPartition T) {D : ℕ} (hD : 2 ≤ D)
    (p : PMF (Fin T)) (i : Fin B.numBins) :
    B.partialEntropyBase D p i ≤ B.binBitCostBase D p i := by
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  rw [B.partialEntropyBase_def, B.binBitCostBase_def]
  exact div_le_div_of_nonneg_right (sum_negMulLog_binSet_le B p i) hlogD.le

/-- For `2 ≤ D`, base-`D` Shannon entropy is at most the total binned bit cost
`B.bitCostBase D p`. -/
theorem pmfEntropyBase_le_bitCostBase (B : IntervalPartition T) {D : ℕ} (hD : 2 ≤ D)
    (p : PMF (Fin T)) : pmfEntropyBase D p ≤ B.bitCostBase D p := by
  rw [← B.sum_partialEntropyBase D p, B.bitCostBase_def]
  exact Finset.sum_le_sum fun i _ ↦ B.partialEntropyBase_le_binBitCostBase hD p i

private lemma negMulLog_weight_le_sum (B : IntervalPartition T) (p : PMF (Fin T))
    (i : Fin B.numBins) :
    Real.negMulLog (B.weight p i) ≤ ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := by
  set w : ℝ := B.weight p i
  rcases eq_or_ne w 0 with hw0 | _
  · rw [hw0, Real.negMulLog_zero]
    exact Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))
  · have hterm : ∀ x ∈ B.binSet i, -(p x).toReal * Real.log w ≤ Real.negMulLog (p x).toReal := by
      intro x hx
      rcases eq_or_ne (p x).toReal 0 with hpx0 | hpx_ne
      · simp [hpx0]
      · have hpx_pos : 0 < (p x).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx_ne)
        have hpx_le : (p x).toReal ≤ w :=
          Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hx
        rw [Real.negMulLog_def]
        exact mul_le_mul_of_nonpos_left (Real.log_le_log hpx_pos hpx_le)
          (neg_nonpos.mpr hpx_pos.le)
    have hw_def : w = ∑ x ∈ B.binSet i, (p x).toReal := rfl
    calc
      Real.negMulLog w = -w * Real.log w := by rw [Real.negMulLog_def]
      _ = -(∑ x ∈ B.binSet i, (p x).toReal) * Real.log w := by rw [hw_def]
      _ = ∑ x ∈ B.binSet i, -(p x).toReal * Real.log w := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      _ ≤ ∑ x ∈ B.binSet i, Real.negMulLog (p x).toReal := Finset.sum_le_sum hterm

/-- Per-bin upper bound on the gap `B.binBitCostBase D p i - B.partialEntropyBase D p i`. -/
theorem binBitCostBase_sub_partialEntropyBase_le (B : IntervalPartition T) {D : ℕ} (hD : 2 ≤ D)
    (p : PMF (Fin T)) (i : Fin B.numBins) :
    B.binBitCostBase D p i - B.partialEntropyBase D p i ≤
      B.weight p i * Real.log (B.length i) / Real.log D := by
  have hlogD : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  rw [B.binBitCostBase_def, B.partialEntropyBase_def, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ hlogD.le
  linarith [negMulLog_weight_le_sum B p i]

/-- For `2 ≤ D`, the binned bit cost of `discrete T` equals `pmfEntropyBase D p`. -/
theorem bitCostBase_discrete {D : ℕ} (hD : 2 ≤ D) (T : ℕ) (p : PMF (Fin T)) :
    (discrete T).bitCostBase D p = pmfEntropyBase D p := by
  refine le_antisymm ?_ ((discrete T).pmfEntropyBase_le_bitCostBase hD p)
  rw [← sub_nonpos, (discrete T).bitCostBase_def, ← (discrete T).sum_partialEntropyBase D p,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ ↦
    (discrete T).binBitCostBase_sub_partialEntropyBase_le hD p i).trans_eq ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [discrete_length]
  simp

/-- For `2 ≤ D` and `0 < T`, the binned bit cost of `single T hT` exceeds `pmfEntropyBase D p`
by at most `log T / log D`. -/
theorem bitCostBase_single_sub_le {D : ℕ} (hD : 2 ≤ D) {T : ℕ} (hT : 0 < T) (p : PMF (Fin T)) :
    (single T hT).bitCostBase D p - pmfEntropyBase D p ≤ Real.log T / Real.log D := by
  rw [(single T hT).bitCostBase_def, ← (single T hT).sum_partialEntropyBase D p,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ ↦
    (single T hT).binBitCostBase_sub_partialEntropyBase_le hD p i).trans_eq ?_
  have hterm : ∀ i : Fin (single T hT).numBins,
      (single T hT).weight p i * Real.log ((single T hT).length i) / Real.log D =
        (single T hT).weight p i * (Real.log T / Real.log D) := fun i ↦ by
    rw [single_length]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, (single T hT).sum_weight, one_mul]

/-! ### Conditional block distributions and mixture decomposition -/

/-- Conditional distribution of `p : PMF (Fin T)` restricted to bin `j` of `Q` (for
`Q.weight p j ≠ 0`), reindexed onto `Fin (Q.length j)`. -/
def blockPMF (Q : IntervalPartition T) (p : PMF (Fin T)) (j : Fin Q.numBins)
    (hj : Q.weight p j ≠ 0) : PMF (Fin (Q.length j)) :=
  PMF.ofFintype (fun x : Fin (Q.length j) ↦
    ENNReal.ofReal ((p (Q.blockEmbed j x)).toReal / Q.weight p j)) (by
    have hnn : ∀ x ∈ (Finset.univ : Finset (Fin (Q.length j))),
        0 ≤ (p (Q.blockEmbed j x)).toReal / Q.weight p j :=
      fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg (Q.weight_nonneg p j)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div]
    have hsum : ∑ x : Fin (Q.length j), (p (Q.blockEmbed j x)).toReal = Q.weight p j := by
      rw [← Finset.sum_map Finset.univ (Q.blockEmbed j) (fun y ↦ (p y).toReal),
        Q.map_univ_blockEmbed j, Q.weight_def]
    rw [hsum, div_self hj, ENNReal.ofReal_one])

/-- Definitional unfolding of `IntervalPartition.blockPMF`. -/
lemma blockPMF_def (Q : IntervalPartition T) (p : PMF (Fin T)) (j : Fin Q.numBins)
    (hj : Q.weight p j ≠ 0) :
    (Q.blockPMF p j hj : Fin (Q.length j) → ℝ≥0∞) =
      fun x ↦ ENNReal.ofReal ((p (Q.blockEmbed j x)).toReal / Q.weight p j) := by rfl

/-- Pointwise evaluation of `Q.blockPMF p j hj`. -/
@[simp, grind =] lemma blockPMF_apply (Q : IntervalPartition T) (p : PMF (Fin T))
    (j : Fin Q.numBins) (hj : Q.weight p j ≠ 0) (x : Fin (Q.length j)) :
    Q.blockPMF p j hj x = ENNReal.ofReal ((p (Q.blockEmbed j x)).toReal / Q.weight p j) := by
  rfl

/-- Real-valued pointwise evaluation of `Q.blockPMF p j hj`. -/
lemma blockPMF_apply_toReal (Q : IntervalPartition T) (p : PMF (Fin T))
    (j : Fin Q.numBins) (hj : Q.weight p j ≠ 0) (x : Fin (Q.length j)) :
    (Q.blockPMF p j hj x).toReal =
      (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal / Q.weight p j := by
  rw [blockPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg ENNReal.toReal_nonneg (Q.weight_nonneg p j))]
  rfl

private def bitCostNum {N : ℕ} (P : IntervalPartition N) (q : PMF (Fin N)) : ℝ :=
  ∑ i : Fin P.numBins, (P.weight q i * Real.log (P.length i) + Real.negMulLog (P.weight q i))

private lemma bitCostBase_eq_bitCostNum_div {N : ℕ} (P : IntervalPartition N) (D : ℕ)
    (q : PMF (Fin N)) :
    P.bitCostBase D q = P.bitCostNum q / Real.log D := by
  rw [P.bitCostBase_def, bitCostNum, Finset.sum_div]
  rfl

private lemma bind_weight_eq (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) (p : PMF (Fin T))
    (j : Fin Q.numBins) (i : Fin (B j).numBins) :
    (Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) =
      ∑ x ∈ (B j).binSet i, (p (Q.blockEmbed j x)).toReal := by
  rw [weight_def, bind_binSet, Finset.sum_map]

private lemma bind_bitCostNum_block_zero (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) (p : PMF (Fin T))
    {j : Fin Q.numBins} (hw : Q.weight p j = 0) :
    (∑ i : Fin (B j).numBins,
        ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) *
            Real.log ((Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩)) +
          Real.negMulLog ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩)))) -
      ∑ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal = 0 := by
  have hpx0 : ∀ x : Fin (Q.length j), (p (Q.blockEmbed j x)).toReal = 0 := by
    have hsum0 : ∑ x : Fin (Q.length j), (p (Q.blockEmbed j x)).toReal = 0 := by
      rw [← Finset.sum_map Finset.univ (Q.blockEmbed j) (fun y ↦ (p y).toReal),
        Q.map_univ_blockEmbed j, ← Q.weight_def p j, hw]
    exact fun x ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      hsum0 x (Finset.mem_univ x)
  have hsum1 : ∑ i : Fin (B j).numBins,
      ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) *
          Real.log ((Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩)) +
        Real.negMulLog ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hwi : (Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) = 0 := by
      rw [bind_weight_eq]
      exact Finset.sum_eq_zero fun x _ ↦ hpx0 x
    simp [hwi]
  have hsum2 : ∑ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hpx0 x]
  rw [hsum1, hsum2, sub_self]

private lemma bind_bitCostNum_block_ne_zero (Q : IntervalPartition T)
    (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j)) (p : PMF (Fin T))
    {j : Fin Q.numBins} (hw : Q.weight p j ≠ 0) (q : PMF (Fin (Q.length j)))
    (hq : ∀ x : Fin (Q.length j),
      (q x).toReal = (p (Q.blockEmbed j x)).toReal / Q.weight p j) :
    (∑ i : Fin (B j).numBins,
        ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) *
            Real.log ((Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩)) +
          Real.negMulLog ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩)))) -
      ∑ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal =
      Q.weight p j *
        ((B j).bitCostNum q - ∑ x : Fin (Q.length j), Real.negMulLog (q x).toReal) := by
  set W : ℝ := Q.weight p j
  have hpx_eq : ∀ x : Fin (Q.length j), (p (Q.blockEmbed j x)).toReal = W * (q x).toReal :=
    fun x ↦ by rw [hq x, mul_div_cancel₀ _ hw]
  have hwi_eq : ∀ i : Fin (B j).numBins,
      (Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) = W * (B j).weight q i := fun i ↦ by
    rw [bind_weight_eq, (B j).weight_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hpx_eq x
  have hsum1 : ∑ i : Fin (B j).numBins,
      ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) *
          Real.log ((Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩)) +
        Real.negMulLog ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩))) =
      W * (B j).bitCostNum q + Real.negMulLog W := by
    have hterm : ∀ i : Fin (B j).numBins,
        (Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩) *
            Real.log ((Q.bind B).length (finSigmaFinEquiv ⟨j, i⟩)) +
          Real.negMulLog ((Q.bind B).weight p (finSigmaFinEquiv ⟨j, i⟩)) =
          W * ((B j).weight q i * Real.log ((B j).length i) + Real.negMulLog ((B j).weight q i)) +
            (B j).weight q i * Real.negMulLog W := fun i ↦ by
      rw [hwi_eq i, bind_length, Real.negMulLog_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, (B j).sum_weight q, one_mul]
    rfl
  have hsum2 : ∑ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal =
      W * (∑ x : Fin (Q.length j), Real.negMulLog (q x).toReal) + Real.negMulLog W := by
    have hterm : ∀ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal =
        W * Real.negMulLog (q x).toReal + (q x).toReal * Real.negMulLog W := fun x ↦ by
      rw [hpx_eq x, Real.negMulLog_mul]
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
  rw [hsum1, hsum2]
  ring

/-- Exact mixture / conditional decomposition of the excess bit cost
`(Q.bind B).bitCostBase D p - pmfEntropyBase D p` across outer bins `j` of `Q`. -/
theorem bitCostBase_bind_sub_pmfEntropyBase
    (Q : IntervalPartition T) (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (D : ℕ) (p : PMF (Fin T))
    (pBlock : ∀ j : Fin Q.numBins, Q.weight p j ≠ 0 → PMF (Fin (Q.length j)))
    (hpBlock : ∀ (j : Fin Q.numBins) (hj : Q.weight p j ≠ 0) (x : Fin (Q.length j)),
      (pBlock j hj x).toReal =
        (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal / Q.weight p j) :
    (Q.bind B).bitCostBase D p - pmfEntropyBase D p =
      ∑ j : Fin Q.numBins, if h : Q.weight p j = 0 then 0 else
        Q.weight p j * ((B j).bitCostBase D (pBlock j h) - pmfEntropyBase D (pBlock j h)) := by
  rcases eq_or_ne (Real.log D) 0 with hlog0 | _
  · simp [bitCostBase_def, binBitCostBase_def, pmfEntropyBase_def, hlog0]
  · have hent_split : ∑ x : Fin T, Real.negMulLog (p x).toReal =
        ∑ j : Fin Q.numBins,
          ∑ x : Fin (Q.length j), Real.negMulLog (p (Q.blockEmbed j x)).toReal := by
      rw [← Q.biUnion_binSet, Finset.sum_biUnion (by simpa using Q.pairwiseDisjoint_binSet)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Q.map_univ_blockEmbed j, Finset.sum_map]
    have hnum : (Q.bind B).bitCostNum p - ∑ x : Fin T, Real.negMulLog (p x).toReal =
        ∑ j : Fin Q.numBins, if h : Q.weight p j = 0 then 0 else
          Q.weight p j * ((B j).bitCostNum (pBlock j h) -
            ∑ x : Fin (Q.length j), Real.negMulLog (pBlock j h x).toReal) := by
      rw [bitCostNum, sum_bind, hent_split, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hw : Q.weight p j = 0
      · rw [dite_eq_left hw]
        exact bind_bitCostNum_block_zero Q B p hw
      · rw [dite_eq_right hw]
        exact bind_bitCostNum_block_ne_zero Q B p hw (pBlock j hw) (hpBlock j hw)
    rw [bitCostBase_eq_bitCostNum_div, pmfEntropyBase_def, ← sub_div, hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hw : Q.weight p j = 0
    · simp [hw]
    · rw [dite_eq_right hw, dite_eq_right hw, bitCostBase_eq_bitCostNum_div, pmfEntropyBase_def]
      ring

/-- Conditional decomposition of `(Q.bind B).bitCostBase D p - pmfEntropyBase D p` instantiated with
`Q.blockPMF p`. -/
theorem bitCostBase_bind_sub_pmfEntropyBase_blockPMF
    (Q : IntervalPartition T) (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (D : ℕ) (p : PMF (Fin T)) :
    (Q.bind B).bitCostBase D p - pmfEntropyBase D p =
      ∑ j : Fin Q.numBins, if h : Q.weight p j = 0 then 0 else
        Q.weight p j *
          ((B j).bitCostBase D (Q.blockPMF p j h) - pmfEntropyBase D (Q.blockPMF p j h)) :=
  bitCostBase_bind_sub_pmfEntropyBase Q B D p (Q.blockPMF p) (Q.blockPMF_apply_toReal p)

/-- Conditional decomposition of `(Q.bind B).bitCostBase D p - pmfEntropyBase D p` for an
unconditionally indexed family `pBlock : ∀ j : Fin Q.numBins, PMF (Fin (Q.length j))`. -/
theorem bitCostBase_bind_sub_pmfEntropyBase_of_forall
    (Q : IntervalPartition T) (B : ∀ j : Fin Q.numBins, IntervalPartition (Q.length j))
    (D : ℕ) (p : PMF (Fin T))
    (pBlock : ∀ j : Fin Q.numBins, PMF (Fin (Q.length j)))
    (hpBlock : ∀ (j : Fin Q.numBins), Q.weight p j ≠ 0 → ∀ (x : Fin (Q.length j)),
      (pBlock j x).toReal =
        (p ⟨Q.lower j + x.val, Q.add_lt_of_lt_length j x.isLt⟩).toReal / Q.weight p j) :
    (Q.bind B).bitCostBase D p - pmfEntropyBase D p =
      ∑ j : Fin Q.numBins, if Q.weight p j = 0 then 0 else
        Q.weight p j * ((B j).bitCostBase D (pBlock j) - pmfEntropyBase D (pBlock j)) := by
  rw [bitCostBase_bind_sub_pmfEntropyBase Q B D p (fun j _ ↦ pBlock j) hpBlock]
  simp only [dite_eq_ite]

end BitCost

/-! ### Non-vacuity witnesses on `Fin 4` -/

section Witnesses

/-- Non-trivial two-bin partition of `Fin 4` into `[0, 1]` and `[2, 3]` with positive gap on a
non-uniform distribution. -/
theorem exists_fin_four_partition_strict_bitCost_gap :
    ∃ (B : IntervalPartition 4) (p : PMF (Fin 4)),
      B.numBins = 2 ∧
      (∀ i : Fin B.numBins, ¬ B.IsTrivial i) ∧
      pmfEntropyBase 2 p < B.bitCostBase 2 p := by
  let B : IntervalPartition 4 :=
    { numBins := 2
      lower := ![0, 2]
      upper := ![1, 3]
      lower_le_upper := by intro i; fin_cases i <;> decide
      empty_iff := by decide
      lower_zero := by intro _; rfl
      upper_last := by intro _; rfl
      succ_lower := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        rfl }
  let w : Fin 4 → ℝ≥0∞ := ![2⁻¹, 0, 4⁻¹, 4⁻¹]
  have hw_sum : ∑ x : Fin 4, w x = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [w]
    have h22 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
      norm_num
    rw [add_zero, add_assoc, ← h22, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one,
      ENNReal.inv_two_add_inv_two]
  let p : PMF (Fin 4) := PMF.ofFintype w hw_sum
  have hnot_triv : ∀ i : Fin B.numBins, ¬ B.IsTrivial i := by
    intro i hi
    fin_cases i <;> simp [B, isTrivial_iff, length_def] at hi
  have hp0 : (p 0).toReal = 1 / 2 := by simp [p, w]
  have hp1 : (p 1).toReal = 0 := by simp [p, w]
  have hp2 : (p 2).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hp3 : (p 3).toReal = 1 / 4 := by change (4⁻¹ : ℝ≥0∞).toReal = 1 / 4; norm_num
  have hw0 : B.weight p 0 = 1 / 2 := by
    rw [B.weight_def]
    have hbin : B.binSet 0 = {0, 1} := by
      ext x
      fin_cases x <;> simp [B, mem_binSet_iff]
    rw [hbin, Finset.sum_pair (by decide), hp0, hp1, add_zero]
  have hw1 : B.weight p 1 = 1 / 2 := by
    rw [B.weight_def]
    have hbin : B.binSet 1 = {2, 3} := by
      ext x
      fin_cases x <;> simp [B, mem_binSet_iff]
    rw [hbin, Finset.sum_pair (by decide), hp2, hp3]
    norm_num
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hent : pmfEntropyBase 2 p = 3 / 2 := by
    rw [pmfEntropyBase_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
    simp only [Real.negMulLog_def, hlog_half, hlog4, Nat.cast_ofNat]
    field_simp [hlog2]
    ring
  have hcost : B.bitCostBase 2 p = 2 := by
    rw [B.bitCostBase_def, Fin.sum_univ_two, B.binBitCostBase_def, B.binBitCostBase_def]
    have hlen0 : B.length 0 = 2 := rfl
    have hlen1 : B.length 1 = 2 := rfl
    rw [hlen0, hlen1, hw0, hw1]
    simp only [Real.negMulLog_def, hlog_half, Nat.cast_ofNat]
    field_simp [hlog2]
    ring
  refine ⟨B, p, rfl, hnot_triv, ?_⟩
  linarith

end Witnesses

end IntervalPartition

end PaperLib.InformationTheory

end
