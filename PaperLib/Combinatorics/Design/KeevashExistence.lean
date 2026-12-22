/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import PaperLib.Combinatorics.Design.TDesignAdmissibility
public import PaperLib.Meta.Megatheorem

import Mathlib.Data.Set.Finite.Basic
import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

/-!
# Asymptotic Existence of Group Divisible and Combinatorial `t`-Designs

Focused megatheorem pillar, base-case and hypothesis-sharpness obstructions under standard Lean
axioms, and `@[megatheorem_corollary]` suite for the uniform asymptotic existence of simple group
divisible `t`-`(m, q, L, lam)`-designs (`PaperLib.BlockDesign.exists_threshold_isTGDD_fin`) and
Keevash's asymptotic existence theorem for simple combinatorial `t`-`(v, k, l)`-designs
(`PaperLib.BlockDesign.exists_threshold_isTDesign_fin`):

1. **Base Cases and Sharpness Obstructions (under standard Lean axioms)**: complete `0`-design
   spectrum, `steinerExceptionalSet k 0 = ∅`, `steinerExceptionalSet k k = ∅`,
   `steinerExceptionalSet k 1 = ∅`, `steinerExceptionalSet 2 1 = ∅`, sharpness of `t < k` when
   `2 ≤ l`, sharpness of `1 ≤ l` and admissibility, non-emptiness of `steinerExceptionalSet 6 2`
   (`16` and `21`) via Fisher's inequality `PaperLib.BlockDesign.IsBIBD.le_card_blocks`, and GDD
   base-case and sharpness results (`PaperLib.BlockDesign.exists_isTGDD_one_self_one`,
   `PaperLib.BlockDesign.not_exists_isTGDD_self_of_two_le_lam`,
   `PaperLib.BlockDesign.not_exists_isTGDD_zero_groupSize`,
   `PaperLib.BlockDesign.not_exists_isTGDD_zero_index`,
   `PaperLib.BlockDesign.not_exists_isTGDD_lt_blockSize`).
2. **Unified Asymptotic `t`-GDD Existence (`megatheorem`) and `@[megatheorem_corollary]` Suite**:
   `PaperLib.BlockDesign.exists_threshold_isTGDD_fin` (Keevash ICM 2018; Glock–Kühn–Lo–Osthus 2023;
   Mohácsy 2011; Liu 2007; Wilson 1975), together with
   `PaperLib.BlockDesign.exists_threshold_isTDesign_fin` (derived at `q = 1`), universe-polymorphic
   `t`-design, BIBD, and Steiner thresholds, `PaperLib.BlockDesign.finite_steinerExceptionalSet`,
   `PaperLib.BlockDesign.exists_finite_exceptional_steiner_isTDesign`, and
   `PaperLib.BlockDesign.infinite_setOf_exists_isTDesign`.

## Main results

- `PaperLib.BlockDesign.exists_isTDesign_zero_iff`,
  `PaperLib.BlockDesign.exists_threshold_isTDesign_zero`,
  `PaperLib.BlockDesign.steinerExceptionalSet_self`,
  `PaperLib.BlockDesign.steinerExceptionalSet_zero`,
  `PaperLib.BlockDesign.steinerExceptionalSet_one`,
  `PaperLib.BlockDesign.steinerExceptionalSet_two_one`,
  `PaperLib.BlockDesign.not_exists_isTDesign_self_of_two_le`,
  `PaperLib.BlockDesign.not_exists_threshold_isTDesign_self_of_two_le`,
  `PaperLib.BlockDesign.IsBIBD.le_card_blocks`,
  `PaperLib.BlockDesign.mem_steinerExceptionalSet_six_two_sixteen`,
  `PaperLib.BlockDesign.nonempty_steinerExceptionalSet_six_two`.
- `PaperLib.BlockDesign.exists_isTGDD_one_self_one`,
  `PaperLib.BlockDesign.not_exists_isTGDD_self_of_two_le_lam`,
  `PaperLib.BlockDesign.not_exists_isTGDD_zero_groupSize`,
  `PaperLib.BlockDesign.not_exists_isTGDD_zero_index`,
  `PaperLib.BlockDesign.not_exists_isTGDD_lt_blockSize`,
  `PaperLib.BlockDesign.exists_threshold_isTGDD_fin`.
- `PaperLib.BlockDesign.exists_threshold_isTDesign_fin`,
  `PaperLib.BlockDesign.exists_threshold_isTDesign`,
  `PaperLib.BlockDesign.exists_threshold_isTDesign_of_lt`,
  `PaperLib.BlockDesign.exists_threshold_isBIBD_fin`,
  `PaperLib.BlockDesign.exists_threshold_isBIBD`,
  `PaperLib.BlockDesign.exists_threshold_steiner_isTDesign_fin`,
  `PaperLib.BlockDesign.exists_threshold_steiner_isTDesign`,
  `PaperLib.BlockDesign.finite_steinerExceptionalSet`,
  `PaperLib.BlockDesign.exists_finite_exceptional_steiner_isTDesign`,
  `PaperLib.BlockDesign.infinite_setOf_exists_isTDesign`,
  `PaperLib.BlockDesign.infinite_setOf_exists_steiner_isTDesign`.

## References

- S. Glock, D. Kühn, A. Lo, and D. Osthus, "The Existence of Designs via Iterative Absorption:
  Hypergraph $F$-designs for Arbitrary $F$," *Memoirs of the American Mathematical Society*
  **284** (2023), no. 1406, Theorems 1.1 and 1.4, Corollary 1.6, DOI: `10.1090/memo/1406`.
- P. Keevash, "Hypergraph matchings and designs," in *Proceedings of the International Congress of
  Mathematicians — Rio de Janeiro 2018*, Vol. IV, World Scientific, Hackensack, NJ, 2019,
  pp. 3113–3136, Theorem 1.1 and Section 3, DOI: `10.1142/9789813272880_0174`.
- H. Mohácsy, "The asymptotic existence of group divisible designs of large order with index one,"
  *Journal of Combinatorial Theory, Series A* **118** (2011), no. 7, 1915–1924, Theorem 1.2,
  DOI: `10.1016/j.jcta.2011.04.003`.
- J. Liu, "Asymptotic existence theorems for frames and group divisible designs," *Journal of
  Combinatorial Theory, Series A* **114** (2007), no. 3, 410–420, Theorem 1.2,
  DOI: `10.1016/j.jcta.2006.06.006`.
- R. M. Wilson, "An existence theory for pairwise balanced designs, III: Proof of the existence
  conjectures," *Journal of Combinatorial Theory, Series A* **18** (1975), no. 1, 71–79,
  Theorem A, DOI: `10.1016/0097-3165(75)90067-9`.
- G. Kalai, "Designs exist! [after Peter Keevash]," *Astérisque* No. 380 (2016), Séminaire
  Bourbaki, Exp. No. 1100, 259–284.
- W. T. Gowers, "Probabilistic combinatorics and the recent work of Peter Keevash," *Bulletin of
  the American Mathematical Society (N.S.)* **54** (2017), no. 1, 107–116.
* Minquan Cheng, Kai Wan, Petros Elia, Giuseppe Caire, *Coded Caching Schemes for Multiaccess
  Topologies via Combinatorial Design*, arXiv:2310.20239 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.BlockDesign

/-! ### Section 1: Base Cases and Hypothesis-Sharpness Obstructions -/

section BaseCasesAndSharpness

open Finset

/-- Every `k`-uniform simple block family `B` on `V` is a subset of
`(univ : Finset V).powersetCard k`. -/
lemma subset_powersetCard_univ_of_card_eq {V : Type*} [Fintype V] {k : ℕ}
    {B : Finset (Finset V)} (hk : ∀ β ∈ B, #β = k) :
    B ⊆ (univ : Finset V).powersetCard k :=
  fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hk β hβ⟩

/-- Upper bound on the index of a simple `t`-`(v, k, l)`-design: whenever `t ≤ v`, the replication
index satisfies `l ≤ (v - t).choose (k - t)`. -/
theorem IsTDesign.index_le_choose {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) : l ≤ (v - t).choose (k - t) := by
  classical
  obtain ⟨htk, _⟩ := hB.le_of_isTDesign htv
  have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hcard ▸ htv)
  rw [← hB.card_filter_subset_eq hT]
  have hsub : B.filter (T ⊆ ·) ⊆ ((univ : Finset V).powersetCard k).filter (T ⊆ ·) :=
    filter_subset_filter _ (subset_powersetCard_univ_of_card_eq fun β hβ ↦ hB.card_block hβ)
  calc #(B.filter (T ⊆ ·))
      ≤ #(((univ : Finset V).powersetCard k).filter (T ⊆ ·)) := card_le_card hsub
    _ = (v - t).choose (k - t) := by
      rw [card_filter_powersetCard_subset T univ k (subset_univ T) (hT ▸ htk), card_univ,
        hB.card_ground, hT]

/-- Complete characterization of simple `0`-`(v, k, l)`-designs: on a finite type `V` of
cardinality `v`, a simple `0`-`(v, k, l)`-design exists if and only if `k ≤ v`, `1 ≤ l`, and
`l ≤ v.choose k`. -/
theorem exists_isTDesign_zero_iff {V : Type*} [Fintype V] {v k l : ℕ} (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.IsTDesign 0 v k l) ↔ k ≤ v ∧ 1 ≤ l ∧ l ≤ v.choose k := by
  classical
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨_, hl, hle⟩ ↦ ?_⟩
  · have hl : 1 ≤ l := hB.pos
    have hle : l ≤ v.choose k := by simpa using IsTDesign.index_le_choose hB (Nat.zero_le v)
    refine ⟨?_, hl, hle⟩
    by_contra hlt; rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hle; omega
  · have hcard : #((univ : Finset V).powersetCard k) = v.choose k := by
      rw [card_powersetCard, card_univ, hV]
    obtain ⟨B, hBsub, hBcard⟩ :=
      exists_subset_card_eq (s := (univ : Finset V).powersetCard k) (hcard ▸ hle)
    refine ⟨B, isTDesign_iff.mpr ⟨hV, hl, fun β hβ ↦ (mem_powersetCard.mp (hBsub hβ)).2, ?_⟩⟩
    intro T hT; obtain rfl : T = ∅ := card_eq_zero.mp hT
    rw [filter_true_of_mem fun β _ ↦ empty_subset β, hBcard]

/-- Lower bound `v + 1 - k ≤ v.choose k` whenever `1 ≤ k` and `k ≤ v`. -/
lemma add_one_sub_le_choose {v k : ℕ} (hk : 1 ≤ k) (hkv : k ≤ v) :
    v + 1 - k ≤ v.choose k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v)))
    (by simp; omega : k - 1 ≤ #(univ : Finset (Fin v)))
  have hcard : #(((univ : Finset (Fin v)).powersetCard k).filter (S ⊆ ·)) = v + 1 - k := by
    rw [card_filter_powersetCard_subset S univ k (subset_univ S) (by omega), card_univ,
      Fintype.card_fin, hS]
    have h1 : k - (k - 1) = 1 := by omega
    have h2 : v - (k - 1) = v + 1 - k := by omega
    rw [h1, h2, Nat.choose_one_right]
  have hle := card_le_card (filter_subset (S ⊆ ·) ((univ : Finset (Fin v)).powersetCard k))
  rwa [hcard, card_powersetCard, card_univ, Fintype.card_fin] at hle

/-- Asymptotic existence of simple `0`-`(v, k, l)`-designs under standard Lean axioms when
`1 ≤ k` and `1 ≤ l` (taking explicit threshold `v₀ = k + l`). -/
theorem exists_threshold_isTDesign_zero {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → IsTDesignAdmissible 0 v k l →
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign 0 v k l := by
  refine ⟨k + l, fun v hv _ ↦ ?_⟩
  rw [exists_isTDesign_zero_iff (Fintype.card_fin v)]
  exact ⟨by omega, hl, (by omega : l ≤ v + 1 - k).trans (add_one_sub_le_choose hk (by omega))⟩

/-- At `t = 0`, the Steiner exceptional set `steinerExceptionalSet k 0` is empty for every `k`. -/
@[simp]
theorem steinerExceptionalSet_zero (k : ℕ) : steinerExceptionalSet k 0 = ∅ := by
  ext v
  rw [mem_steinerExceptionalSet_iff, isTDesignAdmissible_zero,
    exists_isTDesign_zero_iff (Fintype.card_fin v)]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]
  exact fun ⟨hkv, _⟩ hnot ↦ hnot hkv le_rfl (Nat.choose_pos hkv)

/-- At `(t, l) = (k, 1)` and `k ≤ v`, `(univ : Finset V).powersetCard k` is a
`k`-`(v, k, 1)`-design on any `V` of cardinality `v`. -/
theorem exists_isTDesign_self_one {V : Type*} [Fintype V] {v k : ℕ} (hkv : k ≤ v)
    (hV : Fintype.card V = v) :
    ∃ B : Finset (Finset V), B.IsTDesign k v k 1 :=
  ⟨(univ : Finset V).powersetCard k,
    by simpa [hV] using isTDesign_powersetCard_univ (V := V) (t := k) (k := k) le_rfl (hV ▸ hkv)⟩

/-- At `t = k`, the Steiner exceptional set `steinerExceptionalSet k k` is empty for every `k`. -/
@[simp]
theorem steinerExceptionalSet_self (k : ℕ) : steinerExceptionalSet k k = ∅ := by
  ext v
  simp only [mem_steinerExceptionalSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hadm ↦ exists_isTDesign_self_one hadm.block_le (Fintype.card_fin v)

/-- The order `v = k` never lies in `steinerExceptionalSet k t` for any `k, t : ℕ`. -/
theorem notMem_steinerExceptionalSet_self_left (k t : ℕ) :
    k ∉ steinerExceptionalSet k t := by
  rw [mem_steinerExceptionalSet_iff]; rintro ⟨hadm, hnot⟩
  exact hnot ⟨(univ : Finset (Fin k)).powersetCard k,
    by simpa using isTDesign_powersetCard_univ (V := Fin k) hadm.le_block (by simp)⟩

/-- At `t = 1` and `1 ≤ k`, the Steiner exceptional set `steinerExceptionalSet k 1` is empty:
every `1`-admissible order `v` (`k ≤ v` and `k ∣ v`) admits a `1`-`(v, k, 1)`-design. -/
theorem steinerExceptionalSet_one {k : ℕ} (hk : 1 ≤ k) : steinerExceptionalSet k 1 = ∅ := by
  ext v
  rw [mem_steinerExceptionalSet_iff, isTDesignAdmissible_one, one_mul]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun ⟨_, _, _, hdvd⟩ ↦ exists_isTDesign_one_fin_of_dvd hk hdvd

/-- In particular, `steinerExceptionalSet 2 1 = ∅` (perfect matchings exist on all even `v ≥ 2`). -/
@[simp]
theorem steinerExceptionalSet_two_one : steinerExceptionalSet 2 1 = ∅ :=
  steinerExceptionalSet_one (by decide)

/-- Bose infinite-family witness: `6 * m + 3 ∉ steinerExceptionalSet 3 2` for every `m : ℕ`. -/
theorem notMem_steinerExceptionalSet_three_two_mul_six_add_three (m : ℕ) :
    6 * m + 3 ∉ steinerExceptionalSet 3 2 := by
  rw [mem_steinerExceptionalSet_iff]; rintro ⟨-, hnot⟩
  obtain ⟨B, hS⟩ :=
    SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three (n := 6 * m + 3) (by omega)
  exact hnot ⟨B, by simpa using @SteinerTriple.isBIBD (Fin (6 * m + 3)) _ B hS⟩

/-- Fano-plane witness: `7 ∉ steinerExceptionalSet 3 2`. -/
theorem notMem_steinerExceptionalSet_three_two_seven : 7 ∉ steinerExceptionalSet 3 2 := by
  rw [mem_steinerExceptionalSet_iff]; rintro ⟨-, hnot⟩
  exact hnot ⟨SteinerTriple.fanoBlocks,
    by simpa using SteinerTriple.isBIBD SteinerTriple.fanoBlocks⟩

/-- Sharpness of `t < k` for simple designs: in any simple `k`-`(v, k, l)`-design with `k ≤ v`,
the index `l` equals `1`. -/
theorem IsTDesign.index_eq_one_of_eq {V : Type*} [Fintype V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign k v k l) (hkv : k ≤ v) : l = 1 := by
  have hle : l ≤ 1 := by simpa using IsTDesign.index_le_choose hB hkv
  have hpos := hB.pos; omega

/-- **Hypothesis-sharpness obstruction (`t < k` when `2 ≤ l`)**: for any `k ≤ v` and `2 ≤ l`,
`IsTDesignAdmissible k v k l` holds, yet *no* simple `k`-`(v, k, l)`-design exists on `V`
(`Fintype.card V = v`). -/
theorem not_exists_isTDesign_self_of_two_le {V : Type*} [Fintype V] {v k l : ℕ} (hkv : k ≤ v)
    (hl : 2 ≤ l) (hV : Fintype.card V = v) :
    IsTDesignAdmissible k v k l ∧ ¬ ∃ B : Finset (Finset V), B.IsTDesign k v k l := by
  refine ⟨isTDesignAdmissible_self hkv (by omega), fun ⟨B, hB⟩ ↦ ?_⟩
  have h1 := IsTDesign.index_eq_one_of_eq hB (hV ▸ hB.card_ground ▸ hkv); omega

/-- **Asymptotic sharpness of `t < k` in Keevash's theorem**: for every `k : ℕ` and `2 ≤ l`, there
is *no* threshold `v₀` above which `IsTDesignAdmissible k v k l` implies existence of a simple
`k`-`(v, k, l)`-design on `Fin v`. -/
theorem not_exists_threshold_isTDesign_self_of_two_le (k : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    ¬ ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → IsTDesignAdmissible k v k l →
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign k v k l := by
  rintro ⟨v₀, hv₀⟩
  let v := max v₀ k
  have hobs := not_exists_isTDesign_self_of_two_le (V := Fin v) (le_max_right v₀ k) hl
    (Fintype.card_fin v)
  exact hobs.2 (hv₀ (le_max_left v₀ k) hobs.1)

/-- Sharpness of `1 ≤ l`: no `t`-`(v, k, 0)`-design exists for any parameters `t, v, k`. -/
theorem not_exists_isTDesign_index_zero {V : Type*} [Fintype V] (t v k : ℕ) :
    ¬ ∃ B : Finset (Finset V), B.IsTDesign t v k 0 :=
  fun ⟨_, hB⟩ ↦ Nat.lt_irrefl 0 hB.pos

/-- Concrete divisibility obstruction: no `2`-`(6, 3, 1)`-design exists on `Fin 6`. -/
theorem not_exists_isTDesign_fin_six_three_two :
    ¬ ∃ B : Finset (Finset (Fin 6)), B.IsTDesign 2 6 3 1 := by
  rintro ⟨B, hB⟩
  have hadm : IsTDesignAdmissible 2 6 3 1 := IsTDesign.isTDesignAdmissible hB (by decide)
  revert hadm; decide

/-- **Asymptotic sharpness of `IsTDesignAdmissible`**: there is no threshold `v₀` above which a
`2`-`(v, 3, 1)`-design exists for *all* `v ≥ v₀` without divisibility hypotheses. -/
theorem not_exists_threshold_unconditional_isTDesign_two_three_one :
    ¬ ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → ∃ B : Finset (Finset (Fin v)), B.IsTDesign 2 v 3 1 := by
  rintro ⟨v₀, hv₀⟩
  obtain ⟨B, hB⟩ := hv₀ (v := 6 * v₀ + 2) (by omega)
  have hadm :=
    (isTDesignAdmissible_two_three_one_iff.mp (IsTDesign.isTDesignAdmissible hB (by omega))).2
  rw [SteinerTriple.isAdmissibleOrder_iff] at hadm; omega

/-- **Fisher's inequality** for `Finset.IsBIBD`: in any simple `(v, k, l)`-BIBD `B` with `2 ≤ v` and
`k < v`, the number of blocks satisfies `v ≤ #B`. -/
theorem IsBIBD.le_card_blocks {V : Type*} [Fintype V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v k l) (hv : 2 ≤ v) (hkv : k < v) : v ≤ #B := by
  have : Configuration.IsBlockDesign V B k l := hB.configurationIsBlockDesign
  have hV := hB.card_ground
  have hle := Configuration.IsBlockDesign.fintypeCard_points_le_fintypeCard_lines
    (P := V) (L := B) (k := k) (m := l) (by omega) (by omega) hB.pos
  rwa [hV, Fintype.card_coe] at hle

/-- Fisher parameter bound for `Finset.IsBIBD`: if `2 ≤ v`, `k < v`, and `B.IsBIBD v k l`, then
`v * k.choose 2 ≤ l * v.choose 2`. -/
theorem IsBIBD.mul_choose_two_le {V : Type*} [Fintype V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v k l) (hv : 2 ≤ v) (hkv : k < v) : v * k.choose 2 ≤ l * v.choose 2 := by
  rw [← hB.card_mul_choose_eq]; exact Nat.mul_le_mul_right _ (IsBIBD.le_card_blocks hB hv hkv)

/-- **Exceptional admissible order `v = 16` for `(k, t) = (6, 2)`**: `16` satisfies all Steiner
divisibility conditions (`15 ∣ 120` and `5 ∣ 15`), yet Fisher's inequality (`#B = 8 < 16`) rules
out any `2`-`(16, 6, 1)`-design, so `16 ∈ steinerExceptionalSet 6 2`. -/
theorem mem_steinerExceptionalSet_six_two_sixteen : 16 ∈ steinerExceptionalSet 6 2 := by
  rw [mem_steinerExceptionalSet_iff]; refine ⟨by decide, fun ⟨B, hB⟩ ↦ ?_⟩
  have hle := IsBIBD.mul_choose_two_le hB (by decide) (by decide); revert hle; decide

/-- **Exceptional admissible order `v = 21`**: `21 ∈ steinerExceptionalSet 6 2` (`15 ∣ 210` and
`5 ∣ 20`, while Fisher's inequality gives `#B = 14 < 21`). -/
theorem mem_steinerExceptionalSet_six_two_twentyOne : 21 ∈ steinerExceptionalSet 6 2 := by
  rw [mem_steinerExceptionalSet_iff]; refine ⟨by decide, fun ⟨B, hB⟩ ↦ ?_⟩
  have hle := IsBIBD.mul_choose_two_le hB (by decide) (by decide); revert hle; decide

/-- The Steiner exceptional set `steinerExceptionalSet 6 2` is nonempty (`16` and `21`). -/
theorem nonempty_steinerExceptionalSet_six_two : (steinerExceptionalSet 6 2).Nonempty :=
  ⟨16, mem_steinerExceptionalSet_six_two_sixteen⟩

/-- **Sharpness of the asymptotic threshold `v₀` in Keevash's theorem**: admissibility
`IsTDesignAdmissible 2 v 6 1` alone does not imply existence of a `2`-`(v, 6, 1)`-design. -/
theorem not_forall_isTDesignAdmissible_exists_isTDesign_six_two :
    ¬ ∀ ⦃v : ℕ⦄, IsTDesignAdmissible 2 v 6 1 →
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign 2 v 6 1 :=
  fun hall ↦ mem_steinerExceptionalSet_six_two_sixteen.2
    (hall mem_steinerExceptionalSet_six_two_sixteen.1)

end BaseCasesAndSharpness

/-! ### Section 2: Unified Asymptotic Existence of Group Divisible `t`-Designs -/

section TGDDExistencePillar

/-- Unconditional base case for `Finset.IsTGDD`: for all `1 ≤ m` and `1 ≤ q`, the `q` horizontal
slices `{(x, y) | x : Fin m}` (`y : Fin q`) form a simple `1`-`(m, q, m, 1)`-GDD on
`Fin m × Fin q`. -/
theorem exists_isTGDD_one_self_one {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD 1 m q m 1 Prod.fst := by
  let slice : Fin q → Finset (Fin m × Fin q) :=
    fun y ↦ (Finset.univ : Finset (Fin m)).image fun x ↦ (x, y)
  refine ⟨(Finset.univ : Finset (Fin q)).image slice, ?_⟩
  rw [Finset.isTGDD_iff]
  refine ⟨Fintype.card_fin m, fun i ↦ ?_, hq, Nat.one_pos, hm, le_rfl, fun β hβ ↦ ?_,
    fun T hT _ ↦ ?_⟩
  · have hbij : (Finset.univ.filter fun p : Fin m × Fin q ↦ p.1 = i) =
        (Finset.univ : Finset (Fin q)).image (fun y ↦ (i, y)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_fin]
  · rw [Finset.mem_image] at hβ
    rcases hβ with ⟨y, -, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
    · intro a ha b hb hfst
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨x₁, -, rfl⟩
      rcases hb with ⟨x₂, -, rfl⟩
      exact Prod.ext hfst rfl
  · rcases Finset.card_eq_one.mp hT with ⟨⟨x, y⟩, rfl⟩
    have hfilt : ((Finset.univ : Finset (Fin q)).image slice).filter ({(x, y)} ⊆ ·) =
        {slice y} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.singleton_subset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y', rfl⟩, hmem⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨x', -, heq⟩
        rw [(Prod.mk.inj heq).2]
      · rintro rfl
        exact ⟨⟨y, rfl⟩, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
    rw [hfilt, Finset.card_singleton]

/-- Hypothesis-sharpness obstruction for `t < L` in `exists_threshold_isTGDD_fin`: when `1 ≤ q`,
`t ≤ m`, and `2 ≤ lam`, no simple `t`-`(m, q, t, lam)`-GDD exists on `Fin m × Fin q`. -/
theorem not_exists_isTGDD_self_of_two_le_lam {m q t lam : ℕ} (hq : 1 ≤ q) (htm : t ≤ m)
    (hlam : 2 ≤ lam) :
    ¬ ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q t lam Prod.fst := by
  rintro ⟨B, hB⟩
  let f : Fin t → Fin m × Fin q := fun i ↦ (⟨i.val, lt_of_lt_of_le i.isLt htm⟩, ⟨0, hq⟩)
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (congrArg (fun p : Fin m × Fin q ↦ p.1.val) h)
  let T : Finset (Fin m × Fin q) := (Finset.univ : Finset (Fin t)).image f
  have hT_card : T.card = t := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hT_inj : Set.InjOn Prod.fst (T : Set (Fin m × Fin q)) := by
    intro a ha b hb hfst
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨i, -, rfl⟩
    rcases hb with ⟨j, -, rfl⟩
    have hij : i = j := Fin.ext (congrArg (fun x : Fin m ↦ x.val) hfst)
    subst hij; rfl
  have hfilt := (Finset.isTGDD_iff.mp hB).2.2.2.2.2.2.2 T hT_card hT_inj
  have hsub : B.filter (T ⊆ ·) ⊆ {T} := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_singleton]
    have hcardβ : β.card = t := ((Finset.isTGDD_iff.mp hB).2.2.2.2.2.2.1 β hβ.1).1
    exact (Finset.eq_of_subset_of_card_le hβ.2 (by omega)).symm
  have hle : (B.filter (T ⊆ ·)).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Hypothesis-sharpness obstruction for `1 ≤ q`: no `t`-`(m, 0, L, lam)`-GDD exists. -/
theorem not_exists_isTGDD_zero_groupSize (t m L lam : ℕ) :
    ¬ ∃ B : Finset (Finset (Fin m × Fin 0)), B.IsTGDD t m 0 L lam Prod.fst :=
  fun ⟨_, hB⟩ ↦ Nat.lt_irrefl 0 (Finset.isTGDD_iff.mp hB).2.2.1

/-- Hypothesis-sharpness obstruction for `1 ≤ lam`: no `t`-`(m, q, L, 0)`-GDD exists. -/
theorem not_exists_isTGDD_zero_index (t m q L : ℕ) :
    ¬ ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L 0 Prod.fst :=
  fun ⟨_, hB⟩ ↦ Nat.lt_irrefl 0 (Finset.isTGDD_iff.mp hB).2.2.2.1

/-- Hypothesis-sharpness obstruction for `L ≤ m`: no `t`-`(m, q, L, lam)`-GDD exists when `m < L`.
-/
theorem not_exists_isTGDD_lt_blockSize {t m q L lam : ℕ} (hmL : m < L) :
    ¬ ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L lam Prod.fst :=
  fun ⟨_, hB⟩ ↦ Nat.not_le_of_gt hmL (Finset.isTGDD_iff.mp hB).2.2.2.2.2.1

/-- **Uniform Asymptotic Existence of Simple Group Divisible `t`-Designs**: for any integers
`1 ≤ t < L` and `1 ≤ lam`, there exists a uniform total-order threshold `N₀ : ℕ` such that for
all group counts `m ≥ L` and uniform group sizes `q ≥ 1` with `N₀ ≤ m * q`, if the necessary
divisibility conditions `(L - i).choose (t - i) ∣ lam * q ^ (t - i) * (m - i).choose (t - i)`
hold for all `i < t`, then there exists a simple group divisible `t`-`(m, q, L, lam)`-design on
`Fin m × Fin q` relative to `Prod.fst`.

**References**:
- P. Keevash, "Hypergraph matchings and designs," in *Proceedings of the International Congress of
  Mathematicians — Rio de Janeiro 2018*, Vol. IV, World Scientific, Hackensack, NJ, 2019,
  pp. 3113–3136, Theorem 1.1 and Section 3, DOI: `10.1142/9789813272880_0174`.
- S. Glock, D. Kühn, A. Lo, and D. Osthus, "The Existence of Designs via Iterative Absorption:
  Hypergraph $F$-designs for Arbitrary $F$," *Memoirs of the American Mathematical Society*
  **284** (2023), no. 1406, Theorems 1.1 and 1.4, Corollary 1.6, DOI: `10.1090/memo/1406`.
- H. Mohácsy, "The asymptotic existence of group divisible designs of large order with index one,"
  *Journal of Combinatorial Theory, Series A* **118** (2011), no. 7, 1915–1924, Theorem 1.2,
  DOI: `10.1016/j.jcta.2011.04.003`.
- J. Liu, "Asymptotic existence theorems for frames and group divisible designs," *Journal of
  Combinatorial Theory, Series A* **114** (2007), no. 3, 410–420, Theorem 1.2,
  DOI: `10.1016/j.jcta.2006.06.006`.
- R. M. Wilson, "An existence theory for pairwise balanced designs, III: Proof of the existence
  conjectures," *Journal of Combinatorial Theory, Series A* **18** (1975), no. 1, 71–79,
  Theorem A, DOI: `10.1016/0097-3165(75)90067-9`. -/
megatheorem exists_threshold_isTGDD_fin {t L lam : ℕ} (ht : 1 ≤ t) (htL : t < L)
    (hlam : 1 ≤ lam) :
    ∃ N₀ : ℕ, ∀ ⦃m q : ℕ⦄, L ≤ m → 1 ≤ q → N₀ ≤ m * q →
      (∀ i < t, (L - i).choose (t - i) ∣ lam * q ^ (t - i) * (m - i).choose (t - i)) →
        ∃ B : Finset (Finset (Fin m × Fin q)), B.IsTGDD t m q L lam Prod.fst

end TGDDExistencePillar

/-! ### Section 3: Keevash's Existence Theorem and `@[megatheorem_corollary]` Suite -/

section KeevashExistence

/-- **Keevash's Existence Theorem for Combinatorial `t`-Designs** (Keevash ICM 2018;
Glock–Kühn–Lo–Osthus 2023): for every strength `1 ≤ t`, block size `t < k`, and index `1 ≤ l`,
there exists an order threshold `v₀ : ℕ` such that for every `v ≥ v₀` satisfying the arithmetic
divisibility conditions `PaperLib.BlockDesign.IsTDesignAdmissible t v k l`, there exists a simple
`t`-`(v, k, l)`-design on `Fin v`. Derived from `PaperLib.BlockDesign.exists_threshold_isTGDD_fin`
at uniform group size `q = 1`. -/
@[megatheorem_corollary]
theorem exists_threshold_isTDesign_fin {t k l : ℕ} (ht : 1 ≤ t) (htk : t < k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → IsTDesignAdmissible t v k l →
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k l := by
  obtain ⟨N₀, hN₀⟩ := exists_threshold_isTGDD_fin ht htk hl
  refine ⟨max N₀ k, fun v hv hadm ↦ ?_⟩
  have hkv : k ≤ v := le_trans (le_max_right _ _) hv
  have hN : N₀ ≤ v * 1 := by simpa using le_trans (le_max_left _ _) hv
  obtain ⟨B, hB⟩ := hN₀ hkv le_rfl hN fun i hi ↦ by
    simpa [one_pow, mul_one] using hadm.choose_dvd_of_lt hi
  let eX : Fin v × Fin 1 ≃ Fin v :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, ⟨0, Nat.zero_lt_one⟩)
      left_inv := fun ⟨x, ⟨y, hy⟩⟩ ↦ by
        have hy0 : y = 0 := by omega
        subst hy0; rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨B.map eX.finsetCongr.toEmbedding, ?_⟩
  rw [Finset.isTDesign_iff]
  have hG := Finset.isTGDD_iff.mp hB
  refine ⟨Fintype.card_fin v, hG.2.2.2.1, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rw [Finset.mem_map] at hβ
    rcases hβ with ⟨α, hα, rfl⟩
    exact (Finset.card_map _).trans (hG.2.2.2.2.2.2.1 α hα).1
  · let T₀ : Finset (Fin v × Fin 1) := eX.finsetCongr.symm T
    have hT₀_card : T₀.card = t := (Finset.card_map _).trans hT
    have hT₀_inj : Set.InjOn Prod.fst (T₀ : Set (Fin v × Fin 1)) := by
      intro a ha b hb hfst
      rw [Finset.mem_coe] at ha hb
      change a ∈ T.map eX.symm.toEmbedding at ha
      change b ∈ T.map eX.symm.toEmbedding at hb
      rw [Finset.mem_map] at ha hb
      rcases ha with ⟨x₁, -, rfl⟩
      rcases hb with ⟨x₂, -, rfl⟩
      exact congrArg eX.symm hfst
    rw [← hG.2.2.2.2.2.2.2 T₀ hT₀_card hT₀_inj]
    refine Finset.card_bij (fun β _ ↦ eX.finsetCongr.symm β) (fun β hβ ↦ ?_)
      (fun _ _ _ _ h ↦ eX.finsetCongr.symm.injective h) (fun α hα ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_map] at hβ
      rcases hβ with ⟨⟨α, hα, rfl⟩, hTβ⟩
      rw [Finset.mem_filter, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      refine ⟨hα, fun p hp ↦ ?_⟩
      change p ∈ T.map eX.symm.toEmbedding at hp
      rw [Finset.mem_map] at hp
      rcases hp with ⟨x, hx, rfl⟩
      have hx' : x ∈ α.map eX.toEmbedding := hTβ hx
      rw [Finset.mem_map] at hx'
      rcases hx' with ⟨q, hq, hqx⟩
      have hqp : q = eX.symm x := eX.injective (by simpa using hqx)
      exact hqp ▸ hq
    · rw [Finset.mem_filter] at hα
      refine ⟨eX.finsetCongr α, ?_, eX.finsetCongr.symm_apply_apply α⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_map.mpr ⟨α, hα.1, rfl⟩, fun x hx ↦ ?_⟩
      have hp : eX.symm x ∈ α := hα.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact Finset.mem_map.mpr ⟨eX.symm x, hp, eX.apply_symm_apply x⟩

/-- Universe-polymorphic Keevash existence theorem: for every `1 ≤ t`, `t < k`, and `1 ≤ l`, there
exists `v₀ : ℕ` such that on any finite type `V` of cardinality `v ≥ v₀` satisfying
`IsTDesignAdmissible t v k l`, there exists a simple `t`-`(v, k, l)`-design on `V`. -/
@[megatheorem_corollary]
theorem exists_threshold_isTDesign.{u} {t k l : ℕ} (ht : 1 ≤ t) (htk : t < k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ {V : Type u} [Fintype V] {v : ℕ}, Fintype.card V = v → v₀ ≤ v →
      IsTDesignAdmissible t v k l → ∃ B : Finset (Finset V), B.IsTDesign t v k l := by
  obtain ⟨v₀, hv₀⟩ := exists_threshold_isTDesign_fin ht htk hl
  exact ⟨v₀, fun hV hv hadm ↦ (exists_isTDesign_iff_fin hV).mpr (hv₀ hv hadm)⟩

/-- Extended Keevash existence theorem for all `t < k` (`0 ≤ t < k`) and `1 ≤ l`, combining `t = 0`
(`exists_threshold_isTDesign_zero`) with `1 ≤ t` (`exists_threshold_isTDesign`). -/
@[megatheorem_corollary]
theorem exists_threshold_isTDesign_of_lt.{u} {t k l : ℕ} (htk : t < k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ {V : Type u} [Fintype V] {v : ℕ}, Fintype.card V = v → v₀ ≤ v →
      IsTDesignAdmissible t v k l → ∃ B : Finset (Finset V), B.IsTDesign t v k l := by
  rcases eq_or_ne t 0 with rfl | ht0
  · obtain ⟨v₀, hv₀⟩ := exists_threshold_isTDesign_zero (by omega : 1 ≤ k) hl
    exact ⟨v₀, fun hV hv hadm ↦ (exists_isTDesign_iff_fin hV).mpr (hv₀ hv hadm)⟩
  · exact exists_threshold_isTDesign (by omega) htk hl

/-- Asymptotic existence of simple `(v, k, l)`-BIBDs on `Fin v` (`2 < k`, `1 ≤ l`). -/
@[megatheorem_corollary]
theorem exists_threshold_isBIBD_fin {k l : ℕ} (hk : 2 < k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → IsTDesignAdmissible 2 v k l →
      ∃ B : Finset (Finset (Fin v)), B.IsBIBD v k l :=
  exists_threshold_isTDesign_fin (by decide) hk hl

/-- Universe-polymorphic asymptotic existence of simple `(v, k, l)`-BIBDs (`2 < k`, `1 ≤ l`). -/
@[megatheorem_corollary]
theorem exists_threshold_isBIBD.{u} {k l : ℕ} (hk : 2 < k) (hl : 1 ≤ l) :
    ∃ v₀ : ℕ, ∀ {V : Type u} [Fintype V] {v : ℕ}, Fintype.card V = v → v₀ ≤ v →
      IsTDesignAdmissible 2 v k l → ∃ B : Finset (Finset V), B.IsBIBD v k l :=
  exists_threshold_isTDesign (by decide) hk hl

/-- Steiner existence threshold on `Fin v` for all `1 ≤ t ≤ k` (including `t = k`). -/
@[megatheorem_corollary]
theorem exists_threshold_steiner_isTDesign_fin {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    ∃ v₀ : ℕ, ∀ ⦃v : ℕ⦄, v₀ ≤ v → IsTDesignAdmissible t v k 1 →
      ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1 := by
  rcases htk.eq_or_lt with rfl | hlt
  · exact ⟨t, fun v _ hadm ↦ exists_isTDesign_self_one hadm.block_le (Fintype.card_fin v)⟩
  · exact exists_threshold_isTDesign_fin ht hlt le_rfl

/-- Universe-polymorphic Steiner existence threshold for all `1 ≤ t ≤ k` (including `t = k`). -/
@[megatheorem_corollary]
theorem exists_threshold_steiner_isTDesign.{u} {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    ∃ v₀ : ℕ, ∀ {V : Type u} [Fintype V] {v : ℕ}, Fintype.card V = v → v₀ ≤ v →
      IsTDesignAdmissible t v k 1 → ∃ B : Finset (Finset V), B.IsTDesign t v k 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_threshold_steiner_isTDesign_fin ht htk
  exact ⟨v₀, fun hV hv hadm ↦ (exists_isTDesign_iff_fin hV).mpr (hv₀ hv hadm)⟩

/-- **Finiteness of the Steiner Exceptional Set** (Kalai 2016; Gowers 2017;
Glock–Kühn–Lo–Osthus 2023): for all `t ≤ k` (including `t = 0` and `t = k`),
`PaperLib.BlockDesign.steinerExceptionalSet k t` is finite. -/
@[megatheorem_corollary]
theorem finite_steinerExceptionalSet {k t : ℕ} (htk : t ≤ k) :
    (steinerExceptionalSet k t).Finite := by
  rcases eq_or_ne t 0 with rfl | ht0; · rw [steinerExceptionalSet_zero]; exact Set.finite_empty
  obtain ⟨v₀, hv₀⟩ := exists_threshold_steiner_isTDesign_fin (by omega) htk
  refine ((Finset.range v₀).finite_toSet).subset fun v hv ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]; by_contra hge
  exact hv.2 (hv₀ (Nat.le_of_not_lt hge) hv.1)

/-- Packaged finite-exceptional-set characterization of Steiner `t`-`(v, k, 1)`-designs (`t ≤ k`):
there exists a finite subset `X ⊆ {v | IsTDesignAdmissible t v k 1}` such that for every finite
type `V` of cardinality `v`, a nonempty `t`-`(v, k, 1)`-design exists on `V` iff
`v ∈ {v | IsTDesignAdmissible t v k 1} \ X`. -/
@[megatheorem_corollary]
theorem exists_finite_exceptional_steiner_isTDesign.{u} {k t : ℕ} (htk : t ≤ k) :
    ∃ X : Set ℕ, X ⊆ {v : ℕ | IsTDesignAdmissible t v k 1} ∧ X.Finite ∧
      ∀ {V : Type u} [Fintype V] {v : ℕ}, Fintype.card V = v →
        ((∃ B : Finset (Finset V), B.Nonempty ∧ B.IsTDesign t v k 1) ↔
          v ∈ {v : ℕ | IsTDesignAdmissible t v k 1} \ X) :=
  ⟨steinerExceptionalSet k t, steinerExceptionalSet_subset_admissible k t,
    finite_steinerExceptionalSet htk,
    fun hV ↦ exists_nonempty_isTDesign_one_iff_mem_diff_steinerExceptionalSet htk hV⟩

/-- **Infinitude of realizable simple `t`-`(v, k, l)`-design orders** for `t < k` and `1 ≤ l`. -/
@[megatheorem_corollary]
theorem infinite_setOf_exists_isTDesign {t k l : ℕ} (htk : t < k) (hl : 1 ≤ l) :
    {v : ℕ | ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k l}.Infinite := by
  obtain ⟨v₀, hv₀⟩ := exists_threshold_isTDesign_of_lt.{0} htk hl
  refine ((infinite_setOf_isTDesignAdmissible htk.le hl).sdiff
    (Finset.range v₀).finite_toSet).mono fun v hv ↦ ?_
  rw [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, not_lt] at hv
  exact hv₀ (Fintype.card_fin v) hv.2 hv.1

/-- **Infinitude of realizable Steiner `t`-`(v, k, 1)`-design orders** for all `t ≤ k`. -/
@[megatheorem_corollary]
theorem infinite_setOf_exists_steiner_isTDesign {t k : ℕ} (htk : t ≤ k) :
    {v : ℕ | ∃ B : Finset (Finset (Fin v)), B.IsTDesign t v k 1}.Infinite := by
  refine ((infinite_setOf_isTDesignAdmissible htk le_rfl).sdiff
    (finite_steinerExceptionalSet htk)).mono fun v hv ↦ ?_
  exact (exists_isTDesign_one_fin_iff_mem_diff_steinerExceptionalSet hv.1.le_ground).mpr hv

end KeevashExistence

end PaperLib.BlockDesign
