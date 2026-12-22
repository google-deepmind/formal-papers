/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Order.UpperLower.Antichain

/-!
# Comparable-Pair Supersaturation and Iterated Poset Containers

This module formalizes strict comparable-pair counts, comparability neighborhoods, and the
deterministic Kleitman–Winston / Balogh–Treglown–Wagner / Noel–Scott–Sudakov isolated-fingerprint
poset container method on arbitrary finite partially ordered sets, all proved unconditionally under
standard Lean axioms:

1. **Comparable pairs and comparability degree**: `Order.comparablePairs S` counts ordered strict
   pairs `(x, y) ∈ S ×ˢ S` with `x < y` without requiring decidability binders in public
   signatures, vanishing if and only if `S` is an antichain. `Order.compNeighbors S v` collects
   elements of `S` strictly comparable with `v`, satisfying the double-counting identity
   `∑ v ∈ S, #(compNeighbors S v) = 2 * #(comparablePairs S)`, maximum-degree lower bounds, and
   the isolated-antichain absorption identity `comparablePairs (F ∪ R) = comparablePairs R`.
2. **One-step isolated-fingerprint poset container lemma**: under comparable-pair supersaturation
   `d * #S ≤ #(comparablePairs S)` for subsets `S ⊆ B` of cardinality `#S > m`, greedy
   maximum-degree peeling with an isolated fingerprint produces a container family `𝒞` of
   cardinality at most `∑ j ≤ ⌊#B / (2 d + 1)⌋₊, (#B).choose j` whose members have size at most
   `m` and cover every antichain `I ⊆ B` (`Order.exists_posetContainer_step`).
3. **Iterated `k`-step poset container theorems and antichain counting**: iterating the one-step
   container construction across `k` density scales yields `Order.exists_posetContainers_real` and
   its integer-parameter specializations `Order.exists_posetContainers_nat` and
   `Order.exists_posetContainers_nat_sub_one`, together with bundled `Order.Antichain P` covering
   and cardinality bounds.
4. **Non-vacuity and hypothesis-sharpness witnesses**: concrete witnesses on `Bool × Bool`, `Fin 4`,
   and the three-element discrete poset `Order.DiscreteThree`, together with the general obstruction
   `Order.not_exists_containers_of_comparablePairs_univ_eq_empty` showing that comparable-pair
   supersaturation cannot be omitted.

## Main definitions

- `Order.comparablePairs`: strict comparable pairs `(x, y) ∈ S ×ˢ S` with `x < y`.
- `Order.compNeighbors`: elements of `S` strictly comparable with `v`.
- `Order.DiscreteThree`: three-element discrete poset providing a hypothesis-sharpness witness.

## Main results

- `Order.comparablePairs_eq_empty_iff`, `Order.card_comparablePairs_eq_zero_iff_isAntichain`:
  antichain characterization via vanishing strict comparable pairs.
- `Order.sum_card_compNeighbors_eq_two_mul_card_comparablePairs`,
  `Order.exists_compNeighbors_ge_of_nonempty`, `Order.exists_max_compNeighbors_ge`:
  comparability-graph double counting and maximum-degree lower bounds.
- `Order.comparablePairs_union_of_isAntichain`: isolated-antichain absorption identity.
- `Order.compNeighbors_eq_erase`, `Order.card_comparablePairs_of_linearOrder`: linear-order
  comparability neighborhood and pair count.
- `Order.exists_posetContainer_step`: one-step isolated-fingerprint poset container lemma.
- `Order.exists_posetContainers_real`, `Order.exists_posetContainers_nat`,
  `Order.exists_posetContainers_nat_sub_one`: iterated `k`-step poset container theorems.
- `Order.exists_mem_containers_subset_of_antichain`,
  `Order.card_antichain_le_sum_pow_of_containers`, `Order.card_antichain_le_of_containers`,
  `Order.card_antichain_le_rpow_of_containers`: bundled `Order.Antichain P` covering and counting
  bounds over a container family.
- `Order.card_comparablePairs_univ_boolProdBool`, `Order.comparablePairs_offDiag_boolProdBool`,
  `Order.exists_posetContainers_fin_four`,
  `Order.not_exists_containers_of_comparablePairs_univ_eq_empty`,
  `Order.comparablePairs_discreteThree`, `Order.not_exists_containers_discreteThree`:
  non-vacuity evaluations and sharpness obstructions.

## References

- Daniel J. Kleitman and Kenneth J. Winston, *On the number of graphs without 4-cycles*,
  Discrete Math. 41 (1982), 167–172, doi:10.1016/0012-365x(82)90204-7.
- József Balogh, Andrew Treglown, and Adam Zsolt Wagner, *Applications of graph containers in the
  Boolean lattice*, Random Structures Algorithms 49 (2016), 845–872, doi:10.1002/rsa.20666.
- Jonathan A. Noel, Alex Scott, and Benny Sudakov, *Supersaturation in posets and applications
  involving the container method*, J. Combin. Theory Ser. A 154 (2018), 247–284,
  doi:10.1016/j.jcta.2017.08.019.
- Konrad Engel, *Sperner Theory*, Cambridge University Press, 1997.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* Cosmin Pohoata, Dmitriy Zakharov, *On the number of high-dimensional partitions*,
  arXiv:2112.02436 (2021) (source licensed under CC BY 4.0).

## Tags

poset containers, comparable pairs, antichains, supersaturation, Kleitman-Winston method
-/

public section

open scoped Finset

namespace Order

/-! ### Comparable pairs and comparability neighborhoods -/

section ComparablePairs

variable {P : Type*} [PartialOrder P]

/-- Strict comparable pairs `(x, y) ∈ S ×ˢ S` with `x < y` inside a finite subset `S` of a
partially ordered set `P`. -/
@[expose] noncomputable def comparablePairs (S : Finset P) : Finset (P × P) := by
  classical
  exact (S ×ˢ S).filter fun p ↦ p.1 < p.2

/-- Definitional unfolding of `Order.comparablePairs`. -/
theorem comparablePairs_def (S : Finset P) :
    comparablePairs S = by
      classical
      exact (S ×ˢ S).filter fun p ↦ p.1 < p.2 := rfl

/-- Explicit filter representation of `Order.comparablePairs` under `[DecidableLT P]`. -/
theorem comparablePairs_eq_filter [DecidableLT P] (S : Finset P) :
    comparablePairs S = (S ×ˢ S).filter fun p ↦ p.1 < p.2 := by
  rw [comparablePairs_def]
  exact Finset.filter_congr_decidable _ _ _

/-- Membership criterion for `Order.comparablePairs`. -/
@[simp, grind =]
theorem mem_comparablePairs_iff {S : Finset P} {p : P × P} :
    p ∈ comparablePairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  classical
  rw [comparablePairs_eq_filter, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The empty subset spans zero strict comparable pairs. -/
@[simp]
theorem comparablePairs_empty : comparablePairs (∅ : Finset P) = ∅ := by ext p; simp

/-- Every singleton subset spans zero strict comparable pairs. -/
@[simp]
theorem comparablePairs_singleton (v : P) : comparablePairs ({v} : Finset P) = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_comparablePairs_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
    not_and]
  intro hx hy; rw [hx, hy]; exact lt_irrefl v

/-- `Order.comparablePairs` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem comparablePairs_mono {S T : Finset P} (hST : S ⊆ T) :
    comparablePairs S ⊆ comparablePairs T := fun _ hp ↦ by
  rw [mem_comparablePairs_iff] at hp ⊢
  exact ⟨hST hp.1, hST hp.2.1, hp.2.2⟩

/-- Monotonicity of `#(Order.comparablePairs S)` under subset inclusion. -/
theorem card_comparablePairs_mono {S T : Finset P} (hST : S ⊆ T) :
    #(comparablePairs S) ≤ #(comparablePairs T) :=
  Finset.card_le_card (comparablePairs_mono hST)

/-- A finite subset `S` of a poset has no strict comparable pairs if and only if `S` is an
antichain. -/
@[simp, grind =]
theorem comparablePairs_eq_empty_iff {S : Finset P} :
    comparablePairs S = ∅ ↔ IsAntichain (· ≤ ·) (S : Set P) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h x hx y hy hne hle ↦ h (x, y) ?_, fun h ⟨x, y⟩ hp ↦ ?_⟩
  · rw [mem_comparablePairs_iff]
    exact ⟨hx, hy, lt_of_le_of_ne hle hne⟩
  · rw [mem_comparablePairs_iff] at hp
    exact h hp.1 hp.2.1 hp.2.2.ne hp.2.2.le

/-- The number of strict comparable pairs in `S` equals `0` if and only if `S` is an antichain. -/
@[grind =]
theorem card_comparablePairs_eq_zero_iff_isAntichain {S : Finset P} :
    #(comparablePairs S) = 0 ↔ IsAntichain (· ≤ ·) (S : Set P) := by
  rw [Finset.card_eq_zero, comparablePairs_eq_empty_iff]

/-- Elements of `S` strictly comparable (`v < u` or `u < v`) with `v` in a partial order `P`. -/
@[expose] noncomputable def compNeighbors (S : Finset P) (v : P) : Finset P := by
  classical
  exact S.filter fun u ↦ v < u ∨ u < v

/-- Definitional unfolding of `Order.compNeighbors`. -/
theorem compNeighbors_def (S : Finset P) (v : P) :
    compNeighbors S v = by
      classical
      exact S.filter fun u ↦ v < u ∨ u < v := rfl

/-- Explicit filter representation of `Order.compNeighbors` under `[DecidableLT P]`. -/
theorem compNeighbors_eq_filter [DecidableLT P] (S : Finset P) (v : P) :
    compNeighbors S v = S.filter fun u ↦ v < u ∨ u < v := by
  rw [compNeighbors_def]
  exact Finset.filter_congr_decidable _ _ _

/-- Membership criterion for `Order.compNeighbors`. -/
@[simp, grind =]
theorem mem_compNeighbors_iff {S : Finset P} {v u : P} :
    u ∈ compNeighbors S v ↔ u ∈ S ∧ (v < u ∨ u < v) := by
  classical
  rw [compNeighbors_eq_filter, Finset.mem_filter]

/-- Every element of `compNeighbors S v` belongs to `S`. -/
theorem compNeighbors_subset (S : Finset P) (v : P) : compNeighbors S v ⊆ S :=
  fun _ hu ↦ (mem_compNeighbors_iff.mp hu).1

/-- The comparability neighborhood of any element in `∅` is `∅`. -/
@[simp]
theorem compNeighbors_empty (v : P) : compNeighbors (∅ : Finset P) v = ∅ := by ext u; simp

/-- Irreflexivity excludes `v` from its own comparability neighborhood `compNeighbors S v`. -/
theorem notMem_compNeighbors_self (S : Finset P) (v : P) : v ∉ compNeighbors S v := by
  rw [mem_compNeighbors_iff]; rintro ⟨-, h | h⟩ <;> exact lt_irrefl v h

/-- Monotonicity of `Order.compNeighbors` in the ambient subset `S`. -/
@[gcongr]
theorem compNeighbors_mono {S T : Finset P} (hST : S ⊆ T) (v : P) :
    compNeighbors S v ⊆ compNeighbors T v := fun _ hu ↦ by
  rw [mem_compNeighbors_iff] at hu ⊢; exact ⟨hST hu.1, hu.2⟩

/-- Double-counting identity in the comparability graph of `S`: summing `#(compNeighbors S v)` over
`v ∈ S` counts every strict comparable pair `(x, y)` with `x < y` exactly twice. -/
theorem sum_card_compNeighbors_eq_two_mul_card_comparablePairs (S : Finset P) :
    ∑ v ∈ S, #(compNeighbors S v) = 2 * #(comparablePairs S) := by
  classical
  have hsplit : ∀ v ∈ S,
      #(compNeighbors S v) = #(S.filter (v < ·)) + #(S.filter (· < v)) := fun v _ ↦ by
    have hunion : compNeighbors S v = S.filter (v < ·) ∪ S.filter (· < v) := by
      ext u
      simp only [Finset.mem_union, mem_compNeighbors_iff, Finset.mem_filter]
      exact and_or_left
    have hdisj : Disjoint (S.filter (v < ·)) (S.filter (· < v)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard : #(comparablePairs S) = ∑ v ∈ S, #(S.filter (v < ·)) := by
    rw [comparablePairs_eq_filter, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  have hswap : ∑ v ∈ S, #(S.filter (· < v)) = ∑ u ∈ S, #(S.filter (u < ·)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hswap, ← hcard, two_mul]

/-- Average-to-maximum comparability degree bound on a nonempty finite subset `S`: if
`d * #S ≤ #(comparablePairs S)`, then some `v ∈ S` has comparability degree at least `2 * d`. -/
theorem exists_compNeighbors_ge_of_nonempty {S : Finset P} {d : ℝ} (hS : S.Nonempty)
    (hd : d * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ)) :
    ∃ v ∈ S, 2 * d ≤ (#(compNeighbors S v) : ℝ) := by
  have hsum : ∑ _v ∈ S, (2 * d) ≤ ∑ v ∈ S, (#(compNeighbors S v) : ℝ) := by
    have hcast : (∑ v ∈ S, (#(compNeighbors S v) : ℝ)) = 2 * (#(comparablePairs S) : ℝ) := by
      exact_mod_cast sum_card_compNeighbors_eq_two_mul_card_comparablePairs S
    rw [Finset.sum_const, nsmul_eq_mul, hcast]
    linarith
  exact Finset.exists_le_of_sum_le hS hsum

/-- Maximum comparability degree lower bound above a nonnegative threshold `m`: if `0 ≤ m`,
`m < #S`, and `d * #S ≤ #(comparablePairs S)`, then `S` contains an element `v` with
`2 * d ≤ #(compNeighbors S v)`. -/
theorem exists_max_compNeighbors_ge {S : Finset P} {m d : ℝ} (hm : 0 ≤ m) (hS : m < (#S : ℝ))
    (hd : d * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ)) :
    ∃ v ∈ S, 2 * d ≤ (#(compNeighbors S v) : ℝ) := by
  have hpos : 0 < #S := by
    have hposR : (0 : ℝ) < (#S : ℝ) := lt_of_le_of_lt hm hS
    exact_mod_cast hposR
  exact exists_compNeighbors_ge_of_nonempty (Finset.card_pos.mp hpos) hd

/-- Isolated-antichain identity: if `F` is an antichain and every element of `F` is incomparable
with every element of `R`, then `comparablePairs (F ∪ R) = comparablePairs R`. -/
theorem comparablePairs_union_of_isAntichain [DecidableEq P] {F R : Finset P}
    (hF : IsAntichain (· ≤ ·) (F : Set P))
    (hFR : ∀ u ∈ F, ∀ w ∈ R, ¬ (u ≤ w) ∧ ¬ (w ≤ u)) :
    comparablePairs (F ∪ R) = comparablePairs R := by
  refine Finset.Subset.antisymm (fun ⟨x, y⟩ hp ↦ ?_)
    (comparablePairs_mono Finset.subset_union_right)
  rw [mem_comparablePairs_iff] at hp ⊢
  rcases Finset.mem_union.mp hp.1 with hxF | hxR <;>
    rcases Finset.mem_union.mp hp.2.1 with hyF | hyR
  · exact False.elim (hF hxF hyF hp.2.2.ne hp.2.2.le)
  · exact False.elim ((hFR x hxF y hyR).1 hp.2.2.le)
  · exact False.elim ((hFR y hyF x hxR).2 hp.2.2.le)
  · exact ⟨hxR, hyR, hp.2.2⟩

end ComparablePairs

section LinearOrder

variable {L : Type*} [LinearOrder L]

/-- In a linear order, the comparability neighborhood of `v` in `S` is `S.erase v`. -/
theorem compNeighbors_eq_erase [DecidableEq L] (S : Finset L) (v : L) :
    compNeighbors S v = S.erase v := by
  ext u
  simp only [mem_compNeighbors_iff, Finset.mem_erase]
  refine ⟨fun ⟨hu, hlt⟩ ↦ ⟨?_, hu⟩, fun ⟨hne, hu⟩ ↦ ⟨hu, (lt_or_gt_of_ne hne).symm⟩⟩
  rcases hlt with h | h <;> [exact h.ne'; exact h.ne]

/-- In any linear order, every two-element subset of `S` forms a strict comparable pair, so
`#(comparablePairs S) = (#S).choose 2`. -/
@[simp]
theorem card_comparablePairs_of_linearOrder (S : Finset L) :
    #(comparablePairs S) = (#S).choose 2 := by
  classical
  have hdeg : ∀ v ∈ S, #(compNeighbors S v) = #S - 1 := fun v hv ↦ by
    rw [compNeighbors_eq_erase, Finset.card_erase_of_mem hv]
  have h2 : 2 * #(comparablePairs S) = #S * (#S - 1) := by
    rw [← sum_card_compNeighbors_eq_two_mul_card_comparablePairs, Finset.sum_congr rfl hdeg,
      Finset.sum_const, smul_eq_mul]
  have hch : 2 * (#S).choose 2 = #S * (#S - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self #S).two_dvd]
  omega

end LinearOrder

/-! ### One-step isolated-fingerprint poset container construction -/

section ContainerStep

variable {P : Type*} [PartialOrder P]

omit [PartialOrder P] in
private noncomputable def elemRank (B : Finset P) (v : P) : ℕ := by
  classical
  exact if hv : v ∈ B then (Fintype.equivFin ↥B ⟨v, hv⟩).val else 0

omit [PartialOrder P] in
private lemma elemRank_lt_succ (B : Finset P) (v : P) : elemRank B v < #B + 1 := by
  classical
  rw [elemRank]
  split_ifs with hv
  · have hlt := (Fintype.equivFin ↥B ⟨v, hv⟩).isLt
    have hcard : Fintype.card ↥B = #B := Fintype.card_coe B
    omega
  · omega

private noncomputable def peelKey (B R : Finset P) (v : P) : ℕ :=
  #(compNeighbors R v) * (#B + 1) + elemRank B v

private noncomputable def pickMaxDeg (B R : Finset P) (hR : R.Nonempty) : P :=
  (Finset.exists_max_image R (peelKey B R) hR).choose

private lemma pickMaxDeg_mem (B R : Finset P) (hR : R.Nonempty) :
    pickMaxDeg B R hR ∈ R :=
  (Finset.exists_max_image R (peelKey B R) hR).choose_spec.1

private lemma le_card_compNeighbors_pickMaxDeg (B R : Finset P) (hR : R.Nonempty)
    {u : P} (hu : u ∈ R) :
    #(compNeighbors R u) ≤ #(compNeighbors R (pickMaxDeg B R hR)) := by
  have hle : peelKey B R u ≤ peelKey B R (pickMaxDeg B R hR) :=
    (Finset.exists_max_image R (peelKey B R) hR).choose_spec.2 u hu
  dsimp only [peelKey] at hle
  have hrk₂ := elemRank_lt_succ B (pickMaxDeg B R hR)
  by_contra hgt
  push Not at hgt
  have hmul : (#(compNeighbors R (pickMaxDeg B R hR)) + 1) * (#B + 1) ≤
      #(compNeighbors R u) * (#B + 1) := Nat.mul_le_mul_right (#B + 1) hgt
  have hexp : (#(compNeighbors R (pickMaxDeg B R hR)) + 1) * (#B + 1) =
      #(compNeighbors R (pickMaxDeg B R hR)) * (#B + 1) + (#B + 1) := add_one_mul _ _
  omega

private noncomputable def peelRun [DecidableEq P] (B : Finset P) (m : ℝ) :
    ℕ → Finset P → Finset P → Finset P → Finset P × Finset P
  | 0, Facc, R, _ => (Facc, R)
  | n + 1, Facc, R, X =>
      if m < (#(Facc ∪ R) : ℝ) then
        if hR : R.Nonempty then
          let v := pickMaxDeg B R hR
          if v ∈ X then
            peelRun B m n (insert v Facc) (R \ insert v (compNeighbors R v)) X
          else
            peelRun B m n Facc (R.erase v) X
        else (Facc, R)
      else (Facc, R)

private lemma disjoint_of_incomp {F R : Finset P}
    (hFR : ∀ u ∈ F, ∀ w ∈ R, ¬ (u ≤ w) ∧ ¬ (w ≤ u)) : Disjoint F R := by
  rw [Finset.disjoint_left]
  intro x hxF hxR
  exact (hFR x hxF x hxR).1 le_rfl

private lemma peelRun_step_in_antichain [DecidableEq P] {Facc R I : Finset P} {v : P}
    (hvR : v ∈ R) (hvI : v ∈ I) (hI : IsAntichain (· ≤ ·) (I : Set P))
    (hcov : I ⊆ Facc ∪ R) (hFI : Facc ⊆ I)
    (hiso : ∀ u ∈ Facc, ∀ w ∈ R, ¬ (u ≤ w) ∧ ¬ (w ≤ u)) :
    let Facc' := insert v Facc
    let R' := R \ insert v (compNeighbors R v)
    Facc' ∪ R' ⊆ Facc ∪ R ∧
      I ⊆ Facc' ∪ R' ∧
      Facc' ⊆ I ∧
      (∀ u ∈ Facc', ∀ w ∈ R', ¬ (u ≤ w) ∧ ¬ (w ≤ u)) := by
  intro Facc' R'
  refine ⟨?_, ?_, Finset.insert_subset hvI hFI, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxR'
    · rcases Finset.mem_insert.mp hxF with rfl | hxFacc
      · exact Finset.mem_union_right _ hvR
      · exact Finset.mem_union_left _ hxFacc
    · exact Finset.mem_union_right _ (Finset.sdiff_subset hxR')
  · intro x hxI
    rcases Finset.mem_union.mp (hcov hxI) with hxF | hxR
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxF)
    · by_cases hxv : x = v
      · exact Finset.mem_union_left _ (hxv ▸ Finset.mem_insert_self v Facc)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxR, fun hxNv ↦ ?_⟩)
        rcases Finset.mem_insert.mp hxNv with hxeq | hxcomp
        · exact hxv hxeq
        · rcases (mem_compNeighbors_iff.mp hxcomp).2 with hlt | hlt
          · exact hI hvI hxI hlt.ne hlt.le
          · exact hI hxI hvI hlt.ne hlt.le
  · intro u hu w hw
    have hwR : w ∈ R := Finset.sdiff_subset hw
    rcases Finset.mem_insert.mp hu with hu_eq | huF
    · have hw_not : w ∉ insert v (compNeighbors R v) := (Finset.mem_sdiff.mp hw).2
      have hw_ne : w ≠ v := fun h ↦ by rw [h] at hw_not; exact hw_not (Finset.mem_insert_self _ _)
      have hw_nc : w ∉ compNeighbors R v := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
      rw [hu_eq]
      refine ⟨fun hle ↦ hw_nc (mem_compNeighbors_iff.mpr
          ⟨hwR, Or.inl (lt_of_le_of_ne hle hw_ne.symm)⟩),
        fun hle ↦ hw_nc (mem_compNeighbors_iff.mpr
          ⟨hwR, Or.inr (lt_of_le_of_ne hle hw_ne)⟩)⟩
    · exact hiso u huF w hwR

private lemma peelRun_spec [DecidableEq P] {B : Finset P} {m d : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d)
    (hsuper : ∀ S : Finset P, S ⊆ B → m < (#S : ℝ) →
      d * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ))
    {I : Finset P} (hI : IsAntichain (· ≤ ·) (I : Set P)) :
    ∀ (n : ℕ) (Facc R : Finset P),
      #R ≤ n →
      Facc ∪ R ⊆ B →
      I ⊆ Facc ∪ R →
      Facc ⊆ I →
      (∀ u ∈ Facc, ∀ w ∈ R, ¬ (u ≤ w) ∧ ¬ (w ≤ u)) →
      let out := peelRun B m n Facc R I
      out.1 ∪ out.2 ⊆ Facc ∪ R ∧
        I ⊆ out.1 ∪ out.2 ∧
        Facc ⊆ out.1 ∧
        out.1 ⊆ Facc ∪ R ∧
        (#(out.1 ∪ out.2) : ℝ) ≤ m ∧
        (2 * d + 1) * ((#out.1 : ℝ) - (#Facc : ℝ)) ≤ (#R : ℝ) ∧
        peelRun B m n Facc R out.1 = out := by
  intro n
  induction n with
  | zero =>
    -- Base case: `R = ∅`, so `Facc ∪ ∅` is an antichain and supersaturation forces `≤ m`.
    intro Facc R hRn hsub hcov hFI _
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hRn)
    subst hR0
    dsimp only [peelRun]
    refine ⟨Finset.Subset.rfl, hcov, Finset.Subset.rfl, Finset.subset_union_left, ?_, ?_, rfl⟩
    · by_contra hgt
      push Not at hgt
      have hpos : (0 : ℝ) < (#(Facc ∪ ∅) : ℝ) := lt_of_le_of_lt hm hgt
      have hcp := hsuper (Facc ∪ ∅) hsub hgt
      have hFanti : IsAntichain (· ≤ ·) ((Facc ∪ ∅ : Finset P) : Set P) := by
        rw [Finset.union_empty]
        exact hI.subset hFI
      have hzero : #(comparablePairs (Facc ∪ ∅)) = 0 :=
        card_comparablePairs_eq_zero_iff_isAntichain.mpr hFanti
      rw [hzero, Nat.cast_zero] at hcp
      linarith [mul_pos hd hpos]
    · simp
  | succ n ih =>
    intro Facc R hRn hsub hcov hFI hiso
    by_cases hgt : m < (#(Facc ∪ R) : ℝ)
    · -- Step 1: Active peeling step (`|Facc ∪ R| > m`); absorb and extract high-degree `v`.
      have hFanti : IsAntichain (· ≤ ·) (Facc : Set P) := hI.subset hFI
      have hcp_eq : comparablePairs (Facc ∪ R) = comparablePairs R :=
        comparablePairs_union_of_isAntichain hFanti hiso
      have hposS : (0 : ℝ) < (#(Facc ∪ R) : ℝ) := lt_of_le_of_lt hm hgt
      have hcp : d * (#(Facc ∪ R) : ℝ) ≤ (#(comparablePairs R) : ℝ) := by
        rw [← hcp_eq]
        exact hsuper (Facc ∪ R) hsub hgt
      have hR : R.Nonempty := by
        by_contra hRempty
        rw [Finset.not_nonempty_iff_eq_empty] at hRempty
        have hcp0 : (#(comparablePairs R) : ℝ) = 0 := by
          rw [hRempty, comparablePairs_empty, Finset.card_empty, Nat.cast_zero]
        linarith [mul_pos hd hposS]
      set v := pickMaxDeg B R hR
      have hvR : v ∈ R := pickMaxDeg_mem B R hR
      have hdisjFR : Disjoint Facc R := disjoint_of_incomp hiso
      have hv_not_Facc : v ∉ Facc := Finset.disjoint_right.mp hdisjFR hvR
      have hdR : d * (#R : ℝ) ≤ (#(comparablePairs R) : ℝ) := by
        have hRle : (#R : ℝ) ≤ (#(Facc ∪ R) : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.subset_union_right
        exact (mul_le_mul_of_nonneg_left hRle hd.le).trans hcp
      obtain ⟨u, huR, hu_deg⟩ := exists_compNeighbors_ge_of_nonempty hR hdR
      have hv_deg : 2 * d ≤ (#(compNeighbors R v) : ℝ) :=
        hu_deg.trans (by exact_mod_cast le_card_compNeighbors_pickMaxDeg B R hR huR)
      by_cases hvI : v ∈ I
      · -- Step 2a: `v ∈ I`; add `v` to `Facc` and remove its closed neighborhood from `R`.
        set Nv := insert v (compNeighbors R v)
        set R' := R \ Nv
        set Facc' := insert v Facc
        have hstep_I : peelRun B m (n + 1) Facc R I = peelRun B m n Facc' R' I := by
          simp only [peelRun, hgt, ↓reduceIte, hR, ↓reduceDIte, v, hvI, Facc', R', Nv]
        have hNv_sub : Nv ⊆ R := Finset.insert_subset hvR (compNeighbors_subset R v)
        have hNv_card : #Nv = #(compNeighbors R v) + 1 :=
          Finset.card_insert_of_notMem (notMem_compNeighbors_self R v)
        have hR'_card_eq : #R' + #Nv = #R := Finset.card_sdiff_add_card_eq_card hNv_sub
        have hR'n : #R' ≤ n := by omega
        have hstep_inv := peelRun_step_in_antichain hvR hvI hI hcov hFI hiso
        dsimp only at hstep_inv
        obtain ⟨hsub', hcov', hFI', hiso'⟩ := hstep_inv
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih Facc' R' hR'n (hsub'.trans hsub) hcov' hFI' hiso'
        set out := peelRun B m n Facc' R' I
        have hv_out : v ∈ out.1 := h3 (Finset.mem_insert_self v Facc)
        have hFacc'_card : (#Facc' : ℝ) = (#Facc : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hv_not_Facc, Nat.cast_add, Nat.cast_one]
        have hR'_real : (#R' : ℝ) + (2 * d + 1) ≤ (#R : ℝ) := by
          have hsumR : (#R' : ℝ) + (#Nv : ℝ) = (#R : ℝ) := by exact_mod_cast hR'_card_eq
          have hNvR : 2 * d + 1 ≤ (#Nv : ℝ) := by
            rw [hNv_card, Nat.cast_add, Nat.cast_one]
            linarith
          linarith
        dsimp only
        rw [hstep_I]
        refine ⟨h1.trans hsub', h2, (Finset.subset_insert v Facc).trans h3,
          h4.trans hsub', h5, ?_, ?_⟩
        · calc (2 * d + 1) * ((#out.1 : ℝ) - (#Facc : ℝ))
              = (2 * d + 1) * ((#out.1 : ℝ) - (#Facc' : ℝ)) + (2 * d + 1) := by
                rw [hFacc'_card]; ring
            _ ≤ (#R' : ℝ) + (2 * d + 1) := by linarith
            _ ≤ (#R : ℝ) := hR'_real
        · simp only [peelRun, hgt, ↓reduceIte, hR, ↓reduceDIte, v, hv_out]
          exact h7
      · -- Step 2b: `v ∉ I`; discard `v` from `R` while keeping `Facc` unchanged.
        set R' := R.erase v
        have hstep_notI : peelRun B m (n + 1) Facc R I = peelRun B m n Facc R' I := by
          simp only [peelRun, hgt, ↓reduceIte, hR, ↓reduceDIte, v, hvI, R']
        have hR'n : #R' ≤ n := by
          have hcard_er : #R' = #R - 1 := Finset.card_erase_of_mem hvR
          have hpos_R : 1 ≤ #R := Finset.card_pos.mpr hR
          omega
        have hsub' : Facc ∪ R' ⊆ Facc ∪ R :=
          Finset.union_subset_union Finset.Subset.rfl (Finset.erase_subset v R)
        have hcov' : I ⊆ Facc ∪ R' := by
          intro x hxI
          rcases Finset.mem_union.mp (hcov hxI) with hxF | hxR
          · exact Finset.mem_union_left _ hxF
          · have hxv : x ≠ v := fun h ↦ hvI (h ▸ hxI)
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxR⟩)
        have hiso' : ∀ u ∈ Facc, ∀ w ∈ R', ¬ (u ≤ w) ∧ ¬ (w ≤ u) :=
          fun u hu w hw ↦ hiso u hu w (Finset.erase_subset v R hw)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih Facc R' hR'n (hsub'.trans hsub) hcov' hFI hiso'
        set out := peelRun B m n Facc R' I
        have hv_not_out : v ∉ out.1 := by
          intro hv_mem
          rcases Finset.mem_union.mp (h4 hv_mem) with hvF | hvR'
          · exact hv_not_Facc hvF
          · exact Finset.notMem_erase v R hvR'
        have hR'_le : (#R' : ℝ) ≤ (#R : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.erase_subset v R)
        dsimp only
        rw [hstep_notI]
        refine ⟨h1.trans hsub', h2, h3, h4.trans hsub', h5, h6.trans hR'_le, ?_⟩
        simp only [peelRun, hgt, ↓reduceIte, hR, ↓reduceDIte, v, hv_not_out]
        exact h7
    · -- Step 3: Halting condition (`|Facc ∪ R| ≤ m`) holds for both `X = I` and `X = Facc`.
      have hstep_stop : ∀ X, peelRun B m (n + 1) Facc R X = (Facc, R) := fun X ↦ by
        simp only [peelRun, hgt, ↓reduceIte]
      dsimp only
      rw [hstep_stop I]
      refine ⟨Finset.Subset.rfl, hcov, Finset.Subset.rfl, Finset.subset_union_left,
        le_of_not_gt hgt, ?_, hstep_stop Facc⟩
      simp

private lemma sum_range_choose_mono {a b t₁ t₂ : ℕ} (hab : a ≤ b) (ht : t₁ ≤ t₂) :
    ∑ j ∈ Finset.range (t₁ + 1), a.choose j ≤ ∑ j ∈ Finset.range (t₂ + 1), b.choose j := by
  calc ∑ j ∈ Finset.range (t₁ + 1), a.choose j
      ≤ ∑ j ∈ Finset.range (t₁ + 1), b.choose j :=
        Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hab
    _ ≤ ∑ j ∈ Finset.range (t₂ + 1), b.choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right ht 1))

/-- **One-Step Isolated-Fingerprint Poset Container Theorem**: given a finite subset `B` of a
partially ordered set `P` and real parameters `m ≥ 0`, `d > 0` such that every subset `S ⊆ B` of
cardinality `#S > m` spans at least `d * #S` strict comparable pairs, there exists a finite family
`𝒞` of containers `A ⊆ B` of cardinality `#A ≤ m` covering every antichain `I ⊆ B`, with
`#𝒞 ≤ ∑ j ≤ ⌊#B / (2 d + 1)⌋₊, (#B).choose j` (and monotone upper bounds for every `M ≥ #B`). -/
theorem exists_posetContainer_step (B : Finset P) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 < d)
    (hsuper : ∀ S : Finset P, S ⊆ B → m < (#S : ℝ) →
      d * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ)) :
    ∃ 𝒞 : Finset (Finset P),
      #𝒞 ≤ ∑ j ∈ Finset.range (⌊(#B : ℝ) / (2 * d + 1)⌋₊ + 1), (#B).choose j ∧
      (∀ M : ℕ, #B ≤ M →
        #𝒞 ≤ ∑ j ∈ Finset.range (⌊(M : ℝ) / (2 * d + 1)⌋₊ + 1), M.choose j) ∧
      (∀ A ∈ 𝒞, A ⊆ B ∧ (#A : ℝ) ≤ m ∧ #A ≤ ⌊m⌋₊) ∧
      ∀ I : Finset P, I ⊆ B → IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ 𝒞, I ⊆ A := by
  classical
  set t : ℕ := ⌊(#B : ℝ) / (2 * d + 1)⌋₊
  let fps : Finset (Finset P) := (Finset.range (t + 1)).biUnion fun j ↦ B.powersetCard j
  let decode : Finset P → Finset P := fun F ↦
    let out := peelRun B m #B ∅ B F
    out.1 ∪ out.2
  let 𝒞 : Finset (Finset P) := (fps.image decode).filter fun A ↦ A ⊆ B ∧ (#A : ℝ) ≤ m
  have hcard_fps : #fps ≤ ∑ j ∈ Finset.range (t + 1), (#B).choose j := by
    calc #fps ≤ ∑ j ∈ Finset.range (t + 1), #(B.powersetCard j) := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (t + 1), (#B).choose j := by simp [Finset.card_powersetCard]
  have hcard_𝒞 : #𝒞 ≤ ∑ j ∈ Finset.range (t + 1), (#B).choose j :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hcard_fps)
  refine ⟨𝒞, hcard_𝒞, ?_, ?_, ?_⟩
  · intro M hBM
    have htM : t ≤ ⌊(M : ℝ) / (2 * d + 1)⌋₊ := by
      refine Nat.floor_mono ?_
      have hBM_real : (#B : ℝ) ≤ (M : ℝ) := by exact_mod_cast hBM
      exact div_le_div_of_nonneg_right hBM_real (by positivity)
    exact hcard_𝒞.trans (sum_range_choose_mono hBM htM)
  · intro A hA
    obtain ⟨_, hAB, hAm⟩ := Finset.mem_filter.mp hA
    exact ⟨hAB, hAm, Nat.le_floor hAm⟩
  · intro I hIB hI
    have hsub0 : (∅ : Finset P) ∪ B ⊆ B := by simp
    have hcov0 : I ⊆ (∅ : Finset P) ∪ B := by simpa using hIB
    have hiso0 : ∀ u ∈ (∅ : Finset P), ∀ w ∈ B, ¬ (u ≤ w) ∧ ¬ (w ≤ u) := by simp
    obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ :=
      peelRun_spec hm hd hsuper hI #B ∅ B le_rfl hsub0 hcov0 (Finset.empty_subset I) hiso0
    set out := peelRun B m #B ∅ B I
    have hout1_B : out.1 ⊆ B := h4.trans hsub0
    have hout_B : out.1 ∪ out.2 ⊆ B := h1.trans hsub0
    have hout1_t : #out.1 ≤ t := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity), mul_comm]
      simpa using h6
    have hout1_fps : out.1 ∈ fps := by
      rw [Finset.mem_biUnion]
      exact ⟨#out.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hout1_t),
        Finset.mem_powersetCard.mpr ⟨hout1_B, rfl⟩⟩
    have hdec_eq : decode out.1 = out.1 ∪ out.2 := by
      dsimp only [decode]
      rw [h7]
    refine ⟨out.1 ∪ out.2, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨out.1, hout1_fps, hdec_eq⟩, hout_B, h5⟩, h2⟩

end ContainerStep

/-! ### Iterated `k`-step poset container theorems and antichain enumeration -/

section IteratedContainers

variable {P : Type*} [PartialOrder P] [Fintype P]

omit [PartialOrder P] in
private lemma m_nonneg_of_hm0 {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm0 : (Fintype.card P : ℝ) ≤ m 0) (hm : ∀ r : Fin k, 0 ≤ m r.succ) :
    ∀ r : Fin (k + 1), 0 ≤ m r :=
  Fin.cases ((Nat.cast_nonneg (Fintype.card P)).trans hm0) hm

/-- **Iterated Poset Container Theorem (Real Parameters)**: given `k` density scales with
`Fintype.card P ≤ m 0`, `0 ≤ m r.succ`, `0 < d r`, and comparable-pair supersaturation
`d r * #S ≤ #(comparablePairs S)` whenever `m r.succ < #S`, there exists a container family `ℱ`
covering all antichains of `P` with `#A ≤ m (Fin.last k)` for every `A ∈ ℱ` and
`#ℱ ≤ ∏ r : Fin k, ∑ j ≤ ⌊⌊m r.castSucc⌋₊ / (2 d r + 1)⌋₊, ⌊m r.castSucc⌋₊.choose j`
(hence also at most `∏ r : Fin k, ∑ j ≤ ⌊m r.castSucc / (2 d r + 1)⌋₊, ⌊m r.castSucc⌋₊.choose j`).
-/
theorem exists_posetContainers_real {k : ℕ} {m : Fin (k + 1) → ℝ} {d : Fin k → ℝ}
    (hm0 : (Fintype.card P : ℝ) ≤ m 0)
    (hm : ∀ r : Fin k, 0 ≤ m r.succ)
    (hd : ∀ r : Fin k, 0 < d r)
    (hsuper : ∀ (r : Fin k) (S : Finset P),
      m r.succ < (#S : ℝ) → d r * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ)) :
    ∃ ℱ : Finset (Finset P),
      #ℱ ≤ ∏ r : Fin k,
        ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
          ⌊m r.castSucc⌋₊.choose j ∧
      #ℱ ≤ ∏ r : Fin k,
        ∑ j ∈ Finset.range (⌊m r.castSucc / (2 * d r + 1)⌋₊ + 1),
          ⌊m r.castSucc⌋₊.choose j ∧
      (∀ A ∈ ℱ, (#A : ℝ) ≤ m (Fin.last k) ∧ #A ≤ ⌊m (Fin.last k)⌋₊) ∧
      ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A := by
  classical
  suffices htight : ∃ ℱ : Finset (Finset P),
      #ℱ ≤ ∏ r : Fin k,
        ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
          ⌊m r.castSucc⌋₊.choose j ∧
      (∀ A ∈ ℱ, (#A : ℝ) ≤ m (Fin.last k) ∧ #A ≤ ⌊m (Fin.last k)⌋₊) ∧
      ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A by
    obtain ⟨ℱ, hcard, hsize, hcov⟩ := htight
    have hall_nonneg : ∀ r : Fin (k + 1), 0 ≤ m r := m_nonneg_of_hm0 hm0 hm
    have hprod_le : (∏ r : Fin k,
          ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
            ⌊m r.castSucc⌋₊.choose j) ≤
        ∏ r : Fin k,
          ∑ j ∈ Finset.range (⌊m r.castSucc / (2 * d r + 1)⌋₊ + 1),
            ⌊m r.castSucc⌋₊.choose j := by
      refine Finset.prod_le_prod fun r _ ↦
        sum_range_choose_mono le_rfl (Nat.floor_mono ?_)
      have hfl : (⌊m r.castSucc⌋₊ : ℝ) ≤ m r.castSucc := Nat.floor_le (hall_nonneg r.castSucc)
      exact div_le_div_of_nonneg_right hfl (by have := hd r; positivity)
    exact ⟨ℱ, hcard, hcard.trans hprod_le, hsize, hcov⟩
  induction k with
  | zero =>
    refine ⟨{Finset.univ}, by simp, ?_, fun I _ ↦ ⟨Finset.univ, Finset.mem_singleton_self _,
      Finset.subset_univ I⟩⟩
    intro A hA
    rw [Finset.mem_singleton] at hA
    subst hA
    have hcard_univ : (#(Finset.univ : Finset P) : ℝ) ≤ m (Fin.last 0) := by
      simpa [Finset.card_univ] using hm0
    exact ⟨hcard_univ, Nat.le_floor hcard_univ⟩
  | succ k ih =>
    have hm' : ∀ r : Fin k, 0 ≤ m r.castSucc.succ := fun r ↦ hm r.castSucc
    have hd' : ∀ r : Fin k, 0 < d r.castSucc := fun r ↦ hd r.castSucc
    have hsuper' : ∀ (r : Fin k) (S : Finset P),
        m r.castSucc.succ < (#S : ℝ) → d r.castSucc * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ) :=
      fun r S hS ↦ hsuper r.castSucc S hS
    obtain ⟨ℱ₀, hcard₀, hsize₀, hcov₀⟩ :=
      ih (m := fun r ↦ m r.castSucc) (d := fun r ↦ d r.castSucc) hm0 hm' hd' hsuper'
    have hstep : ∀ B : Finset P, ∃ 𝒞 : Finset (Finset P),
        #𝒞 ≤ ∑ j ∈ Finset.range (⌊(#B : ℝ) / (2 * d (Fin.last k) + 1)⌋₊ + 1), (#B).choose j ∧
        (∀ M : ℕ, #B ≤ M →
          #𝒞 ≤ ∑ j ∈ Finset.range (⌊(M : ℝ) / (2 * d (Fin.last k) + 1)⌋₊ + 1), M.choose j) ∧
        (∀ A ∈ 𝒞, A ⊆ B ∧ (#A : ℝ) ≤ m (Fin.last (k + 1)) ∧ #A ≤ ⌊m (Fin.last (k + 1))⌋₊) ∧
        ∀ I : Finset P, I ⊆ B → IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ 𝒞, I ⊆ A := by
      intro B
      have hlast_eq : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [← hlast_eq]
      exact exists_posetContainer_step B (hm (Fin.last k)) (hd (Fin.last k))
        fun S _ hS ↦ hsuper (Fin.last k) S hS
    let stepFam : Finset P → Finset (Finset P) := fun B ↦ (hstep B).choose
    let ℱ : Finset (Finset P) := ℱ₀.biUnion stepFam
    set M_last : ℕ := ⌊m (Fin.last k).castSucc⌋₊
    set K_last : ℕ :=
      ∑ j ∈ Finset.range (⌊(M_last : ℝ) / (2 * d (Fin.last k) + 1)⌋₊ + 1), M_last.choose j
    have hcard_ℱ : #ℱ ≤ #ℱ₀ * K_last := by
      calc #ℱ ≤ ∑ B ∈ ℱ₀, #(stepFam B) := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ ℱ₀, K_last := Finset.sum_le_sum fun B hB ↦
            (hstep B).choose_spec.2.1 M_last (hsize₀ B hB).2
        _ = #ℱ₀ * K_last := by simp
    refine ⟨ℱ, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_castSucc]
      exact hcard_ℱ.trans (Nat.mul_le_mul_right K_last hcard₀)
    · intro A hA
      obtain ⟨B, -, hAB⟩ := Finset.mem_biUnion.mp hA
      exact ((hstep B).choose_spec.2.2.1 A hAB).2
    · intro I hI
      obtain ⟨B, hB, hIB⟩ := hcov₀ I hI
      obtain ⟨A, hA, hIA⟩ := (hstep B).choose_spec.2.2.2 I hIB hI
      exact ⟨A, Finset.mem_biUnion.mpr ⟨B, hB, hA⟩, hIA⟩

private lemma floor_natCast_div_eq (a b : ℕ) : ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le hb]
      have hfl : (⌊(a : ℝ) / (b : ℝ)⌋₊ : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
        Nat.floor_le (by positivity)
      have hmul : (⌊(a : ℝ) / (b : ℝ)⌋₊ : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
        rwa [le_div_iff₀ (by exact_mod_cast hb)] at hfl
      exact_mod_cast hmul
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ (by exact_mod_cast hb)]
      exact_mod_cast Nat.div_mul_le_self a b

/-- **Iterated Poset Container Theorem (Integer Parameters)**: if `Fintype.card P ≤ m 0`,
`1 ≤ d r`, and every subset `S` of `P` with `#S > m r.succ` spans at least `#S * d r` strict
comparable pairs, then there exists a container family `ℱ` covering all antichains of `P` with
`#ℱ ≤ ∏ r : Fin k, ∑ j ≤ m r.castSucc / (2 * d r + 1), (m r.castSucc).choose j` and
`#A ≤ m (Fin.last k)` for all `A ∈ ℱ`. -/
theorem exists_posetContainers_nat {k : ℕ} {m : Fin (k + 1) → ℕ} {d : Fin k → ℕ}
    (hm0 : Fintype.card P ≤ m 0)
    (hd : ∀ r : Fin k, 1 ≤ d r)
    (hsuper : ∀ (r : Fin k) (S : Finset P),
      m r.succ < #S → #S * d r ≤ #(comparablePairs S)) :
    ∃ ℱ : Finset (Finset P),
      #ℱ ≤ ∏ r : Fin k,
        ∑ j ∈ Finset.range (m r.castSucc / (2 * d r + 1) + 1),
          (m r.castSucc).choose j ∧
      (∀ A ∈ ℱ, #A ≤ m (Fin.last k) ∧
        (#A : ℝ) ≤ (m (Fin.last k) : ℝ) +
          ∑ r : Fin k, (m r.castSucc : ℝ) / (2 * (d r : ℝ) + 1)) ∧
      ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A := by
  have hm0' : (Fintype.card P : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hm0
  have hm' : ∀ r : Fin k, (0 : ℝ) ≤ (m r.succ : ℝ) := fun _ ↦ Nat.cast_nonneg _
  have hd' : ∀ r : Fin k, (0 : ℝ) < (d r : ℝ) := fun r ↦ by
    have hr := hd r
    exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsuper' : ∀ (r : Fin k) (S : Finset P),
      (m r.succ : ℝ) < (#S : ℝ) → (d r : ℝ) * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ) := by
    intro r S hS
    have hSnat : m r.succ < #S := by exact_mod_cast hS
    rw [mul_comm]
    exact_mod_cast hsuper r S hSnat
  obtain ⟨ℱ, -, hcard, hsize, hcov⟩ :=
    exists_posetContainers_real (m := fun r ↦ (m r : ℝ)) (d := fun r ↦ (d r : ℝ))
      hm0' hm' hd' hsuper'
  refine ⟨ℱ, ?_, ?_, hcov⟩
  · convert hcard using 2 with r
    rw [Nat.floor_natCast]
    have hdiv : ⌊(m r.castSucc : ℝ) / (2 * (d r : ℝ) + 1)⌋₊ =
        m r.castSucc / (2 * d r + 1) := by
      have hcast : (2 * (d r : ℝ) + 1 : ℝ) = ((2 * d r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, floor_natCast_div_eq]
    rw [hdiv]
  · intro A hA
    have hAm : #A ≤ m (Fin.last k) := by
      simpa [Nat.floor_natCast] using (hsize A hA).2
    have hsum_nonneg : (0 : ℝ) ≤ ∑ r : Fin k, (m r.castSucc : ℝ) / (2 * (d r : ℝ) + 1) :=
      Finset.sum_nonneg fun r _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
    exact ⟨hAm, (hsize A hA).1.trans (le_add_of_nonneg_right hsum_nonneg)⟩

/-- Noel–Scott–Sudakov integer container bound with positive thresholds `1 ≤ m r.succ`: every
container `A ∈ ℱ` satisfies the classical additive-slack bound
`(#A : ℝ) ≤ m (Fin.last k) + ∑ r : Fin k, (m r.succ - 1) / (2 * d r + 1)`. -/
theorem exists_posetContainers_nat_sub_one {k : ℕ} {m : Fin (k + 1) → ℕ} {d : Fin k → ℕ}
    (hm0 : Fintype.card P ≤ m 0)
    (hm : ∀ r : Fin k, 1 ≤ m r.succ)
    (hd : ∀ r : Fin k, 1 ≤ d r)
    (hsuper : ∀ (r : Fin k) (S : Finset P),
      m r.succ < #S → #S * d r ≤ #(comparablePairs S)) :
    ∃ ℱ : Finset (Finset P),
      #ℱ ≤ ∏ r : Fin k,
        ∑ j ∈ Finset.range (m r.castSucc / (2 * d r + 1) + 1),
          (m r.castSucc).choose j ∧
      (∀ A ∈ ℱ, (#A : ℝ) ≤ (m (Fin.last k) : ℝ) +
        ∑ r : Fin k, ((m r.succ : ℝ) - 1) / (2 * (d r : ℝ) + 1)) ∧
      ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A := by
  obtain ⟨ℱ, hcard, hsize, hcov⟩ := exists_posetContainers_nat hm0 hd hsuper
  refine ⟨ℱ, hcard, fun A hA ↦ ?_, hcov⟩
  have hAm : (#A : ℝ) ≤ (m (Fin.last k) : ℝ) := by exact_mod_cast (hsize A hA).1
  have hsum_nonneg : (0 : ℝ) ≤ ∑ r : Fin k, ((m r.succ : ℝ) - 1) / (2 * (d r : ℝ) + 1) := by
    refine Finset.sum_nonneg fun r _ ↦ div_nonneg ?_ (by positivity)
    have hr : (1 : ℝ) ≤ (m r.succ : ℝ) := by exact_mod_cast hm r
    linarith
  exact hAm.trans (le_add_of_nonneg_right hsum_nonneg)

end IteratedContainers

section AntichainBounds

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Every bundled antichain `J : Order.Antichain P` of a finite poset is contained in at least one
member of any `Finset` container family covering finite antichains. -/
theorem exists_mem_containers_subset_of_antichain {ℱ : Finset (Finset P)}
    (hcov : ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A)
    (J : Antichain P) :
    ∃ A ∈ ℱ, (J : Set P) ⊆ (A : Set P) := by
  let _ : Fintype P := Fintype.ofFinite P
  classical
  let I : Finset P := (J : Set P).toFinset
  have hI : IsAntichain (· ≤ ·) (I : Set P) := by
    simpa [I] using J.isAntichain
  obtain ⟨A, hA, hIA⟩ := hcov I hI
  refine ⟨A, hA, fun x hx ↦ ?_⟩
  exact Finset.mem_coe.mpr (hIA (Set.mem_toFinset.mpr hx))

/-- Union-bound antichain count over a container family: `Nat.card (Order.Antichain P)` is at most
`∑ A ∈ ℱ, 2 ^ #A`. -/
theorem card_antichain_le_sum_pow_of_containers {ℱ : Finset (Finset P)}
    (hcov : ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A) :
    Nat.card (Antichain P) ≤ ∑ A ∈ ℱ, 2 ^ #A := by
  let _ : Fintype P := Fintype.ofFinite P
  classical
  let U : Finset (Finset P) := ℱ.biUnion Finset.powerset
  let f : Antichain P → ↥U := fun J ↦
    let I : Finset P := (J : Set P).toFinset
    have hI : IsAntichain (· ≤ ·) (I : Set P) := by simpa [I] using J.isAntichain
    have hmem : I ∈ U := by
      obtain ⟨A, hA, hIA⟩ := hcov I hI
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powerset.mpr hIA⟩
    ⟨I, hmem⟩
  have hinj : Function.Injective f := by
    intro J₁ J₂ hEq
    have hfin : (J₁ : Set P).toFinset = (J₂ : Set P).toFinset := congrArg Subtype.val hEq
    refine SetLike.coe_injective (Set.ext fun x ↦ ?_)
    rw [← Set.mem_toFinset, hfin, Set.mem_toFinset]
  calc Nat.card (Antichain P)
      ≤ Nat.card ↥U := Nat.card_le_card_of_injective f hinj
    _ = #U := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ A ∈ ℱ, #(A.powerset) := Finset.card_biUnion_le
    _ = ∑ A ∈ ℱ, 2 ^ #A := by simp [Finset.card_powerset]

/-- Uniform-size container union bound on the number of antichains of `P`: if every `A ∈ ℱ` has
cardinality at most `M`, then `Nat.card (Order.Antichain P) ≤ #ℱ * 2 ^ M`. -/
theorem card_antichain_le_of_containers {ℱ : Finset (Finset P)} {M : ℕ}
    (hcard : ∀ A ∈ ℱ, #A ≤ M)
    (hcov : ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A) :
    Nat.card (Antichain P) ≤ #ℱ * 2 ^ M := by
  calc Nat.card (Antichain P)
      ≤ ∑ A ∈ ℱ, 2 ^ #A := card_antichain_le_sum_pow_of_containers hcov
    _ ≤ ∑ _A ∈ ℱ, 2 ^ M :=
        Finset.sum_le_sum fun A hA ↦ Nat.pow_le_pow_right (by omega) (hcard A hA)
    _ = #ℱ * 2 ^ M := by simp

/-- Real-exponent container union bound on the number of antichains of `P`: if every `A ∈ ℱ`
satisfies `(#A : ℝ) ≤ m` and `ℱ` covers all antichains of `P`, then
`(Nat.card (Order.Antichain P) : ℝ) ≤ #ℱ * 2 ^ m`. -/
theorem card_antichain_le_rpow_of_containers {ℱ : Finset (Finset P)} {m : ℝ}
    (hcard : ∀ A ∈ ℱ, (#A : ℝ) ≤ m)
    (hcov : ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A) :
    (Nat.card (Antichain P) : ℝ) ≤ (#ℱ : ℝ) * (2 : ℝ) ^ m := by
  have hm : 0 ≤ m := by
    have hempty : IsAntichain (· ≤ ·) ((∅ : Finset P) : Set P) := by
      rw [Finset.coe_empty]
      exact IsAntichain.empty
    obtain ⟨A₀, hA₀, -⟩ := hcov ∅ hempty
    exact (Nat.cast_nonneg #A₀).trans (hcard A₀ hA₀)
  have hnat : Nat.card (Antichain P) ≤ #ℱ * 2 ^ ⌊m⌋₊ :=
    card_antichain_le_of_containers (fun A hA ↦ Nat.le_floor (hcard A hA)) hcov
  have hcast : (Nat.card (Antichain P) : ℝ) ≤ (#ℱ : ℝ) * (2 : ℝ) ^ (⌊m⌋₊ : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  exact hcast.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hm)) (Nat.cast_nonneg _))

end AntichainBounds

/-! ### Non-vacuity witnesses and sharpness of comparable-pair supersaturation -/

section Witnesses

/-- Concrete evaluation on the nontrivial four-element diamond poset `Bool × Bool`: `Finset.univ`
spans exactly `5` strict comparable pairs, witnessing `comparablePairs ≠ ∅` on a non-antichain. -/
theorem card_comparablePairs_univ_boolProdBool :
    #(comparablePairs (Finset.univ : Finset (Bool × Bool))) = 5 := by
  let _ : DecidableLT (Bool × Bool) :=
    fun a b ↦ decidable_of_iff (a ≤ b ∧ a ≠ b) lt_iff_le_and_ne.symm
  rw [comparablePairs_eq_filter]
  decide

/-- Concrete evaluation on `Bool × Bool`: the two-element off-diagonal antichain
`{(true, false), (false, true)}` spans `0` comparable pairs. -/
theorem comparablePairs_offDiag_boolProdBool :
    comparablePairs ({(true, false), (false, true)} : Finset (Bool × Bool)) = ∅ := by
  rw [comparablePairs_eq_empty_iff, Finset.coe_insert, Finset.coe_singleton]
  exact IsMaxAntichain.boolProdOffDiag.isAntichain

/-- Active integer-parameter witness for `Order.exists_posetContainers_nat` on the nontrivial
four-element chain `Fin 4`: with `m = ![4, 2]` and `d = ![1]`, there exists a container family of
at most `5` subsets of cardinality at most `2` covering all antichains of `Fin 4`. -/
theorem exists_posetContainers_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)),
      #ℱ ≤ 5 ∧ (∀ A ∈ ℱ, #A ≤ 2) ∧
        ∀ I : Finset (Fin 4), IsAntichain (· ≤ ·) (I : Set (Fin 4)) → ∃ A ∈ ℱ, I ⊆ A := by
  have hsuper : ∀ (r : Fin 1) (S : Finset (Fin 4)),
      (![4, 2] : Fin 2 → ℕ) r.succ < #S → #S * (![1] : Fin 1 → ℕ) r ≤ #(comparablePairs S) := by
    intro r S hS
    fin_cases r
    change 2 < #S at hS
    rw [card_comparablePairs_of_linearOrder]
    have hle : #S ≤ 4 := by simpa using Finset.card_le_univ S
    rcases show #S = 3 ∨ #S = 4 by omega with h3 | h4
    · rw [h3]; decide
    · rw [h4]; decide
  obtain ⟨ℱ, hcard, hsize, hcov⟩ := exists_posetContainers_nat (P := Fin 4)
    (m := ![4, 2]) (d := ![1]) (by simp) (fun r ↦ by fin_cases r; decide) hsuper
  refine ⟨ℱ, ?_, fun A hA ↦ (hsize A hA).1, hcov⟩
  have hbound : (∏ r : Fin 1,
      ∑ j ∈ Finset.range ((![4, 2] : Fin 2 → ℕ) r.castSucc /
        (2 * (![1] : Fin 1 → ℕ) r + 1) + 1),
        ((![4, 2] : Fin 2 → ℕ) r.castSucc).choose j) = 5 := by decide
  exact hcard.trans_eq hbound

/-- Sharpness obstruction on discrete finite posets: if `Finset.univ` has zero strict comparable
pairs, then no family of containers of cardinality at most `M < Fintype.card P` can cover all
antichains of `P`. -/
theorem not_exists_containers_of_comparablePairs_univ_eq_empty {P : Type*} [PartialOrder P]
    [Fintype P] (hdisc : comparablePairs (Finset.univ : Finset P) = ∅) {M : ℕ}
    (hM : M < Fintype.card P) :
    ¬ ∃ ℱ : Finset (Finset P),
        (∀ A ∈ ℱ, #A ≤ M) ∧
        ∀ I : Finset P, IsAntichain (· ≤ ·) (I : Set P) → ∃ A ∈ ℱ, I ⊆ A := by
  rintro ⟨ℱ, hcard, hcov⟩
  have huniv_anti : IsAntichain (· ≤ ·) ((Finset.univ : Finset P) : Set P) :=
    comparablePairs_eq_empty_iff.mp hdisc
  obtain ⟨A, hA, hunivA⟩ := hcov Finset.univ huniv_anti
  have hle : Fintype.card P ≤ #A := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card hunivA
  exact absurd (hle.trans (hcard A hA)) (not_le.mpr hM)

/-- Three-element type `{e0, e1, e2}` equipped with the discrete partial order `x ≤ y ↔ x = y`,
providing a nontrivial poset in which every subset has zero comparable pairs. -/
inductive DiscreteThree : Type
  | /-- First incomparable element. -/ e0 : DiscreteThree
  | /-- Second incomparable element. -/ e1 : DiscreteThree
  | /-- Third incomparable element. -/ e2 : DiscreteThree
  deriving DecidableEq

namespace DiscreteThree

/-- `Order.DiscreteThree` is nontrivial. -/
instance instNontrivial : Nontrivial DiscreteThree := ⟨⟨.e0, .e1, by decide⟩⟩

/-- Explicit three-element `Fintype` structure on `Order.DiscreteThree`. -/
instance instFintype : Fintype DiscreteThree where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> simp

/-- Discrete partial order `x ≤ y ↔ x = y` on `Order.DiscreteThree`. -/
instance instPartialOrder : PartialOrder DiscreteThree where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ _ := h₁

/-- Ordering in `Order.DiscreteThree` coincides with equality. -/
@[simp, grind =] lemma le_iff {x y : DiscreteThree} : x ≤ y ↔ x = y := Iff.rfl

/-- Cardinality of `Order.DiscreteThree`. -/
@[simp] lemma card_eq : Fintype.card DiscreteThree = 3 := rfl

end DiscreteThree

/-- Every subset of `Order.DiscreteThree` spans `0` strict comparable pairs. -/
@[simp]
theorem comparablePairs_discreteThree (S : Finset DiscreteThree) : comparablePairs S = ∅ := by
  ext ⟨x, y⟩; simp [lt_iff_le_and_ne]

/-- Hypothesis-sharpness counterexample on `Order.DiscreteThree`: without comparable-pair
supersaturation, no family of containers of cardinality at most `2` can cover all antichains of the
three-element discrete poset `Order.DiscreteThree`. -/
theorem not_exists_containers_discreteThree :
    ¬ ∃ ℱ : Finset (Finset DiscreteThree),
        (∀ A ∈ ℱ, #A ≤ 2) ∧
        ∀ I : Finset DiscreteThree,
          IsAntichain (· ≤ ·) (I : Set DiscreteThree) → ∃ A ∈ ℱ, I ⊆ A :=
  not_exists_containers_of_comparablePairs_univ_eq_empty (comparablePairs_discreteThree _)
    (by decide)

end Witnesses

end Order
