module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Minimal

import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Finite Greedoids: Axioms, Accessibility, Augmentation, Bases, and Matroid Bridges

This module develops the foundations of finite greedoids on a ground `Finset α` following
Korte–Lovász–Schrader (1991) and Szeszlér (2021), modeled directly as a predicate
`PaperLib.Greedoid.IsGreedoid` on `Set (Finset α)` without synthetic wrapper structures.

A family `ℱ : Set (Finset α)` on a finite ground set `E : Finset α` is a *greedoid*
(`PaperLib.Greedoid.IsGreedoid E ℱ`) when every feasible set is contained in `E`, the empty set
belongs to `ℱ`, and `ℱ` satisfies the single-element augmentation axiom: whenever `X, Y ∈ ℱ`
satisfy `#X < #Y`, there exists `y ∈ Y \ X` such that `insert y X ∈ ℱ`. From these axioms alone,
we derive:

1. **Accessibility and feasible chains**: every feasible set `X ∈ ℱ` admits a strictly increasing
   chain `∅ = X₀ ⊂ X₁ ⊂ ⋯ ⊂ X_k = X` of feasible sets (`PaperLib.Greedoid.IsGreedoid.exists_chain`),
   and every nonempty feasible set `X ∈ ℱ` contains an element `x ∈ X` with `X.erase x ∈ ℱ`
   (`PaperLib.Greedoid.IsGreedoid.exists_erase_mem`).
2. **Iterative augmentation and slice augmentation**: any `X, Y ∈ ℱ` with `#X ≤ #Y` extend to
   `Z ∈ ℱ` with `X ⊆ Z ⊆ X ∪ Y` and `#Z = #Y`
   (`PaperLib.Greedoid.IsGreedoid.exists_superset_card_eq_of_le`).
   Moreover, if `S : Finset α` is disjoint from `X`, every `Z' ∈ ℱ` satisfies `#(Z' \ S) ≤ #X`,
   and `#X + #(Y ∩ S) ≤ #Y`, then `X ∪ (Y ∩ S)` is itself feasible of cardinality `#Y`
   (`PaperLib.Greedoid.IsGreedoid.exists_superset_card_eq_inter_eq_of_le` and
   `PaperLib.Greedoid.IsGreedoid.union_inter_mem_of_card_sdiff_le`).
3. **Bases and equicardinality**: a feasible set `B` has maximum cardinality in `ℱ`
   (`PaperLib.Greedoid.IsGreedoidBase ℱ B`) if and only if `B` is inclusion-maximal in `ℱ`
   (`PaperLib.Greedoid.IsGreedoid.isBase_iff_maximal`). Every greedoid has a base, all bases have
   the same cardinality, and every feasible set extends to a base.
4. **Matroid bridge**: the finite independent sets of any finite `Matroid α` form a greedoid
   (`PaperLib.Matroid.isGreedoid_finset_indep`), and a family `ℱ` is a hereditary greedoid on `E`
   if and only if it is the collection of finite independent sets of a finite `Matroid α` with
   ground set `(E : Set α)` (`PaperLib.Greedoid.isGreedoid_and_hereditary_iff_exists_matroid`).
5. **Non-vacuity and separation witnesses**: explicit witnesses on `Fin 2` show that greedoids
   strictly generalize matroids (`PaperLib.Greedoid.chainGreedoidFin2` is a non-hereditary
   greedoid) and that `IsGreedoid` is non-tautological (`PaperLib.Greedoid.nonGreedoidFin2`
   contains `∅` yet fails augmentation).

## Main declarations

- `PaperLib.Greedoid.IsGreedoid`, `PaperLib.Greedoid.isGreedoid_def`,
  `PaperLib.Greedoid.isGreedoid_iff`, `PaperLib.Greedoid.IsGreedoid.subset_ground`,
  `PaperLib.Greedoid.IsGreedoid.empty_mem`, `PaperLib.Greedoid.IsGreedoid.augment`: greedoid
  predicate and basic API.
- `PaperLib.Greedoid.IsGreedoid.exists_superset_card_eq_of_le`,
  `PaperLib.Greedoid.IsGreedoid.exists_chain`,
  `PaperLib.Greedoid.IsGreedoid.exists_erase_mem`: iterative augmentation, feasible chains, and
  accessibility.
- `PaperLib.Greedoid.IsGreedoid.exists_superset_card_eq_inter_eq_of_le`,
  `PaperLib.Greedoid.IsGreedoid.union_inter_mem_of_card_sdiff_le`: slice augmentation with a
  complement capacity bound.
- `PaperLib.Greedoid.IsGreedoidBase`, `PaperLib.Greedoid.isGreedoidBase_def`,
  `PaperLib.Greedoid.isGreedoidBase_iff`, `PaperLib.Greedoid.IsGreedoid.isBase_iff_maximal`,
  `PaperLib.Greedoid.IsGreedoid.exists_superset_isBase`,
  `PaperLib.Greedoid.IsGreedoid.exists_isBase`,
  `PaperLib.Greedoid.IsGreedoid.card_eq_of_isBase`: greedoid bases, equivalence with
  inclusion-maximality, extension, existence, and equicardinality.
- `PaperLib.Matroid.isGreedoid_finset_indep`, `PaperLib.Matroid.isGreedoid_finset_indep_of_finite`,
  `PaperLib.Greedoid.IsGreedoid.toMatroid`,
  `PaperLib.Greedoid.isGreedoid_iff_matroid_of_hereditary`,
  `PaperLib.Greedoid.isGreedoid_and_hereditary_iff_exists_matroid`: bridges between finite matroids
  and hereditary greedoids.
- `PaperLib.Greedoid.chainGreedoidFin2`, `PaperLib.Greedoid.isGreedoid_chainGreedoidFin2`,
  `PaperLib.Greedoid.not_hereditary_chainGreedoidFin2`, `PaperLib.Greedoid.nonGreedoidFin2`,
  `PaperLib.Greedoid.not_isGreedoid_nonGreedoidFin2`: non-vacuity, strict generalization of
  matroids, and non-tautology witnesses on `Fin 2`.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

variable {α β : Type*}

namespace Greedoid

/-! ### Definition and Basic API -/

section Basic

/-- A family `ℱ : Set (Finset α)` of finite subsets of a ground set `E : Finset α` is a
*greedoid* if every member of `ℱ` is contained in `E`, `∅ ∈ ℱ`, and whenever `X, Y ∈ ℱ` satisfy
`#X < #Y`, there exists `y ∈ Y \ X` such that `insert y X ∈ ℱ`. -/
@[expose]
def IsGreedoid [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) : Prop :=
  (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
    ∅ ∈ ℱ ∧
    ∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X.card < Y.card →
      ∃ y ∈ Y \ X, insert y X ∈ ℱ

/-- Definitional equality for `PaperLib.Greedoid.IsGreedoid`. -/
theorem isGreedoid_def [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsGreedoid E ℱ =
      ((∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        ∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X.card < Y.card →
          ∃ y ∈ Y \ X, insert y X ∈ ℱ) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsGreedoid`. -/
@[grind =]
theorem isGreedoid_iff [DecidableEq α] (E : Finset α) (ℱ : Set (Finset α)) :
    IsGreedoid E ℱ ↔
      (∀ ⦃X : Finset α⦄, X ∈ ℱ → X ⊆ E) ∧
        ∅ ∈ ℱ ∧
        ∀ ⦃X Y : Finset α⦄, X ∈ ℱ → Y ∈ ℱ → X.card < Y.card →
          ∃ y ∈ Y \ X, insert y X ∈ ℱ :=
  Iff.rfl

/-- Every feasible set of a greedoid is a subset of the ground set. -/
theorem IsGreedoid.subset_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X ⊆ E :=
  hG.1 hX

/-- The empty set is feasible in every greedoid. -/
theorem IsGreedoid.empty_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) : ∅ ∈ ℱ :=
  hG.2.1

/-- Single-element augmentation in a greedoid: if `X, Y ∈ ℱ` and `#X < #Y`, then there exists
`y ∈ Y \ X` such that `insert y X ∈ ℱ`. -/
theorem IsGreedoid.augment [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ)
    (hcard : X.card < Y.card) : ∃ y ∈ Y \ X, insert y X ∈ ℱ :=
  hG.2.2 hX hY hcard

/-- Every feasible set of a greedoid on `E` has cardinality at most `#E`. -/
theorem IsGreedoid.card_le_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) : X.card ≤ E.card :=
  Finset.card_le_card (hG.subset_ground hX)

/-- Enlarging the ground set preserves the greedoid property. -/
theorem IsGreedoid.mono_ground [DecidableEq α] {E E' : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hEE' : E ⊆ E') : IsGreedoid E' ℱ :=
  ⟨fun _ hX ↦ (hG.subset_ground hX).trans hEE', hG.empty_mem, fun _ _ ↦ hG.augment⟩

/-- Transport of a greedoid along an equivalence `e : α ≃ β`. -/
theorem IsGreedoid.map_equiv [DecidableEq α] [DecidableEq β] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (e : α ≃ β) :
    IsGreedoid (E.map e.toEmbedding) ((fun X : Finset α ↦ X.map e.toEmbedding) '' ℱ) := by
  refine ⟨?_, ⟨∅, hG.empty_mem, Finset.map_empty _⟩, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact Finset.map_subset_map.mpr (hG.subset_ground hX)
  · rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ hcard
    rw [Finset.card_map, Finset.card_map] at hcard
    obtain ⟨y, hy, hins⟩ := hG.augment hX hY hcard
    rw [Finset.mem_sdiff] at hy
    refine ⟨e y, Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem _ hy.1, ?_⟩,
      ⟨insert y X, hins, Finset.map_insert _ _ _⟩⟩
    intro hmem
    rw [Finset.mem_map_equiv] at hmem
    exact hy.2 (by simpa using hmem)

end Basic

/-! ### Iterative Augmentation, Feasible Chains, and Accessibility -/

section Augmentation

private lemma exists_superset_card_eq_aux [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) :
    ∀ (d : ℕ) {X Y : Finset α}, X ∈ ℱ → Y ∈ ℱ → Y.card - X.card = d → X.card ≤ Y.card →
      ∃ Z ∈ ℱ, X ⊆ Z ∧ Z ⊆ X ∪ Y ∧ Z.card = Y.card
  | 0, X, Y, hX, _, hdiff, hle => by
      have hcard : X.card = Y.card := by omega
      exact ⟨X, hX, Finset.Subset.rfl, Finset.subset_union_left, hcard⟩
  | d + 1, X, Y, hX, hY, hdiff, hle => by
      have hlt : X.card < Y.card := by omega
      obtain ⟨y, hy, hins⟩ := hG.augment hX hY hlt
      rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyX⟩
      have hcard_ins : (insert y X).card = X.card + 1 := Finset.card_insert_of_notMem hyX
      have hle' : (insert y X).card ≤ Y.card := by omega
      have hdiff' : Y.card - (insert y X).card = d := by omega
      obtain ⟨Z, hZ, hXZ, hZsub, hZcard⟩ :=
        exists_superset_card_eq_aux hG d hins hY hdiff' hle'
      refine ⟨Z, hZ, (Finset.subset_insert y X).trans hXZ, ?_, hZcard⟩
      refine hZsub.trans ?_
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_insert.mp hz with rfl | hzX
        · exact Finset.mem_union_right _ hyY
        · exact Finset.mem_union_left _ hzX
      · exact Finset.mem_union_right _ hz

/-- **Iterative Augmentation in a Greedoid**: If `X, Y ∈ ℱ` satisfy `#X ≤ #Y`, then there exists
`Z ∈ ℱ` with `X ⊆ Z ⊆ X ∪ Y` and `#Z = #Y`. -/
theorem IsGreedoid.exists_superset_card_eq_of_le [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ)
    (hle : X.card ≤ Y.card) : ∃ Z ∈ ℱ, X ⊆ Z ∧ Z ⊆ X ∪ Y ∧ Z.card = Y.card :=
  exists_superset_card_eq_aux hG (Y.card - X.card) hX hY rfl hle

private lemma exists_chain_aux [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) :
    ∀ (k : ℕ) {X Y : Finset α}, X ∈ ℱ → Y ∈ ℱ → X ⊆ Y → Y.card - X.card = k →
      ∃ c : Fin (k + 1) → Finset α,
        c 0 = X ∧
        c (Fin.last k) = Y ∧
        (∀ i : Fin (k + 1), c i ∈ ℱ) ∧
        (∀ i : Fin (k + 1), (c i).card = X.card + i.val) ∧
        ∀ i : Fin k, ∃ y ∈ Y \ c i.castSucc, c i.succ = insert y (c i.castSucc)
  | 0, X, Y, hX, _, hXY, hdiff => by
      have hcard : Y.card ≤ X.card := by omega
      have hEq : X = Y := Finset.eq_of_subset_of_card_le hXY hcard
      refine ⟨fun _ ↦ X, rfl, hEq, fun _ ↦ hX, ?_, fun i ↦ Fin.elim0 i⟩
      intro i
      simp
  | k + 1, X, Y, hX, hY, hXY, hdiff => by
      have hlt : X.card < Y.card := by
        have hle := Finset.card_le_card hXY
        omega
      obtain ⟨y, hy, hins⟩ := hG.augment hX hY hlt
      rcases Finset.mem_sdiff.mp hy with ⟨hyY, hyX⟩
      have hsub : insert y X ⊆ Y := Finset.insert_subset hyY hXY
      have hcard_ins : (insert y X).card = X.card + 1 := Finset.card_insert_of_notMem hyX
      have hdiff' : Y.card - (insert y X).card = k := by omega
      obtain ⟨c', hc'0, hc'last, hc'mem, hc'card, hc'step⟩ :=
        exists_chain_aux hG k hins hY hsub hdiff'
      let c : Fin (k + 2) → Finset α := Fin.cons X c'
      refine ⟨c, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [c] using hc'last
      · intro i
        refine Fin.cases hX hc'mem i
      · intro i
        refine Fin.cases (by simp [c]) (fun j ↦ ?_) i
        simpa [c, hcard_ins, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc'card j
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · refine ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyX⟩, ?_⟩
          simpa [c] using hc'0
        · simpa [c] using hc'step j

/-- **Existence of Feasible Chains**: Every feasible set `X ∈ ℱ` of a greedoid is reached from `∅`
by a chain `c : Fin (X.card + 1) → Finset α` of feasible sets increasing by one element of `X` at
each step. -/
theorem IsGreedoid.exists_chain [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) :
    ∃ c : Fin (X.card + 1) → Finset α,
      c 0 = ∅ ∧
      c (Fin.last X.card) = X ∧
      (∀ i : Fin (X.card + 1), c i ∈ ℱ) ∧
      (∀ i : Fin (X.card + 1), (c i).card = i.val) ∧
      ∀ i : Fin X.card, ∃ x ∈ X \ c i.castSucc, c i.succ = insert x (c i.castSucc) := by
  obtain ⟨c, hc0, hclast, hcmem, hccard, hcstep⟩ :=
    exists_chain_aux hG X.card hG.empty_mem hX (Finset.empty_subset X) (by simp)
  refine ⟨c, hc0, hclast, hcmem, fun i ↦ by simpa using hccard i, hcstep⟩

/-- **Accessibility**: Every nonempty feasible set `X ∈ ℱ` in a greedoid contains an element
`x ∈ X` such that `X.erase x ∈ ℱ`. -/
theorem IsGreedoid.exists_erase_mem [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) (hne : X.Nonempty) :
    ∃ x ∈ X, X.erase x ∈ ℱ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  obtain ⟨c, _, hclast, hcmem, _, hcstep⟩ := hG.exists_chain hX
  let i : Fin X.card := ⟨k, by omega⟩
  obtain ⟨x, hx, hstep⟩ := hcstep i
  rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxc⟩
  have hsucc_eq : i.succ = Fin.last X.card := by
    ext
    simp [i, hk]
  have hX_eq : X = insert x (c i.castSucc) :=
    hclast.symm.trans ((congrArg c hsucc_eq.symm).trans hstep)
  refine ⟨x, hxX, ?_⟩
  have herase : X.erase x = c i.castSucc :=
    (congrArg (fun s : Finset α ↦ s.erase x) hX_eq).trans (Finset.erase_insert hxc)
  rw [herase]
  exact hcmem i.castSucc

/-- **Slice Augmentation in a Greedoid**: Given a slice `S : Finset α` and `X, Y ∈ ℱ` such that
`X` is disjoint from `S`, every `Z' ∈ ℱ` satisfies `#(Z' \ S) ≤ #X`, and `#X + #(Y ∩ S) ≤ #Y`,
there exists `Z ∈ ℱ` with `#Z = #Y` and `Z = X ∪ (Y ∩ S)`. -/
theorem IsGreedoid.exists_superset_card_eq_inter_eq_of_le [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ)
    (S : Finset α) (hdisj : Disjoint X S) (hcap : ∀ Z' ∈ ℱ, (Z' \ S).card ≤ X.card)
    (hcard : X.card + (Y ∩ S).card ≤ Y.card) :
    ∃ Z ∈ ℱ, Z.card = Y.card ∧ Z = X ∪ (Y ∩ S) := by
  have hXY_card : X.card ≤ Y.card := le_trans (Nat.le_add_right _ _) hcard
  obtain ⟨Z, hZ, hXZ, hZsub, hZcard⟩ := hG.exists_superset_card_eq_of_le hX hY hXY_card
  have hX_sub_sdiff : X ⊆ Z \ S := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hXZ hx, Finset.disjoint_left.mp hdisj hx⟩
  have hZsdiff_eq : Z \ S = X :=
    (Finset.eq_of_subset_of_card_le hX_sub_sdiff (hcap Z hZ)).symm
  have hZinter_sub : Z ∩ S ⊆ Y ∩ S := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzZ, hzS⟩
    rcases Finset.mem_union.mp (hZsub hzZ) with hzX | hzY
    · exact (Finset.disjoint_left.mp hdisj hzX hzS).elim
    · exact Finset.mem_inter.mpr ⟨hzY, hzS⟩
  have hsplit : (Z \ S).card + (Z ∩ S).card = Z.card := Finset.card_sdiff_add_card_inter Z S
  have hZinter_card : (Y ∩ S).card ≤ (Z ∩ S).card := by
    rw [hZsdiff_eq, hZcard] at hsplit
    omega
  have hZinter_eq : Z ∩ S = Y ∩ S := Finset.eq_of_subset_of_card_le hZinter_sub hZinter_card
  have hZ_eq : Z = X ∪ (Y ∩ S) := by
    rw [← hZsdiff_eq, ← hZinter_eq, Finset.sdiff_union_inter]
  exact ⟨Z, hZ, hZcard, hZ_eq⟩

/-- **Slice Union Membership**: Under the hypotheses of
`IsGreedoid.exists_superset_card_eq_inter_eq_of_le`, `X ∪ (Y ∩ S)` belongs to `ℱ` and has
cardinality `#Y`. -/
theorem IsGreedoid.union_inter_mem_of_card_sdiff_le [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {X Y : Finset α} (hX : X ∈ ℱ) (hY : Y ∈ ℱ)
    (S : Finset α) (hdisj : Disjoint X S) (hcap : ∀ Z' ∈ ℱ, (Z' \ S).card ≤ X.card)
    (hcard : X.card + (Y ∩ S).card ≤ Y.card) :
    X ∪ (Y ∩ S) ∈ ℱ ∧ (X ∪ (Y ∩ S)).card = Y.card := by
  obtain ⟨Z, hZ, hZcard, rfl⟩ :=
    hG.exists_superset_card_eq_inter_eq_of_le hX hY S hdisj hcap hcard
  exact ⟨hZ, hZcard⟩

end Augmentation

/-! ### Bases and Inclusion-Maximality -/

section Bases

/-- A finite set `B` is a *base* of a set family `ℱ : Set (Finset α)` if `B ∈ ℱ` and `B` has
maximum cardinality among all members of `ℱ`. -/
@[expose]
def IsGreedoidBase (ℱ : Set (Finset α)) (B : Finset α) : Prop :=
  B ∈ ℱ ∧ ∀ X ∈ ℱ, X.card ≤ B.card

/-- Definitional equality for `PaperLib.Greedoid.IsGreedoidBase`. -/
theorem isGreedoidBase_def (ℱ : Set (Finset α)) (B : Finset α) :
    IsGreedoidBase ℱ B = (B ∈ ℱ ∧ ∀ X ∈ ℱ, X.card ≤ B.card) :=
  rfl

/-- Logical characterization of `PaperLib.Greedoid.IsGreedoidBase`. -/
@[grind =]
theorem isGreedoidBase_iff (ℱ : Set (Finset α)) (B : Finset α) :
    IsGreedoidBase ℱ B ↔ B ∈ ℱ ∧ ∀ X ∈ ℱ, X.card ≤ B.card :=
  Iff.rfl

/-- Every base belongs to `ℱ`. -/
theorem IsGreedoidBase.mem {ℱ : Set (Finset α)} {B : Finset α} (hB : IsGreedoidBase ℱ B) :
    B ∈ ℱ :=
  hB.1

/-- Every feasible set has cardinality at most that of any base. -/
theorem IsGreedoidBase.card_le {ℱ : Set (Finset α)} {B X : Finset α} (hB : IsGreedoidBase ℱ B)
    (hX : X ∈ ℱ) : X.card ≤ B.card :=
  hB.2 X hX

/-- All bases of `ℱ` have the same cardinality. -/
theorem IsGreedoidBase.card_eq {ℱ : Set (Finset α)} {B₁ B₂ : Finset α}
    (hB₁ : IsGreedoidBase ℱ B₁) (hB₂ : IsGreedoidBase ℱ B₂) : B₁.card = B₂.card :=
  le_antisymm (hB₂.card_le hB₁.mem) (hB₁.card_le hB₂.mem)

/-- In a greedoid, maximum-cardinality feasible sets coincide with inclusion-maximal feasible
sets. -/
theorem IsGreedoid.isBase_iff_maximal [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} (hG : IsGreedoid E ℱ) {B : Finset α} :
    IsGreedoidBase ℱ B ↔ Maximal (· ∈ ℱ) B := by
  constructor
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, fun X hX hBX ↦ ?_⟩
    exact (Finset.eq_of_subset_of_card_le hBX (hmax X hX)).symm.subset
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, fun X hX ↦ by_contra fun hlt ↦ ?_⟩
    have hlt' : B.card < X.card := Nat.lt_of_not_ge hlt
    obtain ⟨y, hy, hins⟩ := hG.augment hB hX hlt'
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    exact hyB (hmax hins (Finset.subset_insert y B) (Finset.mem_insert_self y B))

/-- Every feasible set of a finite greedoid extends to a base. -/
theorem IsGreedoid.exists_superset_isBase [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {X : Finset α} (hX : X ∈ ℱ) :
    ∃ B, X ⊆ B ∧ IsGreedoidBase ℱ B := by
  classical
  let candidates : Finset (Finset α) := E.powerset.filter fun Y ↦ Y ∈ ℱ ∧ X ⊆ Y
  have hXmem : X ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG.subset_ground hX), hX, Finset.Subset.rfl⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image candidates Finset.card ⟨X, hXmem⟩
  rcases Finset.mem_filter.mp hBmem with ⟨_, hB, hXB⟩
  refine ⟨B, hXB, (hG.isBase_iff_maximal).mpr ⟨hB, fun Y hY hBY ↦ ?_⟩⟩
  have hYmem : Y ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hG.subset_ground hY), hY, hXB.trans hBY⟩
  exact (Finset.eq_of_subset_of_card_le hBY (hBmax Y hYmem)).symm.subset

/-- Every finite greedoid admits at least one base. -/
theorem IsGreedoid.exists_isBase [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) : ∃ B, IsGreedoidBase ℱ B := by
  obtain ⟨B, -, hB⟩ := hG.exists_superset_isBase hG.empty_mem
  exact ⟨B, hB⟩

/-- All inclusion-maximal feasible sets of a greedoid have the same cardinality. -/
theorem IsGreedoid.card_eq_of_isBase [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) {B₁ B₂ : Finset α} (hB₁ : Maximal (· ∈ ℱ) B₁)
    (hB₂ : Maximal (· ∈ ℱ) B₂) : B₁.card = B₂.card :=
  ((hG.isBase_iff_maximal).mpr hB₁).card_eq ((hG.isBase_iff_maximal).mpr hB₂)

end Bases

/-! ### Bridge to Mathlib `Matroid` -/

end Greedoid

namespace Matroid

/-- The finite independent sets of a `Matroid α` whose ground set equals `(E : Set α)` form a
greedoid on `E`. -/
theorem isGreedoid_finset_indep [DecidableEq α] (M : _root_.Matroid α) (E : Finset α)
    (hE : M.E = (E : Set α)) :
    Greedoid.IsGreedoid E {S : Finset α | M.Indep (S : Set α)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    have hsub : (X : Set α) ⊆ (E : Set α) := hE ▸ hX.subset_ground
    exact Finset.coe_subset.mp hsub
  · change M.Indep (↑(∅ : Finset α) : Set α)
    simp
  · intro X Y hX hY hcard
    have hecard : (X : Set α).encard < (Y : Set α).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_lt.mpr hcard
    obtain ⟨y, ⟨hyY, hyX⟩, hins⟩ := hX.exists_insert_of_encard_lt hY hecard
    refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hyY, fun h ↦ hyX (Finset.mem_coe.mpr h)⟩, ?_⟩
    change M.Indep (↑(insert y X) : Set α)
    simpa [Finset.coe_insert] using hins

/-- Specialization of `PaperLib.Matroid.isGreedoid_finset_indep` to any `[M.Finite]` matroid with
ground set `M.ground_finite.toFinset`. -/
theorem isGreedoid_finset_indep_of_finite [DecidableEq α] (M : _root_.Matroid α)
    [M.Finite] :
    Greedoid.IsGreedoid M.ground_finite.toFinset {S : Finset α | M.Indep (S : Set α)} :=
  isGreedoid_finset_indep M M.ground_finite.toFinset (by simp)

end Matroid

namespace Greedoid

section MatroidBridge

/-- Every hereditary greedoid `(E, ℱ)` determines a finite `Matroid α` with ground set
`(E : Set α)` whose finite independent sets are precisely the members of `ℱ`. -/
@[expose]
def IsGreedoid.toMatroid [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    _root_.Matroid α :=
  (_root_.IndepMatroid.ofFinset (E := (E : Set α)) (Indep := fun I ↦ I ∈ ℱ)
    (indep_empty := hG.empty_mem)
    (indep_subset := fun _ _ hJ hIJ ↦ hhered hIJ hJ)
    (indep_aug := fun _ _ hI hJ hcard ↦ by
      obtain ⟨e, he, hins⟩ := hG.augment hI hJ hcard
      rcases Finset.mem_sdiff.mp he with ⟨heJ, heI⟩
      exact ⟨e, heJ, heI, hins⟩)
    (subset_ground := fun _ hI ↦ Finset.coe_subset.mpr (hG.subset_ground hI))).matroid

/-- The ground set of `hG.toMatroid hhered` is `(E : Set α)`. -/
@[simp]
theorem IsGreedoid.toMatroid_ground [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    (hG.toMatroid hhered).E = (E : Set α) :=
  rfl

/-- A `Finset α` is independent in `hG.toMatroid hhered` if and only if it belongs to `ℱ`. -/
@[simp]
theorem IsGreedoid.toMatroid_indep_coe_iff [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ)
    (I : Finset α) :
    (hG.toMatroid hhered).Indep (I : Set α) ↔ I ∈ ℱ := by
  simp [IsGreedoid.toMatroid]

/-- The matroid `hG.toMatroid hhered` is finite. -/
instance IsGreedoid.instFiniteToMatroid [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    (hG.toMatroid hhered).Finite :=
  ⟨E.finite_toSet⟩

/-- A `Finset α` is a base of `hG.toMatroid hhered` if and only if it is a greedoid base of `ℱ`. -/
theorem IsGreedoid.toMatroid_isBase_coe_iff [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hG : IsGreedoid E ℱ) (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ)
    (B : Finset α) :
    (hG.toMatroid hhered).IsBase (B : Set α) ↔ IsGreedoidBase ℱ B := by
  rw [hG.isBase_iff_maximal, _root_.Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hBind, hmax⟩
    refine ⟨(hG.toMatroid_indep_coe_iff hhered B).mp hBind, fun X hX hBX ↦ ?_⟩
    exact Finset.coe_subset.mp
      (hmax ((hG.toMatroid_indep_coe_iff hhered X).mpr hX) (Finset.coe_subset.mpr hBX))
  · rintro ⟨hB, hmax⟩
    refine ⟨(hG.toMatroid_indep_coe_iff hhered B).mpr hB, fun X hX hBX ↦ ?_⟩
    have hXfin : X.Finite := E.finite_toSet.subset hX.subset_ground
    let Xf : Finset α := hXfin.toFinset
    have hXf_coe : (Xf : Set α) = X := hXfin.coe_toFinset
    have hXf_mem : Xf ∈ ℱ :=
      (hG.toMatroid_indep_coe_iff hhered Xf).mp (hXf_coe.symm ▸ hX)
    have hBXf : B ⊆ Xf := Finset.coe_subset.mp (hXf_coe.symm ▸ hBX)
    have hXfB : Xf ⊆ B := hmax hXf_mem hBXf
    exact hXf_coe ▸ Finset.coe_subset.mpr hXfB

/-- A hereditary family `ℱ` on `E` is a greedoid if and only if `ℱ` is the collection of finite
independent sets of a finite `Matroid α` with ground set `(E : Set α)`. -/
theorem isGreedoid_iff_matroid_of_hereditary [DecidableEq α] {E : Finset α} {ℱ : Set (Finset α)}
    (hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) :
    IsGreedoid E ℱ ↔
      ∃ M : _root_.Matroid α, M.E = (E : Set α) ∧ ∀ S : Finset α, S ∈ ℱ ↔ M.Indep (S : Set α) := by
  constructor
  · intro hG
    exact ⟨hG.toMatroid hhered, rfl, fun S ↦ (hG.toMatroid_indep_coe_iff hhered S).symm⟩
  · rintro ⟨M, hE, hM⟩
    have hEq : ℱ = {S : Finset α | M.Indep (S : Set α)} := Set.ext hM
    rw [hEq]
    exact PaperLib.Matroid.isGreedoid_finset_indep M E hE

/-- Unconditional characterization of hereditary greedoids as finite matroids: a family `ℱ` on `E`
is both a greedoid and hereditary if and only if it is the collection of finite independent sets
of a finite `Matroid α` with ground set `(E : Set α)`. -/
theorem isGreedoid_and_hereditary_iff_exists_matroid [DecidableEq α] {E : Finset α}
    {ℱ : Set (Finset α)} :
    (IsGreedoid E ℱ ∧ ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ) ↔
      ∃ M : _root_.Matroid α, M.E = (E : Set α) ∧ ∀ S : Finset α, S ∈ ℱ ↔ M.Indep (S : Set α) := by
  constructor
  · rintro ⟨hG, hhered⟩
    exact (isGreedoid_iff_matroid_of_hereditary hhered).mp hG
  · rintro ⟨M, hE, hM⟩
    have hhered : ∀ ⦃A B : Finset α⦄, A ⊆ B → B ∈ ℱ → A ∈ ℱ := fun A B hAB hB ↦
      (hM A).mpr (((hM B).mp hB).subset (Finset.coe_subset.mpr hAB))
    exact ⟨(isGreedoid_iff_matroid_of_hereditary hhered).mpr ⟨M, hE, hM⟩, hhered⟩

end MatroidBridge

/-! ### Non-Vacuity, Strict Separation from Matroids, and Non-Tautology Witnesses -/

section Witnesses

/-- The ordered chain family `{∅, {0}, {0, 1}}` on `Fin 2`, witnessing a genuine greedoid that is
not hereditary (hence not a matroid). -/
@[expose]
def chainGreedoidFin2 : Set (Finset (Fin 2)) :=
  {∅, ({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))}

/-- Definitional equality for `PaperLib.Greedoid.chainGreedoidFin2`. -/
theorem chainGreedoidFin2_def :
    chainGreedoidFin2 = {∅, ({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.chainGreedoidFin2`. -/
@[simp, grind =]
theorem mem_chainGreedoidFin2_iff (X : Finset (Fin 2)) :
    X ∈ chainGreedoidFin2 ↔ X = ∅ ∨ X = {0} ∨ X = {0, 1} :=
  Iff.rfl

/-- `chainGreedoidFin2` is a greedoid on `Finset.univ : Finset (Fin 2)`. -/
theorem isGreedoid_chainGreedoidFin2 :
    IsGreedoid (Finset.univ : Finset (Fin 2)) chainGreedoidFin2 := by
  refine ⟨fun X _ ↦ Finset.subset_univ X, Or.inl rfl, ?_⟩
  intro X Y hX hY hcard
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  · simp at hcard
  · exact ⟨0, by decide, Or.inr (Or.inl rfl)⟩
  · exact ⟨0, by decide, Or.inr (Or.inl rfl)⟩
  · simp at hcard
  · simp at hcard
  · exact ⟨1, by decide, Or.inr (Or.inr (by decide))⟩
  · simp at hcard
  · simp at hcard
  · simp at hcard

/-- `chainGreedoidFin2` is not hereditary: `{1} ⊆ {0, 1} ∈ chainGreedoidFin2`, yet
`{1} ∉ chainGreedoidFin2`. Thus greedoids strictly generalize matroids. -/
theorem not_hereditary_chainGreedoidFin2 :
    ¬ ∀ ⦃A B : Finset (Fin 2)⦄, A ⊆ B → B ∈ chainGreedoidFin2 → A ∈ chainGreedoidFin2 := by
  intro hhered
  have hmem : ({1} : Finset (Fin 2)) ∈ chainGreedoidFin2 :=
    hhered (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1}) (Or.inr (Or.inr rfl))
  rcases hmem with h | h | h <;> exact absurd h (by decide)

/-- The unique base of `chainGreedoidFin2` is `{0, 1}`. -/
theorem isGreedoidBase_chainGreedoidFin2_iff (B : Finset (Fin 2)) :
    IsGreedoidBase chainGreedoidFin2 B ↔ B = {0, 1} := by
  constructor
  · rintro ⟨hB, hmax⟩
    have hle := hmax {0, 1} (Or.inr (Or.inr rfl))
    rcases hB with rfl | rfl | rfl
    · simp at hle
    · simp at hle
    · rfl
  · rintro rfl
    refine ⟨Or.inr (Or.inr rfl), fun X hX ↦ ?_⟩
    rcases hX with rfl | rfl | rfl <;> decide

/-- The family `{∅, {0, 1}}` on `Fin 2`, which contains `∅` and lies in `Finset.univ` yet fails
the greedoid augmentation axiom (as well as accessibility). -/
@[expose]
def nonGreedoidFin2 : Set (Finset (Fin 2)) :=
  {∅, ({0, 1} : Finset (Fin 2))}

/-- Definitional equality for `PaperLib.Greedoid.nonGreedoidFin2`. -/
theorem nonGreedoidFin2_def :
    nonGreedoidFin2 = {∅, ({0, 1} : Finset (Fin 2))} :=
  rfl

/-- Membership characterization for `PaperLib.Greedoid.nonGreedoidFin2`. -/
@[simp, grind =]
theorem mem_nonGreedoidFin2_iff (X : Finset (Fin 2)) :
    X ∈ nonGreedoidFin2 ↔ X = ∅ ∨ X = {0, 1} :=
  Iff.rfl

/-- `∅` belongs to `nonGreedoidFin2`. -/
theorem empty_mem_nonGreedoidFin2 : (∅ : Finset (Fin 2)) ∈ nonGreedoidFin2 :=
  Or.inl rfl

/-- `nonGreedoidFin2` is not a greedoid on `Finset.univ : Finset (Fin 2)`. -/
theorem not_isGreedoid_nonGreedoidFin2 :
    ¬ IsGreedoid (Finset.univ : Finset (Fin 2)) nonGreedoidFin2 := by
  intro hG
  have hcard : (∅ : Finset (Fin 2)).card < ({0, 1} : Finset (Fin 2)).card := by decide
  obtain ⟨y, -, hins⟩ := hG.augment (Or.inl rfl) (Or.inr rfl) hcard
  have hcard1 : (insert y (∅ : Finset (Fin 2))).card = 1 := Finset.card_singleton y
  rcases hins with h | h
  · rw [h] at hcard1
    simp at hcard1
  · rw [h] at hcard1
    revert hcard1
    decide

end Witnesses

end Greedoid

end PaperLib
