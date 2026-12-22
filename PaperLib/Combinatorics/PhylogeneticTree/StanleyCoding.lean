module

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import PaperLib.Order.Partition.PairingRotation

/-!
# Stanley's Bottom-Up Cherry-Contraction Coding of Phylogenetic Trees

This module formalizes Stanley's bottom-up cherry-contraction coding of leaf-labelled binary tree
shapes (`BinaryTreeShape`) and phylogenetic trees (`PhylogeneticTree n`) into pair partitions
(`Finpartition.IccPairing n`).

At each step, `BinaryTreeShape.minCherryMin` identifies the minimum label occurring in any cherry
of a binary tree shape, and `BinaryTreeShape.stanleyStep m t` extracts that unique minimal cherry
block `{a, b}` and replaces it with `.leaf m`, restoring canonical child order along the path back
to the root via `BinaryTreeShape.symmBranch`. Iterating `k` steps with consecutive parent labels
`m, m + 1, ..., m + k - 1` defines `BinaryTreeShape.stanleyRun`, and specializing to
`m = n + 2, k = n` defines `PhylogeneticTree.stanleyBlocks` and the pair-partition map
`PhylogeneticTree.stanleyToPairing : PhylogeneticTree n → Finpartition.IccPairing n`.

## Main declarations

- `BinaryTreeShape.minCherryMin`, `BinaryTreeShape.minCherryMin_branch_of_not_leaves`,
  `BinaryTreeShape.minCherryMin_symmBranch`, `BinaryTreeShape.minCherryMin_lt_top_iff`,
  `BinaryTreeShape.minCherryMin_eq_top_iff`, `BinaryTreeShape.minCherryMin_le_min_of_mem_cherries`,
  `BinaryTreeShape.minCherryMin_eq_inf_cherries`, `BinaryTreeShape.pairwiseDisjoint_cherries`,
  `BinaryTreeShape.card_of_mem_cherries`, `BinaryTreeShape.numBranches_eq_one_iff`: minimum cherry
  label, cherry disjointness, and structural characterizations.
- `BinaryTreeShape.stanleyStep`, `BinaryTreeShape.stanleyStep_branch_of_not_leaves`,
  `BinaryTreeShape.fst_stanleyStep_mem_cherries`, `BinaryTreeShape.fst_stanleyStep_subset`,
  `BinaryTreeShape.card_fst_stanleyStep`, `BinaryTreeShape.min_fst_stanleyStep`,
  `BinaryTreeShape.fst_stanleyStep_eq_of_mem_cherries_of_min_eq`,
  `BinaryTreeShape.numBranches_snd_stanleyStep`,
  `BinaryTreeShape.toFinset_leafLabels_snd_stanleyStep`,
  `BinaryTreeShape.nodup_leafLabels_snd_stanleyStep`,
  `BinaryTreeShape.isCanonical_snd_stanleyStep`,
  `BinaryTreeShape.mem_or_mem_cherries_of_mem_cherries_snd_stanleyStep`,
  `BinaryTreeShape.mem_cherries_snd_stanleyStep_of_ne`,
  `BinaryTreeShape.substLeaves_snd_stanleyStep`,
  `BinaryTreeShape.minCherryMin_and_stanleyStep_substLeaves_cherry`: single cherry-contraction step,
  preservation of duplicate-freeness and canonicity, cherry evolution, and substitution bridges.
- `BinaryTreeShape.stanleyRun`, `BinaryTreeShape.snd_stanleyRun_eq_leaf`,
  `BinaryTreeShape.biUnion_fst_stanleyRun`, `BinaryTreeShape.card_of_mem_fst_stanleyRun`,
  `BinaryTreeShape.disjoint_fst_stanleyStep_of_mem_fst_stanleyRun`,
  `BinaryTreeShape.notMem_fst_stanleyRun_of_stanleyStep`,
  `BinaryTreeShape.pairwiseDisjoint_fst_stanleyRun`, `BinaryTreeShape.card_fst_stanleyRun`,
  `BinaryTreeShape.cherries_subset_fst_stanleyRun`,
  `BinaryTreeShape.mem_cherries_of_mem_fst_stanleyRun_of_lt`,
  `BinaryTreeShape.filter_lt_fst_stanleyRun_eq_cherries`,
  `BinaryTreeShape.min_fst_stanleyStep_lt_of_mem_fst_stanleyRun`: iterated cherry contraction and
  multi-step partition and cherry-eligibility invariants.
- `PhylogeneticTree.stanleyBlocks`, `PhylogeneticTree.stanleyToPairing`,
  `PhylogeneticTree.stanleyToPairing_parts`, `PhylogeneticTree.stanleyToPairing_zero`,
  `PhylogeneticTree.stanleyToPairing_one`: Stanley's coding from `PhylogeneticTree n` into
  `Finpartition.IccPairing n`, base cases, and concrete order-`2` evaluations.
-/

@[expose] public section

open Finset

namespace BinaryTreeShape

/-! ### 1. Minimum Cherry Label and Cherry Structure -/

section MinCherry

variable {α : Type*}

/-- A binary tree shape has exactly one internal branch if and only if it is a single cherry. -/
theorem numBranches_eq_one_iff (t : BinaryTreeShape α) :
    t.numBranches = 1 ↔ ∃ a b, t = .branch (.leaf a) (.leaf b) := by
  constructor
  · intro h
    cases t with
    | leaf _ => simp at h
    | branch l r =>
      simp only [numBranches_branch] at h
      obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff l).mp (by omega)
      obtain ⟨b, rfl⟩ := (numBranches_eq_zero_iff r).mp (by omega)
      exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    rfl

end MinCherry

section CherriesNodup

variable {α : Type*} [DecidableEq α]

/-- Distinct cherries of a duplicate-free binary tree shape are pairwise disjoint. -/
theorem pairwiseDisjoint_cherries {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    (t.cherries : Set (Finset α)).PairwiseDisjoint id := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp
    · rw [cherries_branch_of_not_leaves hch]
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_coe, Finset.mem_union] at hc₁ hc₂
      rcases hc₁ with h₁ | h₁ <;> rcases hc₂ with h₂ | h₂
      · exact ihl hdl h₁ h₂ hne
      · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hdisj x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries h₁ hx₁))
            x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries h₂ hx₂)) rfl
      · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hdisj x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries h₂ hx₂))
            x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries h₁ hx₁)) rfl
      · exact ihr hdr h₁ h₂ hne

/-- Every cherry block of a duplicate-free binary tree shape has cardinality `2`. -/
theorem card_of_mem_cherries {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {c : Finset α} (hc : c ∈ t.cherries) : #c = 2 := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      rw [cherries_cherry, Finset.mem_singleton] at hc
      subst hc
      exact Finset.card_pair (hdisj a (by simp) b (by simp))
    · rw [cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      exact hc.elim (ihl hdl) (ihr hdr)

end CherriesNodup

section MinCherryOrder

variable {α : Type*} [LinearOrder α]

/-- The minimum label occurring in any cherry of a binary tree shape, or `⊤` if the tree is a
single leaf (and thus has no cherries). -/
def minCherryMin : BinaryTreeShape α → WithTop α
  | .leaf _ => ⊤
  | .branch (.leaf a) (.leaf b) => (min a b : α)
  | .branch l r => min l.minCherryMin r.minCherryMin

/-- A single leaf has no cherries, so its minimum cherry label is `⊤`. -/
@[simp, grind =]
theorem minCherryMin_leaf (a : α) : (.leaf a : BinaryTreeShape α).minCherryMin = ⊤ := rfl

/-- The minimum cherry label of a cherry `.branch (.leaf a) (.leaf b)` is `min a b`. -/
@[simp, grind =]
theorem minCherryMin_cherry (a b : α) :
    (.branch (.leaf a) (.leaf b) : BinaryTreeShape α).minCherryMin = (min a b : α) := rfl

/-- On any branch that is not itself a cherry, `minCherryMin` is the minimum of the two subtrees'
minimum cherry labels. -/
theorem minCherryMin_branch_of_not_leaves {l r : BinaryTreeShape α}
    (h : ¬ ∃ a b, l = .leaf a ∧ r = .leaf b) :
    (.branch l r : BinaryTreeShape α).minCherryMin = min l.minCherryMin r.minCherryMin := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b => exact absurd ⟨a, b, rfl, rfl⟩ h
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Nonplanar-equivalent trees have the same minimum cherry label. -/
theorem SameNonplanarTree.minCherryMin_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : t₁.minCherryMin = t₂.minCherryMin := by
  induction h with
  | leaf _ => rfl
  | @branch l₁ l₂ r₁ r₂ hl hr ihl ihr =>
    by_cases hch₁ : ∃ a b, l₁ = .leaf a ∧ r₁ = .leaf b
    · rcases hch₁ with ⟨a, b, rfl, rfl⟩
      rw [SameNonplanarTree.leaf_left_iff] at hl hr
      subst hl; subst hr; rfl
    · have hch₂ : ¬ ∃ a b, l₂ = .leaf a ∧ r₂ = .leaf b := by
        rintro ⟨a, b, rfl, rfl⟩
        rw [SameNonplanarTree.leaf_right_iff] at hl hr
        exact hch₁ ⟨a, b, hl, hr⟩
      rw [minCherryMin_branch_of_not_leaves hch₁, minCherryMin_branch_of_not_leaves hch₂, ihl, ihr]
  | @branch_swap l₁ l₂ r₁ r₂ h1 h2 ih1 ih2 =>
    by_cases hch₁ : ∃ a b, l₁ = .leaf a ∧ r₁ = .leaf b
    · rcases hch₁ with ⟨a, b, rfl, rfl⟩
      rw [SameNonplanarTree.leaf_left_iff] at h1 h2
      subst h1; subst h2; simp [min_comm]
    · have hch₂ : ¬ ∃ a b, l₂ = .leaf a ∧ r₂ = .leaf b := by
        rintro ⟨a, b, rfl, rfl⟩
        rw [SameNonplanarTree.leaf_right_iff] at h1 h2
        exact hch₁ ⟨b, a, h1, h2⟩
      rw [minCherryMin_branch_of_not_leaves hch₁, minCherryMin_branch_of_not_leaves hch₂,
        ih1, ih2, min_comm]

/-- `symmBranch` preserves `minCherryMin`. -/
@[simp]
theorem minCherryMin_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).minCherryMin = (.branch t₁ t₂ : BinaryTreeShape α).minCherryMin :=
  (sameNonplanarTree_symmBranch t₁ t₂).minCherryMin_eq

/-- The minimum cherry label is finite (`< ⊤`) if and only if the tree has at least one branch. -/
theorem minCherryMin_lt_top_iff (t : BinaryTreeShape α) :
    t.minCherryMin < ⊤ ↔ 0 < t.numBranches := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp [WithTop.coe_lt_top]
    · rw [minCherryMin_branch_of_not_leaves hch, min_lt_iff, ihl, ihr, numBranches_branch]
      refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      by_cases hl : 0 < l.numBranches
      · exact Or.inl hl
      · refine Or.inr ?_
        by_contra hr
        obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff l).mp (by omega)
        obtain ⟨b, rfl⟩ := (numBranches_eq_zero_iff r).mp (by omega)
        exact hch ⟨a, b, rfl, rfl⟩

/-- The minimum cherry label equals `⊤` if and only if the tree has zero internal branches. -/
theorem minCherryMin_eq_top_iff (t : BinaryTreeShape α) :
    t.minCherryMin = ⊤ ↔ t.numBranches = 0 := by
  rw [← not_iff_not]
  change t.minCherryMin ≠ ⊤ ↔ t.numBranches ≠ 0
  rw [← lt_top_iff_ne_top, minCherryMin_lt_top_iff]
  omega

/-- Every cherry block `c ∈ t.cherries` has minimum element at least `t.minCherryMin`. -/
theorem minCherryMin_le_min_of_mem_cherries {t : BinaryTreeShape α} {c : Finset α}
    (hc : c ∈ t.cherries) : t.minCherryMin ≤ c.min := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      rw [cherries_cherry, Finset.mem_singleton] at hc
      subst hc
      simp [Finset.min_insert]
    · rw [cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rw [minCherryMin_branch_of_not_leaves hch]
      exact hc.elim (fun h ↦ le_trans (min_le_left _ _) (ihl h))
        (fun h ↦ le_trans (min_le_right _ _) (ihr h))

/-- The minimum cherry label equals the infimum of `Finset.min` over `t.cherries`. -/
theorem minCherryMin_eq_inf_cherries (t : BinaryTreeShape α) :
    t.minCherryMin = t.cherries.inf Finset.min := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp [Finset.min_insert]
    · rw [minCherryMin_branch_of_not_leaves hch, cherries_branch_of_not_leaves hch,
        Finset.inf_union, ihl, ihr]

/-! ### 2. Single Stanley Cherry-Contraction Step -/

/-- One step of Stanley's bottom-up cherry-contraction procedure with fresh parent label `m`:
extracts the cherry attaining `minCherryMin` and replaces it with `.leaf m`, restoring canonical
child ordering along the path to the root via `symmBranch`. -/
def stanleyStep (m : α) : BinaryTreeShape α → Finset α × BinaryTreeShape α
  | .leaf a => (∅, .leaf a)
  | .branch (.leaf a) (.leaf b) => ({a, b}, .leaf m)
  | .branch l r =>
    if l.minCherryMin ≤ r.minCherryMin then
      let p := stanleyStep m l
      (p.1, symmBranch p.2 r)
    else
      let p := stanleyStep m r
      (p.1, symmBranch l p.2)

/-- On a single leaf, `stanleyStep` records `∅` and leaves the tree unchanged. -/
@[simp, grind =]
theorem stanleyStep_leaf (m a : α) : stanleyStep m (.leaf a) = (∅, .leaf a) := rfl

/-- On a cherry `.branch (.leaf a) (.leaf b)`, `stanleyStep m` records `{a, b}` and contracts the
cherry to `.leaf m`. -/
@[simp, grind =]
theorem stanleyStep_cherry (m a b : α) :
    stanleyStep m (.branch (.leaf a) (.leaf b)) = ({a, b}, .leaf m) := rfl

/-- Branch recurrence for `stanleyStep` when `.branch l r` is not itself a cherry. -/
theorem stanleyStep_branch_of_not_leaves (m : α) {l r : BinaryTreeShape α}
    (h : ¬ ∃ a b, l = .leaf a ∧ r = .leaf b) :
    stanleyStep m (.branch l r) =
      if l.minCherryMin ≤ r.minCherryMin then
        ((stanleyStep m l).1, symmBranch (stanleyStep m l).2 r)
      else
        ((stanleyStep m r).1, symmBranch l (stanleyStep m r).2) := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b => exact absurd ⟨a, b, rfl, rfl⟩ h
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- The cherry block extracted by `stanleyStep m t` is independent of the parent label `m`. -/
theorem fst_stanleyStep_indep (m₁ m₂ : α) (t : BinaryTreeShape α) :
    (stanleyStep m₁ t).1 = (stanleyStep m₂ t).1 := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; rfl
    · rw [stanleyStep_branch_of_not_leaves m₁ hch, stanleyStep_branch_of_not_leaves m₂ hch]
      split_ifs <;> assumption

private lemma stanleyStep_branch_cases (m : α) {l r : BinaryTreeShape α}
    (hch : ¬ ∃ a b, l = .leaf a ∧ r = .leaf b) :
    (0 < l.numBranches ∧ l.minCherryMin ≤ r.minCherryMin ∧
        stanleyStep m (.branch l r) = ((stanleyStep m l).1, symmBranch (stanleyStep m l).2 r) ∧
        (.branch l r : BinaryTreeShape α).minCherryMin = l.minCherryMin) ∨
      (0 < r.numBranches ∧ r.minCherryMin < l.minCherryMin ∧
        stanleyStep m (.branch l r) = ((stanleyStep m r).1, symmBranch l (stanleyStep m r).2) ∧
        (.branch l r : BinaryTreeShape α).minCherryMin = r.minCherryMin) := by
  have hmin : (BinaryTreeShape.branch l r).minCherryMin < ⊤ :=
    (minCherryMin_lt_top_iff _).mpr (by simp)
  rw [minCherryMin_branch_of_not_leaves hch] at hmin
  by_cases hle : l.minCherryMin ≤ r.minCherryMin
  · refine Or.inl ⟨(minCherryMin_lt_top_iff l).mp (by rwa [min_eq_left hle] at hmin), hle, ?_, ?_⟩
    · rw [stanleyStep_branch_of_not_leaves m hch, ite_eq_left hle]
    · rw [minCherryMin_branch_of_not_leaves hch, min_eq_left hle]
  · have hlt : r.minCherryMin < l.minCherryMin := lt_of_not_ge hle
    refine Or.inr ⟨(minCherryMin_lt_top_iff r).mp (by rwa [min_eq_right (le_of_lt hlt)] at hmin),
      hlt, ?_, ?_⟩
    · rw [stanleyStep_branch_of_not_leaves m hch, ite_eq_right hle]
    · rw [minCherryMin_branch_of_not_leaves hch, min_eq_right (le_of_lt hlt)]

/-- Whenever `0 < t.numBranches`, the block extracted by `stanleyStep m t` is a cherry of `t`. -/
theorem fst_stanleyStep_mem_cherries (m : α) {t : BinaryTreeShape α} (ht : 0 < t.numBranches) :
    (stanleyStep m t).1 ∈ t.cherries := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp
    · rw [cherries_branch_of_not_leaves hch]
      rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep]; exact Finset.mem_union_left _ (ihl hl)
      · rw [hstep]; exact Finset.mem_union_right _ (ihr hr)

/-- The block extracted by `stanleyStep m t` is always a subset of the leaf labels of `t`. -/
theorem fst_stanleyStep_subset (m : α) (t : BinaryTreeShape α) :
    (stanleyStep m t).1 ⊆ t.leafLabels.toFinset := by
  by_cases ht : 0 < t.numBranches
  · exact subset_leafLabels_of_mem_cherries (fst_stanleyStep_mem_cherries m ht)
  · obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff t).mp (by omega)
    simp

/-- On a duplicate-free tree with at least one branch, `stanleyStep` extracts a 2-element block. -/
theorem card_fst_stanleyStep (m : α) {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup) : #(stanleyStep m t).1 = 2 :=
  card_of_mem_cherries hd (fst_stanleyStep_mem_cherries m ht)

/-- Whenever `0 < t.numBranches`, the block extracted by `stanleyStep m t` achieves
`t.minCherryMin`. -/
theorem min_fst_stanleyStep (m : α) {t : BinaryTreeShape α} (ht : 0 < t.numBranches) :
    (stanleyStep m t).1.min = t.minCherryMin := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp [Finset.min_insert]
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, hmin⟩ | ⟨hr, _, hstep, hmin⟩
      · rw [hstep, hmin]; exact ihl hl
      · rw [hstep, hmin]; exact ihr hr

/-- On a duplicate-free tree, `(stanleyStep m t).1` is the unique cherry achieving
`t.minCherryMin`. -/
theorem fst_stanleyStep_eq_of_mem_cherries_of_min_eq (m : α) {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {c : Finset α} (hc : c ∈ t.cherries)
    (hmin : c.min = t.minCherryMin) : c = (stanleyStep m t).1 := by
  have ht : 0 < t.numBranches := by
    by_contra h0
    obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff t).mp (by omega)
    simp at hc
  have hmem : (stanleyStep m t).1 ∈ t.cherries := fst_stanleyStep_mem_cherries m ht
  have hcard : #c = 2 := card_of_mem_cherries hd hc
  obtain ⟨x, hx⟩ := Finset.min_of_nonempty (Finset.card_pos.mp (by omega : 0 < #c))
  have hxc : x ∈ c := Finset.mem_of_min hx
  have hxs : x ∈ (stanleyStep m t).1 :=
    Finset.mem_of_min ((min_fst_stanleyStep m ht).trans (hmin.symm.trans hx))
  by_contra hne
  exact Finset.disjoint_left.mp (pairwiseDisjoint_cherries hd hc hmem hne) hxc hxs

/-- Contracting a cherry via `stanleyStep` decreases `numBranches` by `1`. -/
theorem numBranches_snd_stanleyStep (m : α) {t : BinaryTreeShape α} (ht : 0 < t.numBranches) :
    (stanleyStep m t).2.numBranches = t.numBranches - 1 := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep]; simp only [numBranches_symmBranch, ihl hl, numBranches_branch]; omega
      · rw [hstep]; simp only [numBranches_symmBranch, ihr hr, numBranches_branch]; omega

/-- Contracting a cherry via `stanleyStep m` removes the contracted pair from the leaf-label set and
inserts `m`. -/
theorem toFinset_leafLabels_snd_stanleyStep (m : α) {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup) :
    (stanleyStep m t).2.leafLabels.toFinset =
      insert m (t.leafLabels.toFinset \ (stanleyStep m t).1) := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      ext x; simp
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · have hsub : (stanleyStep m l).1 ⊆ l.leafLabels.toFinset := fst_stanleyStep_subset m l
        rw [hstep, toFinset_leafLabels_symmBranch, ihl hl hdl, leafLabels_branch,
          List.toFinset_append]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset]
        have hnotr : x ∈ (stanleyStep m l).1 → x ∉ r.leafLabels := fun hx hxr ↦
          hdisj x (List.mem_toFinset.mp (hsub hx)) x hxr rfl
        tauto
      · have hsub : (stanleyStep m r).1 ⊆ r.leafLabels.toFinset := fst_stanleyStep_subset m r
        rw [hstep, toFinset_leafLabels_symmBranch, ihr hr hdr, leafLabels_branch,
          List.toFinset_append]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset]
        have hnotl : x ∈ (stanleyStep m r).1 → x ∉ l.leafLabels := fun hx hxl ↦
          hdisj x hxl x (List.mem_toFinset.mp (hsub hx)) rfl
        tauto

/-- Contracting a cherry via `stanleyStep m` with a fresh label `m ∉ t.leafLabels` preserves
duplicate-freeness of leaf labels. -/
theorem nodup_leafLabels_snd_stanleyStep {m : α} {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup) (hm : m ∉ t.leafLabels) :
    (stanleyStep m t).2.leafLabels.Nodup := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append, not_or] at hm
    rcases hm with ⟨hml, hmr⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep]
        refine (leafLabels_symmBranch_perm _ r).nodup_iff.mpr
          (List.nodup_append.mpr ⟨ihl hl hdl hml, hdr, fun x hxl y hyr hxy ↦ ?_⟩)
        subst hxy
        have hxf := List.mem_toFinset.mpr hxl
        rw [toFinset_leafLabels_snd_stanleyStep m hl hdl, Finset.mem_insert, Finset.mem_sdiff,
          List.mem_toFinset] at hxf
        rcases hxf with rfl | ⟨hxlt, _⟩
        · exact hmr hyr
        · exact hdisj x hxlt x hyr rfl
      · rw [hstep]
        refine (leafLabels_symmBranch_perm l _).nodup_iff.mpr
          (List.nodup_append.mpr ⟨hdl, ihr hr hdr hmr, fun x hxl y hyr hxy ↦ ?_⟩)
        subst hxy
        have hyf := List.mem_toFinset.mpr hyr
        rw [toFinset_leafLabels_snd_stanleyStep m hr hdr, Finset.mem_insert, Finset.mem_sdiff,
          List.mem_toFinset] at hyf
        rcases hyf with rfl | ⟨hyrt, _⟩
        · exact hml hxl
        · exact hdisj x hxl x hyrt rfl

/-- Contracting a cherry of a canonical duplicate-free tree via `stanleyStep m` with a fresh label
`m ∉ t.leafLabels` preserves canonicity. -/
theorem isCanonical_snd_stanleyStep {m : α} {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (hc : t.IsCanonical) (hd : t.leafLabels.Nodup)
    (hm : m ∉ t.leafLabels) : (stanleyStep m t).2.IsCanonical := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨_, hcl, hcr⟩
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append, not_or] at hm
    rcases hm with ⟨hml, hmr⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep]
        refine isCanonical_symmBranch (fun heq ↦ ?_) (ihl hl hcl hdl hml) hcr
        have hmf := List.mem_toFinset.mpr (minLabel_mem_leafLabels (stanleyStep m l).2)
        rw [toFinset_leafLabels_snd_stanleyStep m hl hdl, Finset.mem_insert, Finset.mem_sdiff,
          List.mem_toFinset, heq] at hmf
        rcases hmf with hmr' | ⟨hml', _⟩
        · exact hmr (hmr' ▸ minLabel_mem_leafLabels r)
        · exact hdisj _ hml' _ (minLabel_mem_leafLabels r) rfl
      · rw [hstep]
        refine isCanonical_symmBranch (fun heq ↦ ?_) hcl (ihr hr hcr hdr hmr)
        have hmf := List.mem_toFinset.mpr (minLabel_mem_leafLabels (stanleyStep m r).2)
        rw [toFinset_leafLabels_snd_stanleyStep m hr hdr, Finset.mem_insert, Finset.mem_sdiff,
          List.mem_toFinset, ← heq] at hmf
        rcases hmf with hml' | ⟨hmr', _⟩
        · exact hml (hml' ▸ minLabel_mem_leafLabels l)
        · exact hdisj _ (minLabel_mem_leafLabels l) _ hmr' rfl

private lemma snd_stanleyStep_eq_leaf_of_pos {m a : α} {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (h : (stanleyStep m t).2 = .leaf a) :
    a = m ∧ t.cherries = {(stanleyStep m t).1} := by
  have hbr : t.numBranches = 1 := by
    have := numBranches_snd_stanleyStep m ht
    rw [h, numBranches_leaf] at this
    omega
  obtain ⟨x, y, rfl⟩ := (numBranches_eq_one_iff t).mp hbr
  rw [stanleyStep_cherry] at h ⊢
  injection h with ha
  exact ⟨ha.symm, rfl⟩

/-- Every cherry of `(stanleyStep m t).2` either contains the new label `m` or was already a cherry
of `t`. -/
theorem mem_or_mem_cherries_of_mem_cherries_snd_stanleyStep (m : α) {t : BinaryTreeShape α}
    {c : Finset α} (hc : c ∈ (stanleyStep m t).2.cherries) : m ∈ c ∨ c ∈ t.cherries := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩; simp at hc
    · rw [cherries_branch_of_not_leaves hch, Finset.mem_union]
      rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep, cherries_symmBranch] at hc
        by_cases hch' : ∃ a b, (stanleyStep m l).2 = .leaf a ∧ r = .leaf b
        · rcases hch' with ⟨a, b, hl', rfl⟩
          obtain ⟨ha, -⟩ := snd_stanleyStep_eq_leaf_of_pos hl hl'
          rw [hl', ha, cherries_cherry, Finset.mem_singleton] at hc
          exact Or.inl (hc ▸ Finset.mem_insert_self m {b})
        · rw [cherries_branch_of_not_leaves hch', Finset.mem_union] at hc
          exact hc.elim (fun hcl ↦ (ihl hcl).imp id Or.inl) (fun hcr ↦ Or.inr (Or.inr hcr))
      · rw [hstep, cherries_symmBranch] at hc
        by_cases hch' : ∃ a b, l = .leaf a ∧ (stanleyStep m r).2 = .leaf b
        · rcases hch' with ⟨a, b, rfl, hr'⟩
          obtain ⟨hb, -⟩ := snd_stanleyStep_eq_leaf_of_pos hr hr'
          rw [hr', hb, cherries_cherry, Finset.mem_singleton] at hc
          exact Or.inl (hc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
        · rw [cherries_branch_of_not_leaves hch', Finset.mem_union] at hc
          exact hc.elim (fun hcl ↦ Or.inr (Or.inl hcl)) (fun hcr ↦ (ihr hcr).imp id Or.inr)

/-- Every cherry of `t` distinct from the contracted cherry `(stanleyStep m t).1` remains a cherry
of `(stanleyStep m t).2`. -/
theorem mem_cherries_snd_stanleyStep_of_ne (m : α) {t : BinaryTreeShape α}
    (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup) {c : Finset α}
    (hc : c ∈ t.cherries) (hne : c ≠ (stanleyStep m t).1) :
    c ∈ (stanleyStep m t).2.cherries := by
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, _⟩
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      rw [cherries_cherry, Finset.mem_singleton] at hc
      exact absurd hc hne
    · rw [cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep] at hne ⊢
        rw [cherries_symmBranch]
        have hnot' : ¬ ∃ a b, (stanleyStep m l).2 = .leaf a ∧ r = .leaf b := by
          rintro ⟨a, b, hl', rfl⟩
          obtain ⟨-, hchl⟩ := snd_stanleyStep_eq_leaf_of_pos hl hl'
          rw [hchl, cherries_leaf] at hc
          simp only [Finset.mem_singleton, Finset.notMem_empty, or_false] at hc
          exact hne hc
        rw [cherries_branch_of_not_leaves hnot', Finset.mem_union]
        exact hc.imp (fun hcl ↦ ihl hl hdl hcl hne) id
      · rw [hstep] at hne ⊢
        rw [cherries_symmBranch]
        have hnot' : ¬ ∃ a b, l = .leaf a ∧ (stanleyStep m r).2 = .leaf b := by
          rintro ⟨a, b, rfl, hr'⟩
          obtain ⟨-, hchr⟩ := snd_stanleyStep_eq_leaf_of_pos hr hr'
          rw [cherries_leaf, hchr] at hc
          simp only [Finset.notMem_empty, Finset.mem_singleton, false_or] at hc
          exact hne hc
        rw [cherries_branch_of_not_leaves hnot', Finset.mem_union]
        exact hc.imp id (fun hcr ↦ ihr hr hdr hcr hne)

/-! ### 3. Leaf-Substitution Bridges for `stanleyStep` -/

/-- Substituting a tree `s` for the fresh label `m` in `(stanleyStep m t).2` recovers
`t.substLeaves env` whenever `s` agrees with `symmBranch (env a) (env b)` on the contracted cherry
`{a, b} = (stanleyStep m t).1`. -/
theorem substLeaves_snd_stanleyStep (m : α) {t s : BinaryTreeShape α}
    {env : α → BinaryTreeShape α} (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup)
    (hm : m ∉ t.leafLabels)
    (henv : ∀ x ∈ t.leafLabels, ∀ y ∈ t.leafLabels, x ≠ y → (env x).minLabel ≠ (env y).minLabel)
    (hs : ∀ a b, (stanleyStep m t).1 = {a, b} → a ≠ b → s = symmBranch (env a) (env b)) :
    (stanleyStep m t).2.substLeaves (Function.update env m s) = t.substLeaves env := by
  classical
  induction t with
  | leaf _ => simp at ht
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append, not_or] at hm
    rcases hm with ⟨hml, hmr⟩
    have henv_l : ∀ x ∈ l.leafLabels, ∀ y ∈ l.leafLabels, x ≠ y →
        (env x).minLabel ≠ (env y).minLabel :=
      fun x hx y hy hxy ↦ henv x (by simp [hx]) y (by simp [hy]) hxy
    have henv_r : ∀ x ∈ r.leafLabels, ∀ y ∈ r.leafLabels, x ≠ y →
        (env x).minLabel ≠ (env y).minLabel :=
      fun x hx y hy hxy ↦ henv x (by simp [hx]) y (by simp [hy]) hxy
    have hne_lr : (l.substLeaves env).minLabel ≠ (r.substLeaves env).minLabel :=
      minLabel_substLeaves_ne_of_disjoint fun x hx y hy ↦
        henv x (by simp [hx]) y (by simp [hy]) (hdisj x hx y hy)
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp only [stanleyStep_cherry, substLeaves_leaf, Function.update_self, substLeaves_branch]
      exact hs a b rfl (hdisj a (by simp) b (by simp))
    · rcases stanleyStep_branch_cases m hch with ⟨hl, _, hstep, _⟩ | ⟨hr, _, hstep, _⟩
      · rw [hstep] at hs ⊢
        have hr_eq : r.substLeaves (Function.update env m s) = r.substLeaves env :=
          substLeaves_congr fun x hx ↦
            Function.update_of_ne (fun (h : x = m) ↦ hmr (h ▸ hx)) s env
        have hl_eq : (stanleyStep m l).2.substLeaves (Function.update env m s) =
            l.substLeaves env := ihl hl hdl hml henv_l hs
        rw [substLeaves_symmBranch (by rw [hl_eq, hr_eq]; exact hne_lr), hl_eq, hr_eq,
          substLeaves_branch]
      · rw [hstep] at hs ⊢
        have hl_eq : l.substLeaves (Function.update env m s) = l.substLeaves env :=
          substLeaves_congr fun x hx ↦
            Function.update_of_ne (fun (h : x = m) ↦ hml (h ▸ hx)) s env
        have hr_eq : (stanleyStep m r).2.substLeaves (Function.update env m s) =
            r.substLeaves env := ihr hr hdr hmr henv_r hs
        rw [substLeaves_symmBranch (by rw [hl_eq, hr_eq]; exact hne_lr), hl_eq, hr_eq,
          substLeaves_branch]

private lemma numBranches_pos_substLeaves_cherry {m a b : α} {t : BinaryTreeShape α}
    (hm : m ∈ t.leafLabels) :
    0 < (t.substLeaves
      (Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b)))).numBranches := by
  induction t with
  | leaf x =>
    simp only [leafLabels_leaf, List.mem_singleton] at hm
    subst hm; simp
  | branch _ _ _ _ => simp

private lemma coe_lt_minCherryMin_of_forall_cherries {w : α} {t : BinaryTreeShape α}
    (h : ∀ c ∈ t.cherries, (w : WithTop α) < c.min) : (w : WithTop α) < t.minCherryMin := by
  by_cases hpos : 0 < t.numBranches
  · rw [← min_fst_stanleyStep w hpos]
    exact h _ (fst_stanleyStep_mem_cherries w hpos)
  · obtain ⟨x, rfl⟩ := (numBranches_eq_zero_iff t).mp (by omega)
    exact WithTop.coe_lt_top w

/-- Expanding leaf `m` of a canonical duplicate-free tree `t` into a cherry `.branch (.leaf a)
(.leaf b)` (`a < b`) whose label `a` is strictly smaller than every cherry of `t` not containing
`m` produces a tree with minimum cherry label `a` whose single Stanley contraction step yields
`({a, b}, t)`. -/
theorem minCherryMin_and_stanleyStep_substLeaves_cherry (m : α) {a b : α} (hab : a < b)
    {t : BinaryTreeShape α} (hc : t.IsCanonical) (hd : t.leafLabels.Nodup) (hm : m ∈ t.leafLabels)
    (hch : ∀ c ∈ t.cherries, m ∉ c → (a : WithTop α) < c.min) :
    let env := Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b))
    (t.substLeaves env).minCherryMin = (a : WithTop α) ∧
      stanleyStep m (t.substLeaves env) = ({a, b}, t) := by
  classical
  induction t with
  | leaf x =>
    simp only [leafLabels_leaf, List.mem_singleton] at hm
    subst hm
    simp [min_eq_left (le_of_lt hab)]
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨hlt, hcl, hcr⟩
    have hsym_lr : symmBranch l r = .branch l r := symmBranch_of_le (le_of_lt hlt)
    have hsym_rl : symmBranch r l = .branch l r :=
      (symmBranch_comm r l (ne_of_gt hlt)).trans hsym_lr
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    rw [leafLabels_branch, List.mem_append] at hm
    let env : α → BinaryTreeShape α :=
      Function.update BinaryTreeShape.leaf m (.branch (.leaf a) (.leaf b))
    rcases hm with hml | hmr
    · have hmr_not : m ∉ r.leafLabels := fun hmr ↦ hdisj m hml m hmr rfl
      have hr_sub : r.substLeaves env = r :=
        substLeaves_eq_self_of_forall_eq_leaf hcr fun x hx ↦
          Function.update_of_ne (fun (h : x = m) ↦ hmr_not (h ▸ hx)) _ _
      rcases ihl hcl hdl hml (fun c hc_l hmc ↦ hch c (cherries_left_subset l r hc_l) hmc) with
        ⟨hmin_l, hstep_l⟩
      have hlt_r : (a : WithTop α) < r.minCherryMin :=
        coe_lt_minCherryMin_of_forall_cherries fun c hc_r ↦ hch c (cherries_right_subset l r hc_r)
          (fun hmc ↦ hmr_not (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries hc_r hmc)))
      have hl'_ne : ∀ x, l.substLeaves env ≠ .leaf x := fun x hx ↦ by
        have hpos := numBranches_pos_substLeaves_cherry (a := a) (b := b) hml
        rw [hx, numBranches_leaf] at hpos; omega
      have hstep_l₁ : (stanleyStep m (l.substLeaves env)).1 = {a, b} := congrArg Prod.fst hstep_l
      have hstep_l₂ : (stanleyStep m (l.substLeaves env)).2 = l := congrArg Prod.snd hstep_l
      dsimp only
      rw [substLeaves_branch, hr_sub]
      by_cases hle_min : (l.substLeaves env).minLabel ≤ r.minLabel
      · rw [symmBranch_of_le hle_min]
        have hnot : ¬ ∃ x y, l.substLeaves env = .leaf x ∧ r = .leaf y :=
          fun ⟨x, _, hx, _⟩ ↦ hl'_ne x hx
        rw [minCherryMin_branch_of_not_leaves hnot, stanleyStep_branch_of_not_leaves m hnot,
          hmin_l]
        simp [le_of_lt hlt_r, hstep_l₁, hstep_l₂, hsym_lr]
      · rw [symmBranch_of_gt (lt_of_not_ge hle_min)]
        have hnot : ¬ ∃ x y, r = .leaf x ∧ l.substLeaves env = .leaf y :=
          fun ⟨_, y, _, hy⟩ ↦ hl'_ne y hy
        rw [minCherryMin_branch_of_not_leaves hnot, stanleyStep_branch_of_not_leaves m hnot,
          hmin_l]
        simp [not_le_of_gt hlt_r, min_eq_right (le_of_lt hlt_r), hstep_l₁, hstep_l₂, hsym_rl]
    · have hml_not : m ∉ l.leafLabels := fun hml ↦ hdisj m hml m hmr rfl
      have hl_sub : l.substLeaves env = l :=
        substLeaves_eq_self_of_forall_eq_leaf hcl fun x hx ↦
          Function.update_of_ne (fun (h : x = m) ↦ hml_not (h ▸ hx)) _ _
      rcases ihr hcr hdr hmr (fun c hc_r hmc ↦ hch c (cherries_right_subset l r hc_r) hmc) with
        ⟨hmin_r, hstep_r⟩
      have hlt_l : (a : WithTop α) < l.minCherryMin :=
        coe_lt_minCherryMin_of_forall_cherries fun c hc_l ↦ hch c (cherries_left_subset l r hc_l)
          (fun hmc ↦ hml_not (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries hc_l hmc)))
      have hr'_ne : ∀ y, r.substLeaves env ≠ .leaf y := fun y hy ↦ by
        have hpos := numBranches_pos_substLeaves_cherry (a := a) (b := b) hmr
        rw [hy, numBranches_leaf] at hpos; omega
      have hstep_r₁ : (stanleyStep m (r.substLeaves env)).1 = {a, b} := congrArg Prod.fst hstep_r
      have hstep_r₂ : (stanleyStep m (r.substLeaves env)).2 = r := congrArg Prod.snd hstep_r
      dsimp only
      rw [substLeaves_branch, hl_sub]
      by_cases hle_min : l.minLabel ≤ (r.substLeaves env).minLabel
      · rw [symmBranch_of_le hle_min]
        have hnot : ¬ ∃ x y, l = .leaf x ∧ r.substLeaves env = .leaf y :=
          fun ⟨_, y, _, hy⟩ ↦ hr'_ne y hy
        rw [minCherryMin_branch_of_not_leaves hnot, stanleyStep_branch_of_not_leaves m hnot,
          hmin_r]
        simp [not_le_of_gt hlt_l, min_eq_right (le_of_lt hlt_l), hstep_r₁, hstep_r₂, hsym_lr]
      · rw [symmBranch_of_gt (lt_of_not_ge hle_min)]
        have hnot : ¬ ∃ x y, r.substLeaves env = .leaf x ∧ l = .leaf y :=
          fun ⟨x, _, hx, _⟩ ↦ hr'_ne x hx
        rw [minCherryMin_branch_of_not_leaves hnot, stanleyStep_branch_of_not_leaves m hnot,
          hmin_r]
        simp [le_of_lt hlt_l, hstep_r₁, hstep_r₂, hsym_rl]

end MinCherryOrder

/-! ### 4. Iterated Stanley Contraction (`stanleyRun`) -/

section StanleyRun

/-- Iterate `stanleyStep` for `k` steps using consecutive parent labels `m, m + 1, ..., m + k - 1`,
returning the finite family of recorded cherry blocks together with the final reduced tree. -/
def stanleyRun (m : ℕ) : ℕ → BinaryTreeShape ℕ → Finset (Finset ℕ) × BinaryTreeShape ℕ
  | 0, t => (∅, t)
  | k + 1, t =>
    let p := stanleyStep m t
    let q := stanleyRun (m + 1) k p.2
    (insert p.1 q.1, q.2)

/-- Zero steps of `stanleyRun` record no blocks and leave the tree unchanged. -/
@[simp, grind =]
theorem stanleyRun_zero (m : ℕ) (t : BinaryTreeShape ℕ) : stanleyRun m 0 t = (∅, t) := rfl

/-- Step recurrence for `stanleyRun`. -/
@[simp, grind =]
theorem stanleyRun_succ (m k : ℕ) (t : BinaryTreeShape ℕ) :
    stanleyRun m (k + 1) t =
      (insert (stanleyStep m t).1 (stanleyRun (m + 1) k (stanleyStep m t).2).1,
        (stanleyRun (m + 1) k (stanleyStep m t).2).2) := rfl

/-- If every leaf label of `t` is strictly below `m`, then every leaf label of `(stanleyStep m t).2`
is strictly below `m + 1`. -/
theorem lt_succ_of_mem_leafLabels_snd_stanleyStep {m : ℕ} {t : BinaryTreeShape ℕ}
    (ht : 0 < t.numBranches) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m)
    {x : ℕ} (hx : x ∈ (stanleyStep m t).2.leafLabels) : x < m + 1 := by
  have hxf := List.mem_toFinset.mpr hx
  rw [toFinset_leafLabels_snd_stanleyStep m ht hd, Finset.mem_insert, Finset.mem_sdiff,
    List.mem_toFinset] at hxf
  rcases hxf with rfl | ⟨hxt, _⟩
  · omega
  · exact Nat.lt_succ_of_lt (hm x hxt)

/-- After `k > 0` steps of `stanleyRun m k` on a tree with `k` branches, the reduced tree is the
single leaf `.leaf (m + k - 1)`. -/
theorem snd_stanleyRun_eq_leaf {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hpos : 0 < k) :
    (stanleyRun m k t).2 = .leaf (m + k - 1) := by
  induction k generalizing m t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨a, b, rfl⟩ := (numBranches_eq_one_iff t).mp hk
      simp
    | succ k' =>
      have ht : 0 < t.numBranches := by omega
      have hk' : (stanleyStep m t).2.numBranches = k' + 1 := by
        rw [numBranches_snd_stanleyStep m ht]; omega
      rw [stanleyRun_succ, ih hk' (Nat.succ_pos k')]
      congr 1; omega

/-- For `k > 0`, the union of all blocks produced by `stanleyRun m k t` on a duplicate-free tree
with `k` branches and all leaf labels strictly below `m` is
`t.leafLabels.toFinset ∪ Finset.Ico m (m + k - 1)`. -/
theorem biUnion_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hpos : 0 < k) (hd : t.leafLabels.Nodup)
    (hm : ∀ x ∈ t.leafLabels, x < m) :
    (stanleyRun m k t).1.biUnion id = t.leafLabels.toFinset ∪ Finset.Ico m (m + k - 1) := by
  induction k generalizing m t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨a, b, rfl⟩ := (numBranches_eq_one_iff t).mp hk
      ext x; simp
    | succ k' =>
      have ht : 0 < t.numBranches := by omega
      have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
      have hk' : (stanleyStep m t).2.numBranches = k' + 1 := by
        rw [numBranches_snd_stanleyStep m ht]; omega
      have hd' : (stanleyStep m t).2.leafLabels.Nodup :=
        nodup_leafLabels_snd_stanleyStep ht hd hm_not
      have hm' : ∀ x ∈ (stanleyStep m t).2.leafLabels, x < m + 1 := fun _ hx ↦
        lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx
      have hsub : (stanleyStep m t).1 ⊆ t.leafLabels.toFinset := fst_stanleyStep_subset m t
      rw [stanleyRun_succ, Finset.biUnion_insert, id_eq, ih hk' (Nat.succ_pos k') hd' hm',
        toFinset_leafLabels_snd_stanleyStep m ht hd]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico]
      constructor
      · rintro (hB | (rfl | ⟨hxt, _⟩) | ⟨h1, h2⟩)
        · exact Or.inl (hsub hB)
        · exact Or.inr ⟨le_refl _, by omega⟩
        · exact Or.inl hxt
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (hxt | ⟨h1, h2⟩)
        · by_cases hB : x ∈ (stanleyStep m t).1
          · exact Or.inl hB
          · exact Or.inr (Or.inl (Or.inr ⟨hxt, hB⟩))
        · by_cases hxm : x = m
          · exact Or.inr (Or.inl (Or.inl hxm))
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Every block recorded by `stanleyRun m k t` on a duplicate-free tree with `k` branches and
labels `< m` has cardinality `2`. -/
theorem card_of_mem_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m)
    {B : Finset ℕ} (hB : B ∈ (stanleyRun m k t).1) : #B = 2 := by
  induction k generalizing m t with
  | zero => simp at hB
  | succ k ih =>
    have ht : 0 < t.numBranches := by omega
    have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    rw [stanleyRun_succ, Finset.mem_insert] at hB
    rcases hB with rfl | hB'
    · exact card_fst_stanleyStep m ht hd
    · exact ih (by rw [numBranches_snd_stanleyStep m ht]; omega)
        (nodup_leafLabels_snd_stanleyStep ht hd hm_not)
        (fun _ hx ↦ lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx) hB'

/-- The cherry contracted at step `m` is disjoint from every block produced in the remaining `k`
steps of `stanleyRun`. -/
theorem disjoint_fst_stanleyStep_of_mem_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k + 1) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m)
    {B : Finset ℕ} (hB : B ∈ (stanleyRun (m + 1) k (stanleyStep m t).2).1) :
    Disjoint (stanleyStep m t).1 B := by
  cases k with
  | zero => simp at hB
  | succ k' =>
    have ht : 0 < t.numBranches := by omega
    have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    have hk' : (stanleyStep m t).2.numBranches = k' + 1 := by
      rw [numBranches_snd_stanleyStep m ht]; omega
    have hd' : (stanleyStep m t).2.leafLabels.Nodup :=
      nodup_leafLabels_snd_stanleyStep ht hd hm_not
    have hm' : ∀ x ∈ (stanleyStep m t).2.leafLabels, x < m + 1 := fun _ hx ↦
      lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hx_bi : x ∈ (stanleyRun (m + 1) (k' + 1) (stanleyStep m t).2).1.biUnion id :=
      Finset.mem_biUnion.mpr ⟨B, hB, hx₂⟩
    rw [biUnion_fst_stanleyRun hk' (Nat.succ_pos k') hd' hm',
      toFinset_leafLabels_snd_stanleyStep m ht hd] at hx_bi
    have hxm : x < m := hm x (List.mem_toFinset.mp (fst_stanleyStep_subset m t hx₁))
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico] at hx_bi
    rcases hx_bi with (rfl | ⟨_, hnot⟩) | ⟨hge, _⟩
    · exact Nat.lt_irrefl x hxm
    · exact hnot hx₁
    · omega

/-- The cherry contracted at step `m` does not recur among the blocks produced in the remaining `k`
steps of `stanleyRun`. -/
theorem notMem_fst_stanleyRun_of_stanleyStep {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k + 1) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m) :
    (stanleyStep m t).1 ∉ (stanleyRun (m + 1) k (stanleyStep m t).2).1 := fun hmem ↦ by
  have hdisj := disjoint_fst_stanleyStep_of_mem_fst_stanleyRun hk hd hm hmem
  have hcard : #(stanleyStep m t).1 = 2 := card_fst_stanleyStep m (by omega) hd
  rw [disjoint_self, Finset.bot_eq_empty] at hdisj
  simp [hdisj] at hcard

/-- The blocks produced by `stanleyRun m k t` on a duplicate-free tree with `k` branches and labels
`< m` are pairwise disjoint. -/
theorem pairwiseDisjoint_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m) :
    ((stanleyRun m k t).1 : Set (Finset ℕ)).PairwiseDisjoint id := by
  induction k generalizing m t with
  | zero => simp
  | succ k ih =>
    have ht : 0 < t.numBranches := by omega
    have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    have hpd := ih (m := m + 1) (by rw [numBranches_snd_stanleyStep m ht]; omega)
      (nodup_leafLabels_snd_stanleyStep ht hd hm_not)
      (fun _ hx ↦ lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx)
    rw [stanleyRun_succ]
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_insert] at hB₁ hB₂
    rcases hB₁ with rfl | hB₁' <;> rcases hB₂ with rfl | hB₂'
    · exact absurd rfl hne
    · exact disjoint_fst_stanleyStep_of_mem_fst_stanleyRun hk hd hm hB₂'
    · exact (disjoint_fst_stanleyStep_of_mem_fst_stanleyRun hk hd hm hB₁').symm
    · exact hpd hB₁' hB₂' hne

/-- Running `stanleyRun m k t` on a duplicate-free tree with `k` branches and labels `< m` produces
exactly `k` blocks. -/
theorem card_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m) :
    #(stanleyRun m k t).1 = k := by
  induction k generalizing m t with
  | zero => simp
  | succ k ih =>
    have ht : 0 < t.numBranches := by omega
    have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    rw [stanleyRun_succ, Finset.card_insert_of_notMem
        (notMem_fst_stanleyRun_of_stanleyStep hk hd hm),
      ih (by rw [numBranches_snd_stanleyStep m ht]; omega)
        (nodup_leafLabels_snd_stanleyStep ht hd hm_not)
        (fun _ hx ↦ lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx)]

/-- Every cherry of `t` appears as a block in `(stanleyRun m k t).1`. -/
theorem cherries_subset_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m) :
    t.cherries ⊆ (stanleyRun m k t).1 := by
  induction k generalizing m t with
  | zero =>
    obtain ⟨a, rfl⟩ := (numBranches_eq_zero_iff t).mp hk
    simp
  | succ k ih =>
    have ht : 0 < t.numBranches := by omega
    have hm_not : m ∉ t.leafLabels := fun h ↦ Nat.lt_irrefl m (hm m h)
    intro c hc
    rw [stanleyRun_succ, Finset.mem_insert]
    by_cases hce : c = (stanleyStep m t).1
    · exact Or.inl hce
    · exact Or.inr (ih (by rw [numBranches_snd_stanleyStep m ht]; omega)
        (nodup_leafLabels_snd_stanleyStep ht hd hm_not)
        (fun _ hx ↦ lt_succ_of_mem_leafLabels_snd_stanleyStep ht hd hm hx)
        (mem_cherries_snd_stanleyStep_of_ne m ht hd hc hce))

/-- Any block of `(stanleyRun m k t).1` whose elements are all strictly less than `m` is already a
cherry of `t`. -/
theorem mem_cherries_of_mem_fst_stanleyRun_of_lt {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) {c : Finset ℕ}
    (hc : c ∈ (stanleyRun m k t).1) (hlt : ∀ x ∈ c, x < m) : c ∈ t.cherries := by
  induction k generalizing m t with
  | zero => simp at hc
  | succ k ih =>
    have ht : 0 < t.numBranches := by omega
    rw [stanleyRun_succ, Finset.mem_insert] at hc
    rcases hc with rfl | hc'
    · exact fst_stanleyStep_mem_cherries m ht
    · have hch := ih (by rw [numBranches_snd_stanleyStep m ht]; omega) hc'
        (fun x hx ↦ Nat.lt_succ_of_lt (hlt x hx))
      rcases mem_or_mem_cherries_of_mem_cherries_snd_stanleyStep m hch with hm_in | hc_in
      · exact absurd (hlt m hm_in) (Nat.lt_irrefl m)
      · exact hc_in

/-- The blocks of `(stanleyRun m k t).1` whose elements are all strictly less than `m` are
precisely the cherries of `t`. -/
theorem filter_lt_fst_stanleyRun_eq_cherries {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k) (hd : t.leafLabels.Nodup) (hm : ∀ x ∈ t.leafLabels, x < m) :
    (stanleyRun m k t).1.filter (fun B ↦ ∀ x ∈ B, x < m) = t.cherries := by
  ext c
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hc, hlt⟩ ↦ mem_cherries_of_mem_fst_stanleyRun_of_lt hk hc hlt, fun hc ↦
    ⟨cherries_subset_fst_stanleyRun hk hd hm hc, fun x hx ↦
      hm x (List.mem_toFinset.mp (subset_leafLabels_of_mem_cherries hc hx))⟩⟩

/-- Among all blocks in `(stanleyRun m (k + 1) t).1` with elements strictly below `m`, the first
contracted cherry `(stanleyStep m t).1` strictly minimizes `Finset.min`. -/
theorem min_fst_stanleyStep_lt_of_mem_fst_stanleyRun {m k : ℕ} {t : BinaryTreeShape ℕ}
    (hk : t.numBranches = k + 1) (hd : t.leafLabels.Nodup)
    {B : Finset ℕ} (hB : B ∈ (stanleyRun m (k + 1) t).1) (hlt : ∀ x ∈ B, x < m)
    (hne : B ≠ (stanleyStep m t).1) : (stanleyStep m t).1.min < B.min := by
  have ht : 0 < t.numBranches := by omega
  have hBch : B ∈ t.cherries := mem_cherries_of_mem_fst_stanleyRun_of_lt hk hB hlt
  refine lt_of_le_of_ne ?_ fun heq ↦
    hne (fst_stanleyStep_eq_of_mem_cherries_of_min_eq m hd hBch
      (heq.symm.trans (min_fst_stanleyStep m ht)))
  rw [min_fst_stanleyStep m ht]
  exact minCherryMin_le_min_of_mem_cherries hBch

end StanleyRun

end BinaryTreeShape

/-! ### 5. Stanley's Coding on `PhylogeneticTree n` -/

namespace PhylogeneticTree

/-- The finite family of `n` cherry blocks produced by Stanley's bottom-up coding of a phylogenetic
tree of order `n` (`n + 1` leaves labelled `1, ..., n + 1`). -/
def stanleyBlocks {n : ℕ} (T : PhylogeneticTree n) : Finset (Finset ℕ) :=
  (BinaryTreeShape.stanleyRun (n + 2) n T.val).1

/-- Definitional formula for `PhylogeneticTree.stanleyBlocks`. -/
theorem stanleyBlocks_def {n : ℕ} (T : PhylogeneticTree n) :
    T.stanleyBlocks = (BinaryTreeShape.stanleyRun (n + 2) n T.val).1 := rfl

private lemma lt_add_two_of_mem_leafLabels {n : ℕ} (T : PhylogeneticTree n)
    {x : ℕ} (hx : x ∈ T.val.leafLabels) : x < n + 2 := by
  have := (T.mem_leafLabels_iff).mp hx; omega

/-- Every block of `T.stanleyBlocks` has cardinality `2`. -/
theorem card_of_mem_stanleyBlocks {n : ℕ} (T : PhylogeneticTree n)
    {B : Finset ℕ} (hB : B ∈ T.stanleyBlocks) : #B = 2 :=
  BinaryTreeShape.card_of_mem_fst_stanleyRun T.numBranches_eq T.nodup_leafLabels
    (fun _ hx ↦ T.lt_add_two_of_mem_leafLabels hx) hB

/-- The blocks of `T.stanleyBlocks` are pairwise disjoint. -/
theorem pairwiseDisjoint_stanleyBlocks {n : ℕ} (T : PhylogeneticTree n) :
    (T.stanleyBlocks : Set (Finset ℕ)).PairwiseDisjoint id :=
  BinaryTreeShape.pairwiseDisjoint_fst_stanleyRun T.numBranches_eq T.nodup_leafLabels
    (fun _ hx ↦ T.lt_add_two_of_mem_leafLabels hx)

/-- The union of the blocks of `T.stanleyBlocks` is `Finset.Icc 1 (2 * n)`. -/
theorem biUnion_stanleyBlocks {n : ℕ} (T : PhylogeneticTree n) :
    T.stanleyBlocks.biUnion id = Finset.Icc 1 (2 * n) := by
  cases n with
  | zero =>
    simp [stanleyBlocks]
  | succ k =>
    rw [stanleyBlocks, BinaryTreeShape.biUnion_fst_stanleyRun T.numBranches_eq (Nat.succ_pos k)
      T.nodup_leafLabels (fun _ hx ↦ T.lt_add_two_of_mem_leafLabels hx), T.toFinset_leafLabels]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    omega

/-- `T.stanleyBlocks` consists of exactly `n` blocks. -/
theorem card_stanleyBlocks {n : ℕ} (T : PhylogeneticTree n) : #T.stanleyBlocks = n :=
  BinaryTreeShape.card_fst_stanleyRun T.numBranches_eq T.nodup_leafLabels
    (fun _ hx ↦ T.lt_add_two_of_mem_leafLabels hx)

/-- Stanley's bottom-up coding from phylogenetic trees of order `n` (`n + 1` leaves) to pair
partitions of `{1, ..., 2 * n}`. -/
def stanleyToPairing {n : ℕ} (T : PhylogeneticTree n) : Finpartition.IccPairing n :=
  Finpartition.IccPairing.ofParts n T.stanleyBlocks
    (fun _ hB ↦ T.card_of_mem_stanleyBlocks hB)
    (fun _ hB₁ _ hB₂ hne ↦ T.pairwiseDisjoint_stanleyBlocks hB₁ hB₂ hne)
    T.biUnion_stanleyBlocks

/-- The parts of `T.stanleyToPairing` are `T.stanleyBlocks`. -/
@[simp, grind =]
theorem stanleyToPairing_parts {n : ℕ} (T : PhylogeneticTree n) :
    (T.stanleyToPairing).val.parts = T.stanleyBlocks := rfl

/-- For `n = 0`, Stanley's coding produces the empty block set. -/
@[simp]
theorem stanleyBlocks_zero (T : PhylogeneticTree 0) : T.stanleyBlocks = ∅ := rfl

/-- For `n = 0`, Stanley's coding maps the unique tree to `Finpartition.IccPairing.zero`. -/
@[simp]
theorem stanleyToPairing_zero (T : PhylogeneticTree 0) :
    T.stanleyToPairing = Finpartition.IccPairing.zero :=
  Subsingleton.elim _ _

/-- For `n = 1`, Stanley's coding produces `{{1, 2}}`. -/
@[simp]
theorem stanleyBlocks_one (T : PhylogeneticTree 1) : T.stanleyBlocks = {{1, 2}} := by
  have hT : T = default := Unique.eq_default T
  subst hT
  decide

/-- For `n = 1`, Stanley's coding maps the unique tree to `Finpartition.IccPairing.one`. -/
@[simp]
theorem stanleyToPairing_one (T : PhylogeneticTree 1) :
    T.stanleyToPairing = Finpartition.IccPairing.one :=
  Subsingleton.elim _ _

/-! ### 6. Concrete Order-2 Evaluations -/

/-- On the order-`2` phylogenetic tree with cherry `{1, 2}`, Stanley's coding produces
`Finpartition.IccPairing.exampleTwoOwnPair = {{1, 2}, {3, 4}}`. -/
theorem stanleyToPairing_two_cherry_one_two :
    (mk (.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3)) (by decide) :
      PhylogeneticTree 2).stanleyToPairing = Finpartition.IccPairing.exampleTwoOwnPair := by
  decide

/-- On the order-`2` phylogenetic tree with cherry `{1, 3}`, Stanley's coding produces
`Finpartition.IccPairing.exampleTwoRotated = {{1, 3}, {2, 4}}`. -/
theorem stanleyToPairing_two_cherry_one_three :
    (mk (.branch (.branch (.leaf 1) (.leaf 3)) (.leaf 2)) (by decide) :
      PhylogeneticTree 2).stanleyToPairing = Finpartition.IccPairing.exampleTwoRotated := by
  decide

/-- On the order-`2` phylogenetic tree with cherry `{2, 3}`, Stanley's coding produces the blocks
`{{2, 3}, {1, 4}}`. -/
theorem stanleyBlocks_two_cherry_two_three :
    (mk (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (by decide) :
      PhylogeneticTree 2).stanleyBlocks = {{2, 3}, {1, 4}} := by
  decide

end PhylogeneticTree
