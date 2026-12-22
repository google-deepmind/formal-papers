module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

import Mathlib.Data.Fintype.Perm

/-!
# Symmetric Commuting Relations, Non-Commuting Numbers, and Centralizer Reduction

Develops the combinatorial theory of symmetric commuting relations, commuting and non-commuting
graphs, the non-commuting number `nc_r(S)`, abelian-cover bounds, block decompositions,
isomorphism and anti-isomorphism invariance, centralizer equivalence reduction, and the
one-sided abelian-complement inequality:

1. **Abelian sets, graphs, and `SimpleGraph.nonCommutingNumber`**: defines `IsAbelianSet`,
   `IsNonCommutingSet`, `nonCommutingGraph`, `commutingGraph`, `relCentralizer`, `relCenter`,
   `relCentralizerSim`, and `nonCommutingNumber`, with clique/independence bridges and
   abelian-cover / clique-cover upper bounds valid even on infinite sets.
2. **Block decompositions**: additive decomposition across non-relating blocks and supremum
   formula across cross-relating non-commuting blocks.
3. **Invariance and `Group` bridges**: relation-preserving/reversing injections, `MulEquiv` and
   opposite-`MulEquiv` invariance, inversion invariance, `Subgroup.centralizer`, `Subgroup.center`,
   and `IsMulCommutative` bridges.
4. **Centralizer equivalence reduction and abelian-complement inequality**: centralizer classes are
   abelian under `hr_sim`, canonical representative bijections preserve `r`, representative sets
   preserve `nonCommutingNumber`, and deleting an abelian subset drops `nc_r` by at most `1`.
5. **Concrete witnesses**: evaluates `nc(Equiv.Perm (Fin 3)) = 4` and exhibits the non-reflexive
   determinant-unit symmetric relation `zmodThreeDetUnitRel` on `Fin 2 → ZMod 3`.

## Main declarations

- `SimpleGraph.IsAbelianSet`, `SimpleGraph.IsNonCommutingSet`, `SimpleGraph.nonCommutingGraph`,
  `SimpleGraph.commutingGraph`, `SimpleGraph.relCentralizer`, `SimpleGraph.relCenter`,
  `SimpleGraph.relCentralizerSim`, `SimpleGraph.nonCommutingNumber`.
- `SimpleGraph.nonCommutingGraph_induce_cliqueNum`, `SimpleGraph.commutingGraph_induce_indepNum`,
  `SimpleGraph.nonCommutingNumber_le_card_of_cover_isAbelianSet`,
  `SimpleGraph.isCliqueCoverable_commutingGraph_induce_of_cover`,
  `SimpleGraph.coe_nonCommutingNumber_le_cliqueCoverNumber`.
- `SimpleGraph.nonCommutingNumber_eq_sum_of_nonCommutingDecomp`,
  `SimpleGraph.nonCommutingNumber_union_eq_add_of_pairwise_not_rel`,
  `SimpleGraph.nonCommutingNumber_eq_sup_of_pairwise_rel`.
- `SimpleGraph.nonCommutingNumber_image_of_injOn`, `SimpleGraph.nonCommutingNumber_image_of_anti`,
  `SimpleGraph.nonCommutingNumber_commute_map_mulEquiv`,
  `SimpleGraph.nonCommutingNumber_commute_image_of_antiMulEquiv`,
  `SimpleGraph.relCentralizer_commute_univ_eq_centralizer`,
  `SimpleGraph.isAbelianSet_commute_subgroup_iff`.
- `SimpleGraph.isAbelianSet_relCentralizerClass`, `SimpleGraph.repSetEquiv`,
  `SimpleGraph.nonCommutingNumber_eq_of_isRepSet`,
  `SimpleGraph.nonCommutingNumber_commute_eq_of_centralizer_repSet`,
  `SimpleGraph.nonCommutingNumber_sub_one_le_sdiff_of_isAbelianSet`,
  `SimpleGraph.nonCommutingNumber_commute_sub_one_le_of_isAbelianSet_compl`.
- `SimpleGraph.nonCommutingNumber_commute_perm_fin_three`, `SimpleGraph.zmodThreeDetUnitRel`,
  `SimpleGraph.zmodThreeDetUnitRel_witness`.

## References

* C. P. Anil Kumar, S. K. Prajapati, *Maximal Non-commuting Sets in Certain Unipotent
  Upper-triangular Linear Groups*, arXiv:1601.04133 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Core Definitions and Graph Bridges -/

section CoreDefs

variable {α : Type*}

/-- A subset `S` is **abelian** for `r` if all distinct pairs in `S` satisfy `r`. -/
def IsAbelianSet (r : α → α → Prop) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y

/-- Definitional expansion of `SimpleGraph.IsAbelianSet`. -/
lemma isAbelianSet_def (r : α → α → Prop) (S : Set α) :
    IsAbelianSet r S = (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y) := rfl

/-- Logical characterization of `SimpleGraph.IsAbelianSet`. -/
@[simp, grind =]
lemma isAbelianSet_iff {r : α → α → Prop} {S : Set α} :
    IsAbelianSet r S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y := Iff.rfl

/-- `IsAbelianSet r S` is equivalent to `S.Pairwise r`. -/
lemma isAbelianSet_iff_pairwise {r : α → α → Prop} {S : Set α} :
    IsAbelianSet r S ↔ S.Pairwise r := Iff.rfl

/-- Every subset of an abelian set is abelian. -/
theorem IsAbelianSet.mono {r : α → α → Prop} {S T : Set α} (hST : S ⊆ T)
    (hT : IsAbelianSet r T) : IsAbelianSet r S :=
  fun _ hx _ hy hne ↦ hT _ (hST hx) _ (hST hy) hne

/-- The empty set is abelian for any relation. -/
lemma isAbelianSet_empty (r : α → α → Prop) : IsAbelianSet r ∅ := by simp

/-- Every singleton set is abelian for any relation. -/
lemma isAbelianSet_singleton (r : α → α → Prop) (x : α) : IsAbelianSet r {x} := by simp

/-- A subset `S` is **non-commuting** for `r` if no two distinct elements of `S` satisfy `r`. -/
def IsNonCommutingSet (r : α → α → Prop) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ r x y

/-- Definitional expansion of `SimpleGraph.IsNonCommutingSet`. -/
lemma isNonCommutingSet_def (r : α → α → Prop) (S : Set α) :
    IsNonCommutingSet r S = (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ r x y) := rfl

/-- Logical characterization of `SimpleGraph.IsNonCommutingSet`. -/
@[simp, grind =]
lemma isNonCommutingSet_iff {r : α → α → Prop} {S : Set α} :
    IsNonCommutingSet r S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ r x y := Iff.rfl

/-- `IsNonCommutingSet r S` is equivalent to `S.Pairwise (fun x y ↦ ¬ r x y)`. -/
lemma isNonCommutingSet_iff_pairwise {r : α → α → Prop} {S : Set α} :
    IsNonCommutingSet r S ↔ S.Pairwise (fun x y ↦ ¬ r x y) := Iff.rfl

/-- Every subset of a non-commuting set is non-commuting. -/
theorem IsNonCommutingSet.mono {r : α → α → Prop} {S T : Set α} (hST : S ⊆ T)
    (hT : IsNonCommutingSet r T) : IsNonCommutingSet r S :=
  fun _ hx _ hy hne ↦ hT _ (hST hx) _ (hST hy) hne

/-- The empty set is non-commuting for any relation. -/
lemma isNonCommutingSet_empty (r : α → α → Prop) : IsNonCommutingSet r ∅ := by simp

/-- Every singleton set is non-commuting for any relation. -/
lemma isNonCommutingSet_singleton (r : α → α → Prop) (x : α) : IsNonCommutingSet r {x} := by simp

/-- An abelian set and a non-commuting set intersect in at most one point. -/
theorem IsAbelianSet.inter_isNonCommutingSet_subsingleton {r : α → α → Prop} {A B : Set α}
    (hA : IsAbelianSet r A) (hB : IsNonCommutingSet r B) : (A ∩ B).Subsingleton := by
  intro x hx y hy; by_contra hne; exact hB x hx.2 y hy.2 hne (hA x hx.1 y hy.1 hne)

/-- The intersection of an abelian set and a non-commuting set has cardinality at most `1`. -/
theorem IsAbelianSet.ncard_inter_le_one_of_isNonCommutingSet {r : α → α → Prop} {A B : Set α}
    (hA : IsAbelianSet r A) (hB : IsNonCommutingSet r B) : (A ∩ B).ncard ≤ 1 := by
  have hsub := hA.inter_isNonCommutingSet_subsingleton hB
  rw [Set.ncard_le_one_iff hsub.finite]; exact fun {_ _} hx hy ↦ hsub hx hy

/-- The **non-commuting graph** of symmetric `r`: distinct `x ≠ y` are adjacent iff `¬ r x y`. -/
def nonCommutingGraph {r : α → α → Prop} (hr : Std.Symm r) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ¬ r x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hyx ↦ h.2 (hr.symm _ _ hyx)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.nonCommutingGraph`. -/
lemma nonCommutingGraph_def {r : α → α → Prop} (hr : Std.Symm r) :
    nonCommutingGraph hr =
      { Adj := fun x y ↦ x ≠ y ∧ ¬ r x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hyx ↦ h.2 (hr.symm _ _ hyx)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.nonCommutingGraph`. -/
@[simp, grind =]
theorem nonCommutingGraph_adj {r : α → α → Prop} (hr : Std.Symm r) {x y : α} :
    (nonCommutingGraph hr).Adj x y ↔ x ≠ y ∧ ¬ r x y := Iff.rfl

/-- The **commuting graph** of symmetric `r`: distinct `x ≠ y` are adjacent iff `r x y`. -/
def commutingGraph {r : α → α → Prop} (hr : Std.Symm r) : SimpleGraph α where
  Adj x y := x ≠ y ∧ r x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hr.symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.commutingGraph`. -/
lemma commutingGraph_def {r : α → α → Prop} (hr : Std.Symm r) :
    commutingGraph hr =
      { Adj := fun x y ↦ x ≠ y ∧ r x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hr.symm _ _ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.commutingGraph`. -/
@[simp, grind =]
theorem commutingGraph_adj {r : α → α → Prop} (hr : Std.Symm r) {x y : α} :
    (commutingGraph hr).Adj x y ↔ x ≠ y ∧ r x y := Iff.rfl

/-- The complement of `commutingGraph hr` is `nonCommutingGraph hr`. -/
@[simp]
theorem compl_commutingGraph {r : α → α → Prop} (hr : Std.Symm r) :
    (commutingGraph hr)ᶜ = nonCommutingGraph hr := by ext x y; simp [compl_adj]; tauto

/-- The complement of `nonCommutingGraph hr` is `commutingGraph hr`. -/
@[simp]
theorem compl_nonCommutingGraph {r : α → α → Prop} (hr : Std.Symm r) :
    (nonCommutingGraph hr)ᶜ = commutingGraph hr := by
  rw [← compl_commutingGraph hr, compl_compl]

/-- A set is non-commuting for `r` if and only if it is a clique in `nonCommutingGraph hr`. -/
theorem isNonCommutingSet_iff_isClique {r : α → α → Prop} (hr : Std.Symm r) {S : Set α} :
    IsNonCommutingSet r S ↔ (nonCommutingGraph hr).IsClique S := by
  simp only [isNonCommutingSet_iff, IsClique, Set.Pairwise, nonCommutingGraph_adj]
  exact ⟨fun h _ hx _ hy hne ↦ ⟨hne, h _ hx _ hy hne⟩, fun h _ hx _ hy hne ↦ (h hx hy hne).2⟩

/-- A set is abelian for `r` if and only if it is a clique in `commutingGraph hr`. -/
theorem isAbelianSet_iff_isClique {r : α → α → Prop} (hr : Std.Symm r) {S : Set α} :
    IsAbelianSet r S ↔ (commutingGraph hr).IsClique S := by
  simp only [isAbelianSet_iff, IsClique, Set.Pairwise, commutingGraph_adj]
  exact ⟨fun h _ hx _ hy hne ↦ ⟨hne, h _ hx _ hy hne⟩, fun h _ hx _ hy hne ↦ (h hx hy hne).2⟩

/-- A set is non-commuting for `r` iff it is an independent set in `commutingGraph hr`. -/
theorem isNonCommutingSet_iff_isIndepSet {r : α → α → Prop} (hr : Std.Symm r) {S : Set α} :
    IsNonCommutingSet r S ↔ (commutingGraph hr).IsIndepSet S := by
  rw [isNonCommutingSet_iff_isClique hr, ← compl_commutingGraph hr, isClique_compl]

/-- A set is abelian for `r` iff it is an independent set in `nonCommutingGraph hr`. -/
theorem isAbelianSet_iff_isIndepSet {r : α → α → Prop} (hr : Std.Symm r) {S : Set α} :
    IsAbelianSet r S ↔ (nonCommutingGraph hr).IsIndepSet S := by
  rw [isAbelianSet_iff_isClique hr, ← compl_nonCommutingGraph hr, isClique_compl]

/-! ### 2. Relative Centralizers, Centers, and Centralizer Equivalence -/

/-- The **relative centralizer** of `x` in `T` with respect to `r`: `{y ∈ T | r x y}`. -/
def relCentralizer (r : α → α → Prop) (T : Set α) (x : α) : Set α := {y ∈ T | r x y}

/-- Definitional expansion of `SimpleGraph.relCentralizer`. -/
lemma relCentralizer_def (r : α → α → Prop) (T : Set α) (x : α) :
    relCentralizer r T x = {y ∈ T | r x y} := rfl

/-- Membership characterization of `SimpleGraph.relCentralizer`. -/
@[simp, grind =]
lemma mem_relCentralizer_iff {r : α → α → Prop} {T : Set α} {x y : α} :
    y ∈ relCentralizer r T x ↔ y ∈ T ∧ r x y := Iff.rfl

/-- Every relative centralizer in `T` is a subset of `T`. -/
lemma relCentralizer_subset (r : α → α → Prop) (T : Set α) (x : α) :
    relCentralizer r T x ⊆ T := fun _ hy ↦ hy.1

/-- The **relative center** of `T` with respect to `r`: `{x ∈ T | ∀ y ∈ T, r x y}`. -/
def relCenter (r : α → α → Prop) (T : Set α) : Set α := {x ∈ T | ∀ y ∈ T, r x y}

/-- Definitional expansion of `SimpleGraph.relCenter`. -/
lemma relCenter_def (r : α → α → Prop) (T : Set α) :
    relCenter r T = {x ∈ T | ∀ y ∈ T, r x y} := rfl

/-- Membership characterization of `SimpleGraph.relCenter`. -/
@[simp, grind =]
lemma mem_relCenter_iff {r : α → α → Prop} {T : Set α} {x : α} :
    x ∈ relCenter r T ↔ x ∈ T ∧ ∀ y ∈ T, r x y := Iff.rfl

/-- Every relative center is a subset of `T`. -/
lemma relCenter_subset (r : α → α → Prop) (T : Set α) : relCenter r T ⊆ T := fun _ hx ↦ hx.1

/-- An element of `T` lies in `relCenter r T` iff its relative centralizer in `T` equals `T`. -/
lemma mem_relCenter_iff_relCentralizer_eq {r : α → α → Prop} {T : Set α} {x : α} :
    x ∈ relCenter r T ↔ x ∈ T ∧ relCentralizer r T x = T := by simp [Set.ext_iff]

/-- The relative center `relCenter r T` is an abelian set for `r`. -/
theorem isAbelianSet_relCenter (r : α → α → Prop) (T : Set α) :
    IsAbelianSet r (relCenter r T) := fun _ hx y hy _ ↦ hx.2 y hy.1

/-- Two elements `x, y` are **centralizer-equivalent** on `T` under `r` if
`relCentralizer r T x = relCentralizer r T y`. -/
def relCentralizerSim (r : α → α → Prop) (T : Set α) (x y : α) : Prop :=
  relCentralizer r T x = relCentralizer r T y

/-- Definitional expansion of `SimpleGraph.relCentralizerSim`. -/
lemma relCentralizerSim_def (r : α → α → Prop) (T : Set α) (x y : α) :
    relCentralizerSim r T x y = (relCentralizer r T x = relCentralizer r T y) := rfl

/-- Logical characterization of `SimpleGraph.relCentralizerSim`. -/
@[simp, grind =]
lemma relCentralizerSim_iff {r : α → α → Prop} {T : Set α} {x y : α} :
    relCentralizerSim r T x y ↔ relCentralizer r T x = relCentralizer r T y := Iff.rfl

/-- Pointwise characterization of `SimpleGraph.relCentralizerSim`. -/
lemma relCentralizerSim_iff_forall {r : α → α → Prop} {T : Set α} {x y : α} :
    relCentralizerSim r T x y ↔ ∀ z ∈ T, (r x z ↔ r y z) := by
  simp [relCentralizerSim_iff, Set.ext_iff]

/-- Centralizer equivalence `relCentralizerSim r T` is an equivalence relation. -/
theorem equivalence_relCentralizerSim (r : α → α → Prop) (T : Set α) :
    Equivalence (relCentralizerSim r T) where
  refl _ := rfl; symm h := h.symm; trans h₁ h₂ := h₁.trans h₂

/-! ### 3. The Non-Commuting Number and Abelian Cover Bounds -/

/-- The **non-commuting number** `nc_r(S)` of a subset `S` with respect to `r`: the supremum
of cardinalities of finite non-commuting subsets `A ⊆ S` (`0` if unbounded above). -/
noncomputable def nonCommutingNumber (r : α → α → Prop) (S : Set α) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧ A.card = n}

/-- Definitional expansion of `SimpleGraph.nonCommutingNumber`. -/
lemma nonCommutingNumber_def (r : α → α → Prop) (S : Set α) :
    nonCommutingNumber r S = sSup {n : ℕ |
      ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧ A.card = n} := rfl

private lemma zero_mem_nonCommutingCardSet (r : α → α → Prop) (S : Set α) :
    0 ∈ {n : ℕ |
      ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧ A.card = n} :=
  ⟨∅, by simp, by simp, rfl⟩

/-- When `S` is finite, cardinalities of non-commuting finsets in `S` are bounded by `S.ncard`. -/
theorem bddAbove_nonCommutingCardSet_of_finite {r : α → α → Prop} {S : Set α} (hS : S.Finite) :
    BddAbove {n : ℕ |
      ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧ A.card = n} :=
  ⟨S.ncard, fun _ ⟨_, hAS, _, hn⟩ ↦ hn ▸ by simpa using Set.ncard_le_ncard hAS hS⟩

/-- Every subset `S` admits a non-commuting finset `A ⊆ S` of card `nonCommutingNumber r S`. -/
theorem exists_finset_isNonCommutingSet_card_eq (r : α → α → Prop) (S : Set α) :
    ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧
      A.card = nonCommutingNumber r S := by
  by_cases hbdd : BddAbove {n : ℕ |
      ∃ A : Finset α, (A : Set α) ⊆ S ∧ IsNonCommutingSet r (A : Set α) ∧ A.card = n}
  · exact Nat.sSup_mem ⟨0, zero_mem_nonCommutingCardSet r S⟩ hbdd
  · rw [nonCommutingNumber_def, Nat.sSup_of_not_bddAbove hbdd]
    exact zero_mem_nonCommutingCardSet r S

/-- On finite `S`, every non-commuting finset `A ⊆ S` has `A.card ≤ nonCommutingNumber r S`. -/
theorem card_le_nonCommutingNumber_of_isNonCommutingSet {r : α → α → Prop} {S : Set α}
    (hS : S.Finite) {A : Finset α} (hAS : (A : Set α) ⊆ S) (hA : IsNonCommutingSet r (A : Set α)) :
    A.card ≤ nonCommutingNumber r S :=
  le_csSup (bddAbove_nonCommutingCardSet_of_finite hS) ⟨A, hAS, hA, rfl⟩

/-- On finite `S`, every non-commuting subset `A ⊆ S` has `A.ncard ≤ nonCommutingNumber r S`. -/
theorem ncard_le_nonCommutingNumber_of_isNonCommutingSet {r : α → α → Prop} {S A : Set α}
    (hS : S.Finite) (hAS : A ⊆ S) (hA : IsNonCommutingSet r A) :
    A.ncard ≤ nonCommutingNumber r S := by
  have hAfin : A.Finite := hS.subset hAS
  rw [← hAfin.coe_toFinset, Set.ncard_coe_finset]
  exact card_le_nonCommutingNumber_of_isNonCommutingSet hS (by simpa using hAS) (by simpa using hA)

/-- On finite `S`, `nonCommutingNumber r S ≤ S.ncard`. -/
theorem nonCommutingNumber_le_ncard {r : α → α → Prop} {S : Set α} (hS : S.Finite) :
    nonCommutingNumber r S ≤ S.ncard :=
  csSup_le' fun _ ⟨_, hAS, _, hn⟩ ↦ hn ▸ by simpa using Set.ncard_le_ncard hAS hS

/-- On a `Fintype`, `nonCommutingNumber r S ≤ Fintype.card α`. -/
theorem nonCommutingNumber_le_card [Fintype α] (r : α → α → Prop) (S : Set α) :
    nonCommutingNumber r S ≤ Fintype.card α :=
  (nonCommutingNumber_le_ncard S.toFinite).trans
    (by simpa using Set.ncard_le_ncard (Set.subset_univ S))

/-- On a finite subset `A : Finset α`, `nonCommutingNumber r (A : Set α) ≤ A.card`. -/
theorem nonCommutingNumber_le_finset_card (r : α → α → Prop) (A : Finset α) :
    nonCommutingNumber r (A : Set α) ≤ A.card := by
  simpa using nonCommutingNumber_le_ncard A.finite_toSet

/-- Monotonicity of `nonCommutingNumber` under inclusion into a finite superset. -/
theorem nonCommutingNumber_mono {r : α → α → Prop} {S T : Set α} (hST : S ⊆ T) (hT : T.Finite) :
    nonCommutingNumber r S ≤ nonCommutingNumber r T :=
  csSup_le_csSup (bddAbove_nonCommutingCardSet_of_finite hT) ⟨0, zero_mem_nonCommutingCardSet r S⟩
    fun _ ⟨A, hAS, hA, hc⟩ ↦ ⟨A, hAS.trans hST, hA, hc⟩

/-- The non-commuting number of the empty set is `0`. -/
@[simp]
theorem nonCommutingNumber_empty (r : α → α → Prop) : nonCommutingNumber r ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using nonCommutingNumber_le_ncard (r := r) Set.finite_empty)

/-- The non-commuting number of any singleton set is `1`. -/
@[simp]
theorem nonCommutingNumber_singleton (r : α → α → Prop) (x : α) :
    nonCommutingNumber r {x} = 1 := by
  refine le_antisymm
    (by simpa using nonCommutingNumber_le_ncard (r := r) (Set.finite_singleton x)) ?_
  have h1 := card_le_nonCommutingNumber_of_isNonCommutingSet (r := r)
    (Set.finite_singleton x) (A := {x}) (by simp) (by simp)
  simpa using h1

/-- On finite `S`, `nonCommutingNumber r S = 0` if and only if `S = ∅`. -/
theorem nonCommutingNumber_eq_zero_iff {r : α → α → Prop} {S : Set α} (hS : S.Finite) :
    nonCommutingNumber r S = 0 ↔ S = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ nonCommutingNumber_empty r⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  have h1 := card_le_nonCommutingNumber_of_isNonCommutingSet (r := r) hS (A := {x})
    (by simpa using hx) (by simp)
  simp [h0] at h1

/-- On finite `S`, `1 ≤ nonCommutingNumber r S` if and only if `S.Nonempty`. -/
theorem one_le_nonCommutingNumber_iff {r : α → α → Prop} {S : Set α} (hS : S.Finite) :
    1 ≤ nonCommutingNumber r S ↔ S.Nonempty := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, nonCommutingNumber_eq_zero_iff hS,
    ← Set.ne_empty_iff_nonempty]

/-- For symmetric `r` on finite `S`, `2 ≤ nonCommutingNumber r S` iff `S` has a distinct
unrelated pair. -/
theorem two_le_nonCommutingNumber_iff {r : α → α → Prop} (hr : Std.Symm r) {S : Set α}
    (hS : S.Finite) :
    2 ≤ nonCommutingNumber r S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ r x y := by
  classical
  constructor
  · intro h2
    obtain ⟨A, hAS, hAnc, hcard⟩ := exists_finset_isNonCommutingSet_card_eq r S
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨x, hAS hx, y, hAS hy, hne, hAnc x hx y hy hne⟩
  · rintro ⟨x, hx, y, hy, hne, hnr⟩
    have hsub : (({x, y} : Finset α) : Set α) ⊆ S := fun z hz ↦ by
      rcases by simpa using hz with rfl | rfl <;> assumption
    have hnc : IsNonCommutingSet r (({x, y} : Finset α) : Set α) := fun a ha b hb hab ↦ by
      rcases by simpa using ha with rfl | rfl <;> rcases by simpa using hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact hnr | exact fun hba ↦ hnr (hr.symm _ _ hba)
    simpa [Finset.card_pair hne] using card_le_nonCommutingNumber_of_isNonCommutingSet hS hsub hnc

/-- For symmetric `r` on finite nonempty `S`, `nonCommutingNumber r S = 1` iff `S` is abelian. -/
theorem nonCommutingNumber_eq_one_iff {r : α → α → Prop} (hr : Std.Symm r) {S : Set α}
    (hS : S.Finite) (hSne : S.Nonempty) :
    nonCommutingNumber r S = 1 ↔ IsAbelianSet r S := by
  have h1 : 1 ≤ nonCommutingNumber r S := (one_le_nonCommutingNumber_iff hS).mpr hSne
  rw [show nonCommutingNumber r S = 1 ↔ ¬ 2 ≤ nonCommutingNumber r S by omega,
    two_le_nonCommutingNumber_iff hr hS]
  push Not; rfl

/-- If `S` is finite and non-commuting for `r`, then `nonCommutingNumber r S = S.ncard`. -/
theorem nonCommutingNumber_eq_ncard_of_isNonCommutingSet {r : α → α → Prop} {S : Set α}
    (hS : S.Finite) (hnc : IsNonCommutingSet r S) :
    nonCommutingNumber r S = S.ncard :=
  le_antisymm (nonCommutingNumber_le_ncard hS)
    (ncard_le_nonCommutingNumber_of_isNonCommutingSet hS Set.Subset.rfl hnc)

/-- The clique number of `(nonCommutingGraph hr).induce S` equals `nonCommutingNumber r S`. -/
theorem nonCommutingGraph_induce_cliqueNum {r : α → α → Prop} (hr : Std.Symm r) (S : Set α) :
    ((nonCommutingGraph hr).induce S).cliqueNum = nonCommutingNumber r S := by
  classical
  rw [cliqueNum, nonCommutingNumber_def]
  congr 1; ext n; constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_,
      by simpa using hs.card_eq⟩
    · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at hx
      obtain ⟨y, -, rfl⟩ := hx; exact y.property
    · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
      exact (hs.isClique hu hv fun heq ↦ hne (congrArg Subtype.val heq)).2
  · rintro ⟨A, hAS, hAnc, hcard⟩
    refine ⟨A.subtype (· ∈ S), ⟨fun u hu v hv huv ↦ ?_, ?_⟩⟩
    · simp only [Finset.mem_coe, Finset.mem_subtype] at hu hv
      have huv' : (u : α) ≠ (v : α) := fun heq ↦ huv (Subtype.ext heq)
      exact ⟨huv', hAnc u.val hu v.val hv huv'⟩
    · exact (Finset.card_bij (fun u _ ↦ u.val) (fun _ hu ↦ Finset.mem_subtype.mp hu)
        (fun _ _ _ _ heq ↦ Subtype.ext heq)
        fun a ha ↦ ⟨⟨a, hAS ha⟩, Finset.mem_subtype.mpr ha, rfl⟩).trans hcard

/-- The independence number of `(commutingGraph hr).induce S` equals `nonCommutingNumber r S`. -/
theorem commutingGraph_induce_indepNum {r : α → α → Prop} (hr : Std.Symm r) (S : Set α) :
    ((commutingGraph hr).induce S).indepNum = nonCommutingNumber r S := by
  have hcompl : ((commutingGraph hr).induce S)ᶜ = (nonCommutingGraph hr).induce S := by
    ext u v; simp only [compl_adj, induce_adj, commutingGraph_adj, nonCommutingGraph_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun e ↦ hne (Subtype.ext e),
        fun hur ↦ h ⟨fun e ↦ hne (Subtype.ext e), hur⟩⟩,
      fun ⟨hne, hnr⟩ ↦ ⟨fun e ↦ hne (congrArg Subtype.val e), fun h ↦ hnr h.2⟩⟩
  rw [← cliqueNum_compl, hcompl, nonCommutingGraph_induce_cliqueNum hr S]

/-- The global clique number of `nonCommutingGraph hr` equals `nonCommutingNumber r Set.univ`. -/
theorem nonCommutingGraph_cliqueNum {r : α → α → Prop} (hr : Std.Symm r) :
    (nonCommutingGraph hr).cliqueNum = nonCommutingNumber r Set.univ := by
  rw [← nonCommutingGraph_induce_cliqueNum hr Set.univ, cliqueNum, cliqueNum]
  congr 1; ext n; constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ _ h ↦ congrArg Subtype.val h⟩,
      ⟨fun u hu v hv huv ↦ ?_, by simpa using hs.card_eq⟩⟩
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨a, ha, rfl⟩ := hu; obtain ⟨b, hb, rfl⟩ := hv
    exact hs.isClique ha hb fun e ↦ huv (Subtype.ext e)
  · rintro ⟨s, hs⟩
    refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩,
      ⟨fun x hx y hy hne ↦ ?_, by simpa using hs.card_eq⟩⟩
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    exact hs.isClique hu hv fun e ↦ hne (congrArg Subtype.val e)

/-- If `S` is covered by finitely many abelian sets `C i`, then `(commutingGraph hr).induce S`
is `(Fintype.card ι)`-clique-coverable (without assuming `S.Finite`). -/
theorem isCliqueCoverable_commutingGraph_induce_of_cover {r : α → α → Prop} (hr : Std.Symm r)
    {S : Set α} {ι : Type*} [Fintype ι] {C : ι → Set α} (hcov : S ⊆ ⋃ i, C i)
    (hab : ∀ i, IsAbelianSet r (C i)) :
    PaperLib.SimpleGraph.IsCliqueCoverable ((commutingGraph hr).induce S) (Fintype.card ι) := by
  rw [PaperLib.SimpleGraph.isCliqueCoverable_iff]
  have hex : ∀ x : S, ∃ i : ι, (x : α) ∈ C i := fun x ↦ Set.mem_iUnion.mp (hcov x.property)
  let e := Fintype.equivFin ι
  refine ⟨Coloring.mk (fun x ↦ e (Classical.choose (hex x))) fun {x y} hxy heq ↦ ?_⟩
  simp only [compl_adj, induce_adj, commutingGraph_adj] at hxy
  have hne : (x : α) ≠ (y : α) := fun h ↦ hxy.1 (Subtype.ext h)
  have hid : Classical.choose (hex x) = Classical.choose (hex y) := e.injective heq
  have hxC := Classical.choose_spec (hex x)
  have hyC : (y : α) ∈ C (Classical.choose (hex x)) := by
    rw [hid]; exact Classical.choose_spec (hex y)
  exact hxy.2 ⟨hne, hab _ x.val hxC y.val hyC hne⟩

/-- Any `k`-clique-covering of `(commutingGraph hr).induce S` bounds `nonCommutingNumber r S`
above by `k` (even without `S.Finite`). -/
theorem nonCommutingNumber_le_of_isCliqueCoverable {r : α → α → Prop} (hr : Std.Symm r)
    {S : Set α} {k : ℕ}
    (hcov : PaperLib.SimpleGraph.IsCliqueCoverable ((commutingGraph hr).induce S) k) :
    nonCommutingNumber r S ≤ k := by
  classical
  obtain ⟨c⟩ := PaperLib.SimpleGraph.isCliqueCoverable_iff.mp hcov
  refine csSup_le' ?_
  rintro n ⟨A, hAS, hAnc, rfl⟩
  let f : A → Fin k := fun a ↦ c ⟨a.val, hAS a.property⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    by_contra hne
    have hne' : (a : α) ≠ (b : α) := fun h ↦ hne (Subtype.ext h)
    have hadj : (((commutingGraph hr).induce S)ᶜ).Adj ⟨a.val, hAS a.property⟩ ⟨b.val, hAS
        b.property⟩ := by
      simp only [compl_adj, induce_adj, commutingGraph_adj]
      exact ⟨fun h ↦ hne' (congrArg (fun p : S ↦ (p : α)) h),
        fun h ↦ hAnc a.val a.property b.val b.property hne' h.2⟩
    exact c.valid hadj hab
  simpa using Fintype.card_le_of_injective f hf

/-- `nonCommutingNumber r S` is at most `(commutingGraph hr).induce S`'s clique cover number. -/
theorem coe_nonCommutingNumber_le_cliqueCoverNumber {r : α → α → Prop} (hr : Std.Symm r)
    (S : Set α) :
    (nonCommutingNumber r S : ℕ∞) ≤
      PaperLib.SimpleGraph.cliqueCoverNumber ((commutingGraph hr).induce S) := by
  by_cases htop : PaperLib.SimpleGraph.cliqueCoverNumber ((commutingGraph hr).induce S) = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk, Nat.cast_le]
    exact nonCommutingNumber_le_of_isCliqueCoverable hr
      (PaperLib.SimpleGraph.cliqueCoverNumber_le_iff_isCliqueCoverable.mp (le_of_eq hk.symm))

/-- **Abelian cover bound**: if `S` is covered by `ι`-many abelian sets, then
`nonCommutingNumber r S ≤ Fintype.card ι` (without assuming `S.Finite`). -/
theorem nonCommutingNumber_le_card_of_cover_isAbelianSet {r : α → α → Prop} {S : Set α}
    {ι : Type*} [Fintype ι] {C : ι → Set α} (hcov : S ⊆ ⋃ i, C i)
    (hab : ∀ i, IsAbelianSet r (C i)) :
    nonCommutingNumber r S ≤ Fintype.card ι := by
  classical
  refine csSup_le' ?_
  rintro n ⟨A, hAS, hAnc, rfl⟩
  have hex : ∀ a : A, ∃ i : ι, (a : α) ∈ C i := fun a ↦ Set.mem_iUnion.mp (hcov (hAS a.property))
  let f : A → ι := fun a ↦ Classical.choose (hex a)
  have hf : Function.Injective f := fun a b hfab ↦ by
    by_contra hne
    have hne' : (a : α) ≠ (b : α) := fun h ↦ hne (Subtype.ext h)
    have haC := Classical.choose_spec (hex a)
    have hbC : (b : α) ∈ C (f a) := by rw [hfab]; exact Classical.choose_spec (hex b)
    exact hAnc a.val a.property b.val b.property hne' (hab _ a.val haC b.val hbC hne')
  simpa using Fintype.card_le_of_injective f hf

end CoreDefs

/-! ### 4. Decompositions of the Non-Commuting Number -/

section Decompositions

variable {α : Type*}

/-- Subadditivity of `nonCommutingNumber` over a finite union of finite sets. -/
theorem nonCommutingNumber_iUnion_le_sum {r : α → α → Prop} {ι : Type*} [Fintype ι]
    {C : ι → Set α} (hfin : ∀ i, (C i).Finite) :
    nonCommutingNumber r (⋃ i, C i) ≤ ∑ i : ι, nonCommutingNumber r (C i) := by
  classical
  obtain ⟨A, hAU, hAnc, hcard⟩ := exists_finset_isNonCommutingSet_card_eq r (⋃ i, C i)
  have hcard_le : A.card ≤ ∑ i : ι, (A.filter (· ∈ C i)).card := by
    calc A.card = (Finset.univ.biUnion (fun i : ι ↦ A.filter (· ∈ C i))).card := by
          congr 1; ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun ha ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hAU ha); ⟨i, ha, hi⟩,
            fun ⟨_, ha, _⟩ ↦ ha⟩
      _ ≤ ∑ i : ι, (A.filter (· ∈ C i)).card := Finset.card_biUnion_le
  calc nonCommutingNumber r (⋃ i, C i) = A.card := hcard.symm
    _ ≤ ∑ i : ι, (A.filter (· ∈ C i)).card := hcard_le
    _ ≤ ∑ i : ι, nonCommutingNumber r (C i) := Finset.sum_le_sum fun i _ ↦
      card_le_nonCommutingNumber_of_isNonCommutingSet (hfin i)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (hAnc.mono fun _ hx ↦ (Finset.mem_filter.mp hx).1)

/-- **Additive decomposition**: across pairwise disjoint blocks `C i` with no cross-related pairs,
`nonCommutingNumber r S = ∑ i, nonCommutingNumber r (C i)`. -/
theorem nonCommutingNumber_eq_sum_of_nonCommutingDecomp {r : α → α → Prop} {ι : Type*} [Fintype ι]
    {S : Set α} {C : ι → Set α} (hS : S.Finite) (hU : S = ⋃ i, C i)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hnot : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ r x y) :
    nonCommutingNumber r S = ∑ i : ι, nonCommutingNumber r (C i) := by
  classical
  refine le_antisymm (hU ▸ nonCommutingNumber_iUnion_le_sum
    fun i ↦ hS.subset (hU ▸ Set.subset_iUnion C i)) ?_
  choose A hAC hAnc hAcard using fun i ↦ exists_finset_isNonCommutingSet_card_eq r (C i)
  let U : Finset α := Finset.univ.biUnion A
  have hUdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ hxi hxj ↦
      Set.disjoint_left.mp (hdisj hij) (hAC i hxi) (hAC j hxj)
  have hUS : (U : Set α) ⊆ S := fun x hx ↦ by
    obtain ⟨i, hi⟩ := by simpa [U] using hx
    exact hU ▸ Set.mem_iUnion.mpr ⟨i, hAC i hi⟩
  have hUnc : IsNonCommutingSet r (U : Set α) := fun x hx y hy hne ↦ by
    obtain ⟨i, hxi⟩ := by simpa [U] using hx
    obtain ⟨j, hyj⟩ := by simpa [U] using hy
    rcases eq_or_ne i j with rfl | hij
    · exact hAnc i x hxi y hyj hne
    · exact hnot i j hij x (hAC i hxi) y (hAC j hyj)
  have hUcard : U.card = ∑ i : ι, nonCommutingNumber r (C i) := by
    rw [Finset.card_biUnion hUdisj]; exact Finset.sum_congr rfl fun i _ ↦ hAcard i
  exact hUcard ▸ card_le_nonCommutingNumber_of_isNonCommutingSet hS hUS hUnc

/-- Under a non-commuting decomposition into nonempty blocks, `Fintype.card ι` is a lower bound
for `nonCommutingNumber r S`. -/
theorem card_le_nonCommutingNumber_of_nonCommutingDecomp {r : α → α → Prop} {ι : Type*}
    [Fintype ι] {S : Set α} {C : ι → Set α} (hS : S.Finite) (hU : S = ⋃ i, C i)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hnot : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ r x y)
    (hne : ∀ i, (C i).Nonempty) :
    Fintype.card ι ≤ nonCommutingNumber r S := by
  rw [nonCommutingNumber_eq_sum_of_nonCommutingDecomp hS hU hdisj hnot]
  calc Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i : ι, nonCommutingNumber r (C i) := Finset.sum_le_sum fun i _ ↦
      (one_le_nonCommutingNumber_iff (hS.subset (hU ▸ Set.subset_iUnion C i))).mpr (hne i)

/-- Binary additive decomposition across disjoint blocks with no cross-related pairs. -/
theorem nonCommutingNumber_union_eq_add_of_pairwise_not_rel {r : α → α → Prop} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) (hdisj : Disjoint A B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬ r x y) (hBA : ∀ y ∈ B, ∀ x ∈ A, ¬ r y x) :
    nonCommutingNumber r (A ∪ B) = nonCommutingNumber r A + nonCommutingNumber r B := by
  let C : Bool → Set α := fun b ↦ cond b A B
  have hU : A ∪ B = ⋃ b : Bool, C b := by ext x; simp [C, Bool.exists_bool, or_comm]
  have hCdisj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne | exact hdisj.symm | exact hdisj
  have hCnot : ∀ i j : Bool, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬ r x y := fun i j hij x hx y hy ↦ by
    cases i <;> cases j <;> first
      | exact absurd rfl hij | exact hBA x hx y hy | exact hAB x hx y hy
  rw [nonCommutingNumber_eq_sum_of_nonCommutingDecomp (hA.union hB) hU hCdisj hCnot]
  simp [C]

/-- **Supremum decomposition**: if `S = ⋃ i, C i` is a finite union of finite non-commuting blocks
whose distinct blocks cross-relate, then
`nonCommutingNumber r S = Finset.univ.sup (fun i ↦ (C i).ncard)`. -/
theorem nonCommutingNumber_eq_sup_of_pairwise_rel {r : α → α → Prop} {ι : Type*} [Fintype ι]
    {S : Set α} {C : ι → Set α} (hU : S = ⋃ i, C i) (hfin : ∀ i, (C i).Finite)
    (hnc : ∀ i, IsNonCommutingSet r (C i))
    (hrel : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, r x y) :
    nonCommutingNumber r S = Finset.univ.sup (fun i ↦ (C i).ncard) := by
  have hS : S.Finite := hU ▸ Set.finite_iUnion hfin
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦
    ncard_le_nonCommutingNumber_of_isNonCommutingSet hS (hU ▸ Set.subset_iUnion C i) (hnc i))
  refine csSup_le' ?_
  rintro n ⟨A, hAS, hAnc, rfl⟩
  by_cases hAne : A.Nonempty
  · obtain ⟨a, ha⟩ := hAne
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU ▸ hAS ha)
    have hAC : (A : Set α) ⊆ C i₀ := fun b hb ↦ by
      by_cases hab : a = b
      · exact hab ▸ hi₀
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU ▸ hAS hb)
        rcases eq_or_ne i₀ j with rfl | hij
        · exact hj
        · exact absurd (hrel i₀ j hij a hi₀ b hj) (hAnc a ha b hb hab)
    exact (by simpa using Set.ncard_le_ncard hAC (hfin i₀) : A.card ≤ (C i₀).ncard).trans
      (Finset.le_sup (f := fun i ↦ (C i).ncard) (Finset.mem_univ i₀))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty]; exact Nat.zero_le _

/-- Under the hypotheses of `nonCommutingNumber_eq_sup_of_pairwise_rel` with `[Nonempty ι]`,
some block `C i` attains `nonCommutingNumber r S`. -/
theorem exists_ncard_eq_nonCommutingNumber_of_pairwise_rel {r : α → α → Prop} {ι : Type*}
    [Finite ι] [Nonempty ι] {S : Set α} {C : ι → Set α} (hU : S = ⋃ i, C i)
    (hfin : ∀ i, (C i).Finite) (hnc : ∀ i, IsNonCommutingSet r (C i))
    (hrel : ∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, r x y) :
    ∃ i : ι, (C i).ncard = nonCommutingNumber r S := by
  have := Fintype.ofFinite ι
  rw [nonCommutingNumber_eq_sup_of_pairwise_rel hU hfin hnc hrel]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i ↦ (C i).ncard)
  exact ⟨i, hi.symm⟩

end Decompositions

/-! ### 5. Isomorphism, Anti-Isomorphism, and Group Commutation Bridges -/

section Invariance

variable {α β : Type*}

/-- **Isomorphism invariance**: any injection on `S` preserving and reflecting `r` preserves
`nonCommutingNumber`. -/
theorem nonCommutingNumber_image_of_injOn {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {f : α → β} {S : Set α} (hinj : Set.InjOn f S)
    (hrel : ∀ x ∈ S, ∀ y ∈ S, r₁ x y ↔ r₂ (f x) (f y)) :
    nonCommutingNumber r₁ S = nonCommutingNumber r₂ (f '' S) := by
  classical
  rw [nonCommutingNumber_def, nonCommutingNumber_def]
  congr 1; ext n; constructor
  · rintro ⟨A, hAS, hAnc, rfl⟩
    refine ⟨A.image f, by simpa using Set.image_mono hAS, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_,
      Finset.card_image_of_injOn (hinj.mono hAS)⟩
    rcases Finset.mem_image.mp (by simpa using hb₁) with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp (by simpa using hb₂) with ⟨a₂, ha₂, rfl⟩
    exact fun hr2 ↦ hAnc a₁ ha₁ a₂ ha₂ (fun heq ↦ hne (congrArg f heq))
      ((hrel a₁ (hAS ha₁) a₂ (hAS ha₂)).mpr hr2)
  · rintro ⟨B, hBfS, hBnc, rfl⟩
    have hex : ∀ b : B, ∃ a ∈ S, f a = b.val := fun b ↦ hBfS b.property
    let g : B → α := fun b ↦ Classical.choose (hex b)
    have hgS : ∀ b : B, g b ∈ S := fun b ↦ (Classical.choose_spec (hex b)).1
    have hgf : ∀ b : B, f (g b) = b.val := fun b ↦ (Classical.choose_spec (hex b)).2
    have hginj : Function.Injective g := fun b₁ b₂ heq ↦
      Subtype.ext (by rw [← hgf b₁, ← hgf b₂, heq])
    refine ⟨B.attach.image g, fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ hne ↦ ?_,
      by rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at ha
      rcases ha with ⟨b, hb, rfl⟩; exact hgS ⟨b, hb⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at ha₁ ha₂
      rcases ha₁ with ⟨b₁, hb₁, rfl⟩; rcases ha₂ with ⟨b₂, hb₂, rfl⟩
      have hnr2 : ¬ r₂ (f (g ⟨b₁, hb₁⟩)) (f (g ⟨b₂, hb₂⟩)) := by
        rw [hgf ⟨b₁, hb₁⟩, hgf ⟨b₂, hb₂⟩]
        exact hBnc b₁ hb₁ b₂ hb₂ fun heq ↦ hne (congrArg g (Subtype.ext heq))
      exact fun hr1 ↦ hnr2 ((hrel (g ⟨b₁, hb₁⟩) (hgS _) (g ⟨b₂, hb₂⟩) (hgS _)).mp hr1)

/-- **Anti-isomorphism invariance**: for symmetric `r₂`, any injection on `S` swapping arguments
preserves `nonCommutingNumber`. -/
theorem nonCommutingNumber_image_of_anti {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (hr₂ : Std.Symm r₂) {f : α → β} {S : Set α} (hinj : Set.InjOn f S)
    (hrel : ∀ x ∈ S, ∀ y ∈ S, r₁ x y ↔ r₂ (f y) (f x)) :
    nonCommutingNumber r₁ S = nonCommutingNumber r₂ (f '' S) :=
  nonCommutingNumber_image_of_injOn hinj fun x hx y hy ↦
    (hrel x hx y hy).trans ⟨fun h ↦ hr₂.symm _ _ h, fun h ↦ hr₂.symm _ _ h⟩

section MulAndGroup

variable {G H : Type*}

/-- Multiplicative equivalences preserve `nonCommutingNumber Commute`. -/
theorem nonCommutingNumber_commute_map_mulEquiv [Mul G] [Mul H] (e : G ≃* H) (S : Set G) :
    nonCommutingNumber Commute S = nonCommutingNumber Commute (e '' S) :=
  nonCommutingNumber_image_of_injOn e.injective.injOn fun _ _ _ _ ↦
    ⟨fun h ↦ by simp only [Commute, SemiconjBy, ← map_mul, h.eq],
      fun h ↦ e.injective (by simpa only [Commute, SemiconjBy, map_mul] using h)⟩

/-- Global `nonCommutingNumber Commute` is preserved under multiplicative equivalences. -/
theorem nonCommutingNumber_commute_univ_mulEquiv [Mul G] [Mul H] (e : G ≃* H) :
    nonCommutingNumber Commute (Set.univ : Set G) =
      nonCommutingNumber Commute (Set.univ : Set H) := by
  rw [nonCommutingNumber_commute_map_mulEquiv e, Set.image_univ_of_surjective e.surjective]

/-- Multiplicative anti-equivalences (modeled via `G ≃* Hᵐᵒᵖ`) preserve
`nonCommutingNumber Commute`. -/
theorem nonCommutingNumber_commute_image_of_antiMulEquiv [Mul G] [Mul H] (e : G ≃* Hᵐᵒᵖ)
    (S : Set G) :
    nonCommutingNumber Commute S =
      nonCommutingNumber Commute ((MulOpposite.unop ∘ e) '' S) := by
  refine nonCommutingNumber_image_of_anti inferInstance
    (MulOpposite.unop_injective.comp e.injective).injOn fun x _ y _ ↦ ?_
  simp only [Function.comp_apply, Commute, SemiconjBy]
  refine ⟨fun h ↦ ?_, fun h ↦ e.injective (MulOpposite.unop_injective ?_)⟩
  · have he : e x * e y = e y * e x := by rw [← map_mul, h, map_mul]
    simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop he
  · simpa [MulOpposite.unop_mul] using h

/-- Global `nonCommutingNumber Commute` is preserved under `G ≃* Hᵐᵒᵖ`. -/
theorem nonCommutingNumber_commute_univ_of_antiMulEquiv [Mul G] [Mul H] (e : G ≃* Hᵐᵒᵖ) :
    nonCommutingNumber Commute (Set.univ : Set G) =
      nonCommutingNumber Commute (Set.univ : Set H) := by
  rw [nonCommutingNumber_commute_image_of_antiMulEquiv e,
    Set.image_univ_of_surjective (MulOpposite.unop_surjective.comp e.surjective)]

/-- Inversion on a group preserves `nonCommutingNumber Commute` of any subset. -/
theorem nonCommutingNumber_commute_image_inv [Group G] (S : Set G) :
    nonCommutingNumber Commute (Inv.inv '' S) = nonCommutingNumber Commute S := by
  refine (nonCommutingNumber_image_of_anti inferInstance inv_injective.injOn
    fun x _ y _ ↦ ?_).symm
  simp only [Commute, SemiconjBy, ← mul_inv_rev, inv_inj]

/-- In a group `G`, `relCentralizer Commute Set.univ x` equals
`(Subgroup.centralizer {x} : Set G)`. -/
theorem relCentralizer_commute_univ_eq_centralizer [Group G] (x : G) :
    relCentralizer Commute Set.univ x = (Subgroup.centralizer {x} : Set G) := by
  ext y
  simp only [mem_relCentralizer_iff, Set.mem_univ, true_and, SetLike.mem_coe,
    Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy, eq_comm]

/-- In a group `G`, `relCenter Commute Set.univ` equals `(Subgroup.center G : Set G)`. -/
theorem relCenter_commute_univ_eq_center [Group G] :
    relCenter Commute Set.univ = (Subgroup.center G : Set G) := by
  ext x
  simp only [mem_relCenter_iff, Set.mem_univ, forall_true_left, true_and, SetLike.mem_coe,
    Subgroup.mem_center_iff, Commute, SemiconjBy, eq_comm]

/-- In a group `G`, `relCentralizerSim Commute Set.univ x y` iff
`Subgroup.centralizer {x} = Subgroup.centralizer {y}`. -/
theorem relCentralizerSim_commute_univ_iff [Group G] {x y : G} :
    relCentralizerSim Commute Set.univ x y ↔
      Subgroup.centralizer {x} = Subgroup.centralizer {y} := by
  rw [relCentralizerSim_iff, relCentralizer_commute_univ_eq_centralizer,
    relCentralizer_commute_univ_eq_centralizer, SetLike.coe_set_eq]

/-- A subgroup `H ≤ G` is an abelian set for `Commute` if and only if `H` is commutative. -/
theorem isAbelianSet_commute_subgroup_iff [Group G] (H : Subgroup G) :
    IsAbelianSet Commute (H : Set G) ↔ IsMulCommutative H := by
  rw [← Subgroup.le_centralizer_iff_isMulCommutative, le_iff_mem_imp_mem]
  constructor
  · intro h x hx y hy; by_cases hxy : y = x
    · subst hxy; rfl
    · exact (h y hy x hx hxy).eq
  · exact fun h _ hx y hy _ ↦ (h hx y hy).symm

end MulAndGroup

end Invariance

/-! ### 6. Centralizer Equivalence Reduction and Abelian-Complement Inequality -/

section CentralizerReduction

variable {α : Type*}

/-- On a reflexive subset `S ⊆ T`, centralizer equivalence on `T` automatically implies `r`. -/
theorem relCentralizerSim_imp_of_reflOn {r : α → α → Prop} {S T : Set α} (hST : S ⊆ T)
    (hrefl : ∀ x ∈ S, r x x) :
    ∀ x ∈ S, ∀ y ∈ S, relCentralizerSim r T x y → x ≠ y → r x y := fun _ _ y hy hsim _ ↦ by
  have hy_mem : y ∈ relCentralizer r T y := ⟨hST hy, hrefl y hy⟩
  rw [← hsim] at hy_mem; exact hy_mem.2

/-- Every centralizer-equivalence class `{y ∈ S | relCentralizerSim r T y x}` is abelian under
`hr_sim`. -/
theorem isAbelianSet_relCentralizerClass {r : α → α → Prop} {S T : Set α}
    (hr_sim : ∀ x ∈ S, ∀ y ∈ S, relCentralizerSim r T x y → x ≠ y → r x y) (x : α) :
    IsAbelianSet r {y ∈ S | relCentralizerSim r T y x} :=
  fun y₁ hy₁ y₂ hy₂ hne ↦ hr_sim y₁ hy₁.1 y₂ hy₂.1 (hy₁.2.trans hy₂.2.symm) hne

/-- For symmetric `r`, centralizer equivalence on `T` makes `r` invariant under class
replacement for elements in `T`. -/
theorem rel_iff_of_relCentralizerSim {r : α → α → Prop} (hr : Std.Symm r) {T : Set α}
    {x₁ x₂ y₁ y₂ : α} (hx₂ : x₂ ∈ T) (hy₁ : y₁ ∈ T)
    (h₁ : relCentralizerSim r T x₁ y₁) (h₂ : relCentralizerSim r T x₂ y₂) :
    r x₁ x₂ ↔ r y₁ y₂ := by
  have hx12 : r x₁ x₂ ↔ r y₁ x₂ := by simpa [hx₂] using Set.ext_iff.mp h₁ x₂
  have hy21 : r x₂ y₁ ↔ r y₂ y₁ := by simpa [hy₁] using Set.ext_iff.mp h₂ y₁
  calc r x₁ x₂ ↔ r y₁ x₂ := hx12
    _ ↔ r x₂ y₁ := ⟨fun h ↦ hr.symm _ _ h, fun h ↦ hr.symm _ _ h⟩
    _ ↔ r y₂ y₁ := hy21
    _ ↔ r y₁ y₂ := ⟨fun h ↦ hr.symm _ _ h, fun h ↦ hr.symm _ _ h⟩

/-- Any bijection between two subsets of `S ⊆ T` matching `relCentralizerSim r T`-classes
preserves and reflects symmetric `r`. -/
theorem rel_iff_of_equiv_relCentralizerSim {r : α → α → Prop} (hr : Std.Symm r)
    {S T X Y : Set α} (hST : S ⊆ T) (hXS : X ⊆ S) (hYS : Y ⊆ S) (e : X ≃ Y)
    (he : ∀ x : X, relCentralizerSim r T x.val (e x).val) :
    ∀ x₁ x₂ : X, r x₁.val x₂.val ↔ r (e x₁).val (e x₂).val :=
  fun x₁ x₂ ↦ rel_iff_of_relCentralizerSim hr (hST (hXS x₂.property)) (hST (hYS (e x₁).property))
    (he x₁) (he x₂)

/-- Canonical bijection between two exact representative sets `X, Y ⊆ S` of `relCentralizerSim r T`
classes meeting `S`. -/
noncomputable def repSetEquiv {r : α → α → Prop} {S T X Y : Set α} (hXS : X ⊆ S) (hYS : Y ⊆ S)
    (hX : ∀ s ∈ S, ∃! x ∈ X, relCentralizerSim r T s x)
    (hY : ∀ s ∈ S, ∃! y ∈ Y, relCentralizerSim r T s y) : X ≃ Y where
  toFun x := ⟨Classical.choose (hY x.val (hXS x.property)), (Classical.choose_spec (hY x.val
      (hXS x.property))).1.1⟩
  invFun y := ⟨Classical.choose (hX y.val (hYS y.property)), (Classical.choose_spec (hX y.val
      (hYS y.property))).1.1⟩
  left_inv x := by
    apply Subtype.ext; dsimp only; let hy := hY x.val (hXS x.property)
    exact (Classical.choose_spec (hX _ (hYS (Classical.choose_spec hy).1.1))).2 x.val
      ⟨x.property, (Classical.choose_spec hy).1.2.symm⟩ |>.symm
  right_inv y := by
    apply Subtype.ext; dsimp only; let hx := hX y.val (hYS y.property)
    exact (Classical.choose_spec (hY _ (hXS (Classical.choose_spec hx).1.1))).2 y.val
      ⟨y.property, (Classical.choose_spec hx).1.2.symm⟩ |>.symm

/-- Each element `x : X` is centralizer-equivalent to `repSetEquiv hXS hYS hX hY x`. -/
theorem repSetEquiv_spec {r : α → α → Prop} {S T X Y : Set α} (hXS : X ⊆ S) (hYS : Y ⊆ S)
    (hX : ∀ s ∈ S, ∃! x ∈ X, relCentralizerSim r T s x)
    (hY : ∀ s ∈ S, ∃! y ∈ Y, relCentralizerSim r T s y) (x : X) :
    relCentralizerSim r T x.val (repSetEquiv hXS hYS hX hY x).val :=
  (Classical.choose_spec (hY x.val (hXS x.property))).1.2

/-- `repSetEquiv` between two exact representative sets preserves and reflects symmetric `r`. -/
theorem repSetEquiv_rel_iff {r : α → α → Prop} (hr : Std.Symm r) {S T X Y : Set α}
    (hST : S ⊆ T) (hXS : X ⊆ S) (hYS : Y ⊆ S)
    (hX : ∀ s ∈ S, ∃! x ∈ X, relCentralizerSim r T s x)
    (hY : ∀ s ∈ S, ∃! y ∈ Y, relCentralizerSim r T s y) (x₁ x₂ : X) :
    r x₁.val x₂.val ↔ r (repSetEquiv hXS hYS hX hY x₁).val (repSetEquiv hXS hYS hX hY x₂).val :=
  rel_iff_of_equiv_relCentralizerSim hr hST hXS hYS (repSetEquiv hXS hYS hX hY)
    (repSetEquiv_spec hXS hYS hX hY) x₁ x₂

/-- **Centralizer equivalence reduction**: for symmetric `r`, if `S ⊆ T` satisfies `hr_sim` and
`X ⊆ S` meets every `relCentralizerSim r T`-class of `S`, then
`nonCommutingNumber r S = nonCommutingNumber r X`. -/
theorem nonCommutingNumber_eq_of_isRepSet {r : α → α → Prop} (hr : Std.Symm r)
    {S T X : Set α} (hST : S ⊆ T)
    (hr_sim : ∀ x ∈ S, ∀ y ∈ S, relCentralizerSim r T x y → x ≠ y → r x y)
    (hXS : X ⊆ S) (hrep : ∀ s ∈ S, ∃ x ∈ X, relCentralizerSim r T s x) :
    nonCommutingNumber r S = nonCommutingNumber r X := by
  classical
  rw [nonCommutingNumber_def, nonCommutingNumber_def]
  congr 1; ext n; constructor
  · rintro ⟨A, hAS, hAnc, rfl⟩
    let g : A → α := fun a ↦ Classical.choose (hrep a.val (hAS a.property))
    have hgX : ∀ a : A, g a ∈ X := fun a ↦ (Classical.choose_spec (hrep a.val (hAS a.property))).1
    have hgsim : ∀ a : A, relCentralizerSim r T a.val (g a) := fun a ↦
      (Classical.choose_spec (hrep a.val (hAS a.property))).2
    have hginj : Function.Injective g := fun a₁ a₂ heq ↦ by
      by_contra hne
      have hne' : (a₁ : α) ≠ (a₂ : α) := fun h ↦ hne (Subtype.ext h)
      exact hAnc a₁.val a₁.property a₂.val a₂.property hne'
        (hr_sim a₁.val (hAS a₁.property) a₂.val (hAS a₂.property) ((hgsim a₁).trans (heq ▸
            (hgsim a₂).symm)) hne')
    refine ⟨A.attach.image g, fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_,
      by rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hx
      rcases hx with ⟨a, ha, rfl⟩; exact hgX ⟨a, ha⟩
    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hx hy
      rcases hx with ⟨a₁, ha₁, rfl⟩; rcases hy with ⟨a₂, ha₂, rfl⟩
      have hane : a₁ ≠ a₂ := fun h ↦ hne (congrArg g (Subtype.ext h))
      have hiff := rel_iff_of_relCentralizerSim hr (hST (hAS ha₂)) (hST (hXS (hgX ⟨a₁, ha₁⟩)))
        (hgsim ⟨a₁, ha₁⟩) (hgsim ⟨a₂, ha₂⟩)
      exact fun hrxy ↦ hAnc a₁ ha₁ a₂ ha₂ hane (hiff.mpr hrxy)
  · rintro ⟨B, hBX, hBnc, rfl⟩; exact ⟨B, hBX.trans hXS, hBnc, rfl⟩

/-- **Group centralizer reduction**: for any `S` in a group `G`, if `X ⊆ S` meets every
`Subgroup.centralizer {s}`-class of `S`, then
`nonCommutingNumber Commute S = nonCommutingNumber Commute X`. -/
theorem nonCommutingNumber_commute_eq_of_centralizer_repSet {G : Type*} [Group G]
    {S X : Set G} (hXS : X ⊆ S)
    (hrep : ∀ s ∈ S, ∃ x ∈ X, Subgroup.centralizer {s} = Subgroup.centralizer {x}) :
    nonCommutingNumber Commute S = nonCommutingNumber Commute X := by
  refine nonCommutingNumber_eq_of_isRepSet inferInstance (Set.subset_univ S)
    (relCentralizerSim_imp_of_reflOn (Set.subset_univ S) fun x _ ↦ Commute.refl x) hXS ?_
  intro s hs; obtain ⟨x, hx, heq⟩ := hrep s hs
  exact ⟨x, hx, relCentralizerSim_commute_univ_iff.mpr heq⟩

/-- **One-sided abelian-complement inequality**: if `T` is finite, `S ⊆ T`, and `T \ S` is
abelian for `r`, then `nonCommutingNumber r T - 1 ≤ nonCommutingNumber r S ≤
nonCommutingNumber r T`. -/
theorem nonCommutingNumber_sub_one_le_sdiff_of_isAbelianSet {r : α → α → Prop} {S T : Set α}
    (hT : T.Finite) (hST : S ⊆ T) (hab : IsAbelianSet r (T \ S)) :
    nonCommutingNumber r T - 1 ≤ nonCommutingNumber r S ∧
      nonCommutingNumber r S ≤ nonCommutingNumber r T := by
  classical
  refine ⟨?_, nonCommutingNumber_mono hST hT⟩
  obtain ⟨A, hAT, hAnc, hcard⟩ := exists_finset_isNonCommutingSet_card_eq r T
  have hCsub : (A.filter (· ∉ S)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    by_contra hne
    have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
    exact hAnc x hx'.1 y hy'.1 hne (hab x ⟨hAT hx'.1, hx'.2⟩ y ⟨hAT hy'.1, hy'.2⟩ hne)
  have hpart := Finset.card_filter_add_card_filter_not (fun x ↦ x ∈ S) (s := A)
  have hBle : (A.filter (· ∈ S)).card ≤ nonCommutingNumber r S :=
    card_le_nonCommutingNumber_of_isNonCommutingSet (hT.subset hST)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (hAnc.mono fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  omega

/-- Finite-group specialization of `nonCommutingNumber_sub_one_le_sdiff_of_isAbelianSet` to
`T = Set.univ` when `Sᶜ` is abelian. -/
theorem nonCommutingNumber_commute_sub_one_le_of_isAbelianSet_compl {G : Type*} [Group G]
    [Finite G] {S : Set G} (hab : IsAbelianSet Commute Sᶜ) :
    nonCommutingNumber Commute (Set.univ : Set G) - 1 ≤ nonCommutingNumber Commute S ∧
      nonCommutingNumber Commute S ≤ nonCommutingNumber Commute (Set.univ : Set G) := by
  refine nonCommutingNumber_sub_one_le_sdiff_of_isAbelianSet Set.finite_univ (Set.subset_univ S) ?_
  simpa [Set.sdiff_eq_compl_inter] using hab

end CentralizerReduction

/-! ### 7. Concrete Non-trivial Witnesses -/

section Witnesses

private lemma permFinThree_cases :
    ∀ σ : Equiv.Perm (Fin 3),
      σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        σ = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ ∨
        σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  decide

private def permFinThreeAbelianCover : Fin 4 → Set (Equiv.Perm (Fin 3))
  | 0 => {1, Equiv.swap 0 1 * Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹}
  | 1 => {1, Equiv.swap 0 1}
  | 2 => {1, Equiv.swap 0 2}
  | 3 => {1, Equiv.swap 1 2}

private lemma permFinThree_abelianCover_isAbelian (i : Fin 4) :
    IsAbelianSet Commute (permFinThreeAbelianCover i) := by
  intro x hx y hy _; fin_cases i
  · simp only [permFinThreeAbelianCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact Commute.refl _ | exact Commute.one_left _ | exact Commute.one_right _ |
        exact Commute.inv_right (Commute.refl _)
  all_goals
    simp only [permFinThreeAbelianCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Commute.refl]

private lemma permFinThree_witness_pairs :
    let t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let t12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) := t01 * t12
    ({t01, t02, t12, c} : Finset (Equiv.Perm (Fin 3))).card = 4 ∧
      t01 * t02 ≠ t02 * t01 ∧ t01 * t12 ≠ t12 * t01 ∧ t01 * c ≠ c * t01 ∧
      t02 * t12 ≠ t12 * t02 ∧ t02 * c ≠ c * t02 ∧ t12 * c ≠ c * t12 := by
  decide

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) has non-commuting number `4`. -/
theorem nonCommutingNumber_commute_perm_fin_three :
    nonCommutingNumber Commute (Set.univ : Set (Equiv.Perm (Fin 3))) = 4 := by
  refine le_antisymm ?_ ?_
  · have hcov : (Set.univ : Set (Equiv.Perm (Fin 3))) ⊆
        ⋃ i : Fin 4, permFinThreeAbelianCover i := fun σ _ ↦ by
      rcases permFinThree_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Set.mem_iUnion.mpr ⟨0, by simp [permFinThreeAbelianCover]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [permFinThreeAbelianCover]⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [permFinThreeAbelianCover]⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simp [permFinThreeAbelianCover]⟩
      · exact Set.mem_iUnion.mpr ⟨2, by simp [permFinThreeAbelianCover]⟩
      · exact Set.mem_iUnion.mpr ⟨3, by simp [permFinThreeAbelianCover]⟩
    simpa using nonCommutingNumber_le_card_of_cover_isAbelianSet hcov
      permFinThree_abelianCover_isAbelian
  · let t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let t12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) := t01 * t12
    let A : Finset (Equiv.Perm (Fin 3)) := {t01, t02, t12, c}
    obtain ⟨hcard, h12, h13, h14, h23, h24, h34⟩ := permFinThree_witness_pairs
    have hnc : IsNonCommutingSet Commute (A : Set (Equiv.Perm (Fin 3))) := fun x hx y hy hne ↦ by
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact h12 | exact h13 | exact h14 |
          exact h23 | exact h24 | exact h34 | exact fun h ↦ h12 h.symm |
          exact fun h ↦ h13 h.symm | exact fun h ↦ h14 h.symm | exact fun h ↦ h23 h.symm |
          exact fun h ↦ h24 h.symm | exact fun h ↦ h34 h.symm
    calc 4 = A.card := hcard.symm
      _ ≤ nonCommutingNumber Commute (Set.univ : Set (Equiv.Perm (Fin 3))) :=
        card_le_nonCommutingNumber_of_isNonCommutingSet Set.finite_univ (Set.subset_univ _) hnc

/-- Determinant-unit symmetric relation on `Fin 2 → ZMod 3`: `u 0 * v 1 - u 1 * v 0 = ±1`. -/
def zmodThreeDetUnitRel (u v : Fin 2 → ZMod 3) : Prop :=
  u 0 * v 1 - u 1 * v 0 = 1 ∨ u 0 * v 1 - u 1 * v 0 = -1

/-- Definitional expansion of `SimpleGraph.zmodThreeDetUnitRel`. -/
lemma zmodThreeDetUnitRel_def (u v : Fin 2 → ZMod 3) :
    zmodThreeDetUnitRel u v = (u 0 * v 1 - u 1 * v 0 = 1 ∨ u 0 * v 1 - u 1 * v 0 = -1) := rfl

/-- Logical characterization of `SimpleGraph.zmodThreeDetUnitRel`. -/
@[simp, grind =]
lemma zmodThreeDetUnitRel_iff {u v : Fin 2 → ZMod 3} :
    zmodThreeDetUnitRel u v ↔ u 0 * v 1 - u 1 * v 0 = 1 ∨ u 0 * v 1 - u 1 * v 0 = -1 := Iff.rfl

/-- `zmodThreeDetUnitRel` is symmetric. -/
theorem symmetric_zmodThreeDetUnitRel : Std.Symm zmodThreeDetUnitRel where
  symm u v huv := by
    have hskew : v 0 * u 1 - v 1 * u 0 = -(u 0 * v 1 - u 1 * v 0) := by ring
    rw [zmodThreeDetUnitRel_iff, hskew]
    rcases huv with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, neg_neg])

/-- Every vector `v : Fin 2 → ZMod 3` and `-v` share the same relative centralizer in any `T`. -/
theorem relCentralizerSim_zmodThreeDetUnitRel_neg (T : Set (Fin 2 → ZMod 3))
    (v : Fin 2 → ZMod 3) :
    relCentralizerSim zmodThreeDetUnitRel T v (-v) := by
  rw [relCentralizerSim_iff_forall]
  intro w _
  have hneg : (-v) 0 * w 1 - (-v) 1 * w 0 = -(v 0 * w 1 - v 1 * w 0) := by
    simp only [Pi.neg_apply]; ring
  simp only [zmodThreeDetUnitRel_iff, hneg]
  constructor <;> rintro (h | h)
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])
  · exact Or.inr (by rw [← h, neg_neg])
  · exact Or.inl (by rw [← neg_neg (v 0 * w 1 - v 1 * w 0), h, neg_neg])

/-- `e₀ = (1, 0) : Fin 2 → ZMod 3` and `-e₀` are distinct and unrelated under
`zmodThreeDetUnitRel`. -/
theorem not_zmodThreeDetUnitRel_basis_neg :
    let e₀ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
    e₀ ≠ -e₀ ∧ ¬ zmodThreeDetUnitRel e₀ (-e₀) := by
  intro e₀; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0; revert h0; decide
  · simp only [zmodThreeDetUnitRel_iff, e₀, Pi.neg_apply] at h; revert h; decide

/-- Without `hr_sim` (or reflexivity), `nonCommutingNumber` drops from `2` on `{e₀, -e₀}` to `1`
on the representative singleton `{e₀}` for `zmodThreeDetUnitRel`. -/
theorem nonCommutingNumber_zmodThreeDetUnitRel_basis_pair :
    let e₀ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
    nonCommutingNumber zmodThreeDetUnitRel ({e₀, -e₀} : Set (Fin 2 → ZMod 3)) = 2 ∧
      nonCommutingNumber zmodThreeDetUnitRel ({e₀} : Set (Fin 2 → ZMod 3)) = 1 := by
  intro e₀
  obtain ⟨hne, hnr⟩ := not_zmodThreeDetUnitRel_basis_neg
  refine ⟨?_, nonCommutingNumber_singleton _ _⟩
  have hnc : IsNonCommutingSet zmodThreeDetUnitRel ({e₀, -e₀} : Set (Fin 2 → ZMod 3)) := by
    intro a ha b hb hab
    rcases by simpa using ha with rfl | rfl <;> rcases by simpa using hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact hnr |
        exact fun hba ↦ hnr (symmetric_zmodThreeDetUnitRel.symm _ _ hba)
  rw [nonCommutingNumber_eq_ncard_of_isNonCommutingSet ((Set.finite_singleton (-e₀)).insert e₀) hnc,
    show ({e₀, -e₀} : Set (Fin 2 → ZMod 3)) = (({e₀, -e₀} : Finset (Fin 2 → ZMod 3)) :
      Set (Fin 2 → ZMod 3)) by simp, Set.ncard_coe_finset, Finset.card_pair hne]

/-- Combined non-reflexive counterexample witness on `Fin 2 → ZMod 3` for
`zmodThreeDetUnitRel`. -/
theorem zmodThreeDetUnitRel_witness :
    Std.Symm zmodThreeDetUnitRel ∧
      (∀ T (v : Fin 2 → ZMod 3), relCentralizerSim zmodThreeDetUnitRel T v (-v)) ∧
      (let e₀ : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
       e₀ ≠ -e₀ ∧ ¬ zmodThreeDetUnitRel e₀ (-e₀) ∧
         nonCommutingNumber zmodThreeDetUnitRel ({e₀, -e₀} : Set (Fin 2 → ZMod 3)) = 2 ∧
         nonCommutingNumber zmodThreeDetUnitRel ({e₀} : Set (Fin 2 → ZMod 3)) = 1) :=
  ⟨symmetric_zmodThreeDetUnitRel, relCentralizerSim_zmodThreeDetUnitRel_neg,
    not_zmodThreeDetUnitRel_basis_neg.1, not_zmodThreeDetUnitRel_basis_neg.2,
    nonCommutingNumber_zmodThreeDetUnitRel_basis_pair⟩

end Witnesses

end SimpleGraph
