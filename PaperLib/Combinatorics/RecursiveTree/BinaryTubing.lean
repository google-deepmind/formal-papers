module

public import PaperLib.Combinatorics.RecursiveTree.InducedSubtree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Binary Tubings of Plane Rooted Trees and Laminar Cardinality Characterization

Builds on `PaperLib.Combinatorics.RecursiveTree.InducedSubtree` (`OrderedTree.IsTube`,
`OrderedTree.tubeRoot`, `OrderedTree.inducedSubtree`) to formalize laminar subset families
(`OrderedTree.IsLaminar`) and binary tubings (`OrderedTree.IsBinaryTubing`,
`OrderedTree.BinaryTubing`, `OrderedTree.planeBinaryTubings`).

Proves uniqueness of tube bipartitions, membership of all vertex singletons, subtube restriction
onto `t.inducedSubtree U`, the general `2|S| - 1` laminar cardinality bound, the characterization
of binary tubings as inclusion-maximal laminar tube families of cardinality `2|V(t)| - 1`, and the
explicit 3-vertex corolla 6-tube counterexample showing laminarity cannot be omitted.

## Main declarations

- `OrderedTree.IsLaminar`, `OrderedTree.IsBinaryTubing`, `OrderedTree.BinaryTubing`,
  `OrderedTree.planeBinaryTubings`: laminar families and bundled finite binary tubings.
- `OrderedTree.bipartition_unique`, `OrderedTree.singleton_mem_of_isBinaryTubing`,
  `OrderedTree.restrictTubing`, `OrderedTree.restrict_isBinaryTubing`: uniqueness of bipartitions,
  singleton tubes, and restriction to induced subtrees.
- `OrderedTree.card_laminar_le`, `OrderedTree.card_eq_of_isBinaryTubing`,
  `OrderedTree.isBinaryTubing_iff_laminar_card`, `OrderedTree.isBinaryTubing_iff_maximal_laminar`,
  `OrderedTree.corollaThree`, `OrderedTree.corollaAllTubes`,
  `OrderedTree.corollaWitness_not_isLaminar`: laminar cardinality bound, maximal laminar
  characterization, and 3-vertex corolla counterexample.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace OrderedTree

/-! ### 1. Laminar Families and Binary Tubings -/

section Definitions

variable {α : Type*} [DecidableEq α]

/-- A finite family `τ : Finset (Finset α)` is **laminar** if any two nondisjoint members are
comparable under subset inclusion (`A ⊆ B ∨ B ⊆ A`). -/
def IsLaminar (τ : Finset (Finset α)) : Prop :=
  ∀ A ∈ τ, ∀ B ∈ τ, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- Definitional characterization of `OrderedTree.IsLaminar`. -/
theorem isLaminar_def (τ : Finset (Finset α)) :
    IsLaminar τ ↔ ∀ A ∈ τ, ∀ B ∈ τ, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A := by rfl

/-- Computable decidability of `OrderedTree.IsLaminar`. -/
instance instDecidableIsLaminar (τ : Finset (Finset α)) : Decidable (IsLaminar τ) :=
  inferInstanceAs (Decidable (∀ A ∈ τ, ∀ B ∈ τ, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A))

/-- Any subfamily of a laminar family is laminar. -/
theorem IsLaminar.subset {τ τ' : Finset (Finset α)} (hτ : IsLaminar τ) (hsub : τ' ⊆ τ) :
    IsLaminar τ' :=
  fun A hA B hB hne ↦ hτ A (hsub hA) B (hsub hB) hne

/-- A finite family `τ` of vertex subsets is a **binary tubing** of `t` if `τ` is laminar, every
member of `τ` is a tube of `t`, `t.vertexFinset ∈ τ`, and every tube `A ∈ τ` with `2 ≤ A.card`
admits a disjoint bipartition `B₁ ∪ B₂ = A` with `B₁, B₂ ∈ τ`. -/
def IsBinaryTubing (t : OrderedTree α) (τ : Finset (Finset α)) : Prop :=
  IsLaminar τ ∧
  (∀ U ∈ τ, t.IsTube U) ∧
  t.vertexFinset ∈ τ ∧
  ∀ A ∈ τ, 2 ≤ A.card → ∃ B₁ ∈ τ, ∃ B₂ ∈ τ, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A

/-- Definitional characterization of `OrderedTree.IsBinaryTubing`. -/
theorem isBinaryTubing_def (t : OrderedTree α) (τ : Finset (Finset α)) :
    t.IsBinaryTubing τ ↔
      IsLaminar τ ∧
      (∀ U ∈ τ, t.IsTube U) ∧
      t.vertexFinset ∈ τ ∧
      ∀ A ∈ τ, 2 ≤ A.card → ∃ B₁ ∈ τ, ∃ B₂ ∈ τ, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A := by rfl

/-- Computable decidability of `OrderedTree.IsBinaryTubing`. -/
instance instDecidableIsBinaryTubing (t : OrderedTree α) (τ : Finset (Finset α)) :
    Decidable (t.IsBinaryTubing τ) :=
  inferInstanceAs (Decidable
    (IsLaminar τ ∧ (∀ U ∈ τ, t.IsTube U) ∧ t.vertexFinset ∈ τ ∧
      ∀ A ∈ τ, 2 ≤ A.card → ∃ B₁ ∈ τ, ∃ B₂ ∈ τ, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A))

/-- Every binary tubing is laminar. -/
theorem IsBinaryTubing.isLaminar {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsBinaryTubing τ) : IsLaminar τ := h.1

/-- Every member of a binary tubing of `t` is a tube of `t`. -/
theorem IsBinaryTubing.isTube {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsBinaryTubing τ) {U : Finset α} (hU : U ∈ τ) : t.IsTube U := h.2.1 U hU

/-- The full vertex set `t.vertexFinset` belongs to every binary tubing of `t`. -/
theorem IsBinaryTubing.vertexFinset_mem {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsBinaryTubing τ) : t.vertexFinset ∈ τ := h.2.2.1

/-- Every tube of cardinality at least `2` in a binary tubing admits a bipartition inside `τ`. -/
theorem IsBinaryTubing.exists_bipartition {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsBinaryTubing τ) {A : Finset α} (hA : A ∈ τ) (hcard : 2 ≤ A.card) :
    ∃ B₁ ∈ τ, ∃ B₂ ∈ τ, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A :=
  h.2.2.2 A hA hcard

/-- Bundled binary tubing of an ordered tree `t`. -/
@[ext]
structure BinaryTubing (t : OrderedTree α) where
  /-- Underlying finite family of tubes. -/
  tubes : Finset (Finset α)
  /-- Proof that `tubes` is a binary tubing of `t`. -/
  isBinaryTubing : t.IsBinaryTubing tubes

/-- Decidable equality on `OrderedTree.BinaryTubing`. -/
instance instDecidableEqBinaryTubing (t : OrderedTree α) : DecidableEq t.BinaryTubing :=
  fun τ₁ τ₂ ↦ decidable_of_iff (τ₁.tubes = τ₂.tubes) BinaryTubing.ext_iff.symm

/-- Membership of a vertex finset `U` in a bundled `BinaryTubing`. -/
instance instMembershipBinaryTubing (t : OrderedTree α) :
    Membership (Finset α) t.BinaryTubing :=
  ⟨fun τ U ↦ U ∈ τ.tubes⟩

@[simp, grind =]
theorem mem_binaryTubing_iff {t : OrderedTree α} {τ : t.BinaryTubing} {U : Finset α} :
    U ∈ τ ↔ U ∈ τ.tubes := by rfl

/-- Finite enumeration of all binary tubings of an ordered tree `t` as a subset of the double
powerset of `t.vertexFinset`. -/
instance instFintypeBinaryTubing (t : OrderedTree α) : Fintype t.BinaryTubing where
  elems := (t.vertexFinset.powerset.powerset.filter t.IsBinaryTubing).attach.map
    ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
      fun x y h ↦ Subtype.ext (congrArg BinaryTubing.tubes h)⟩
  complete τ := by
    rw [Finset.mem_map]
    have hmem : τ.tubes ∈ t.vertexFinset.powerset.powerset.filter t.IsBinaryTubing := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun U hU ↦ Finset.mem_powerset.mpr (τ.isBinaryTubing.isTube hU).subset_vertexFinset,
        τ.isBinaryTubing⟩
    exact ⟨⟨τ.tubes, hmem⟩, Finset.mem_attach _ _, rfl⟩

/-- Finite set of all binary tubings of an unlabeled plane rooted tree `u : OrderedTree Unit`
(defined as the binary tubings of its canonically pre-order indexed tree `u.indexPreOrder`). -/
def planeBinaryTubings (u : OrderedTree Unit) : Finset u.indexPreOrder.BinaryTubing :=
  Finset.univ

/-- Definitional characterization of `OrderedTree.planeBinaryTubings`. -/
theorem planeBinaryTubings_def (u : OrderedTree Unit) :
    u.planeBinaryTubings = Finset.univ := by rfl

@[simp, grind =]
theorem card_planeBinaryTubings (u : OrderedTree Unit) :
    u.planeBinaryTubings.card = Fintype.card u.indexPreOrder.BinaryTubing :=
  Finset.card_univ

end Definitions

/-! ### 2. Uniqueness of Bipartitions, Singletons, and Subtube Restriction -/

section BasicProperties

variable {α : Type*} [DecidableEq α]

/-- In a laminar family `τ`, if `B₁, B₂ ∈ τ` are disjoint subsets with `B₁.Nonempty` and
`B₁ ∪ B₂ = A`, then every nonempty proper subset `C ∈ τ` with `C ⊂ A` satisfies
`C ⊆ B₁ ∨ C ⊆ B₂`. -/
theorem ssubset_subset_bipartition {τ : Finset (Finset α)} (hL : IsLaminar τ)
    {A B₁ B₂ C : Finset α} (hB₁ : B₁ ∈ τ) (hB₂ : B₂ ∈ τ)
    (hB₁ne : B₁.Nonempty) (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = A)
    (hC : C ∈ τ) (hCne : C.Nonempty) (hCA : C ⊂ A) :
    C ⊆ B₁ ∨ C ⊆ B₂ := by
  have hCsub : C ⊆ B₁ ∪ B₂ := hun ▸ hCA.subset
  obtain ⟨x, hxC⟩ := hCne
  rcases Finset.mem_union.mp (hCsub hxC) with hx₁ | hx₂
  · rcases hL C hC B₁ hB₁ ⟨x, Finset.mem_inter.mpr ⟨hxC, hx₁⟩⟩ with hCB₁ | hB₁C
    · exact Or.inl hCB₁
    · by_cases hCB₂ : (C ∩ B₂).Nonempty
      · rcases hL C hC B₂ hB₂ hCB₂ with hsub₂ | hB₂C
        · obtain ⟨y, hy₁⟩ := hB₁ne
          exact absurd (hsub₂ (hB₁C hy₁)) (Finset.disjoint_left.mp hdisj hy₁)
        · exact absurd (hun ▸ Finset.union_subset hB₁C hB₂C) hCA.not_subset
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hCB₂
        refine Or.inl fun z hz ↦ ?_
        rcases Finset.mem_union.mp (hCsub hz) with hz₁ | hz₂
        · exact hz₁
        · exact absurd hz₂ (Finset.disjoint_left.mp hCB₂ hz)
  · rcases hL C hC B₂ hB₂ ⟨x, Finset.mem_inter.mpr ⟨hxC, hx₂⟩⟩ with hCB₂ | hB₂C
    · exact Or.inr hCB₂
    · by_cases hCB₁ : (C ∩ B₁).Nonempty
      · rcases hL C hC B₁ hB₁ hCB₁ with hsub₁ | hB₁C
        · exact absurd (hsub₁ (hB₂C hx₂)) (Finset.disjoint_right.mp hdisj hx₂)
        · exact absurd (hun ▸ Finset.union_subset hB₁C hB₂C) hCA.not_subset
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hCB₁
        refine Or.inr fun z hz ↦ ?_
        rcases Finset.mem_union.mp (hCsub hz) with hz₁ | hz₂
        · exact absurd hz₁ (Finset.disjoint_left.mp hCB₁ hz)
        · exact hz₂

/-- **Uniqueness of bipartitions**: in any binary tubing `τ` of `t`, any two bipartitions
`B₁ ∪ B₂ = A` and `B₁' ∪ B₂' = A` inside `τ` agree up to swapping the two parts. -/
theorem bipartition_unique {t : OrderedTree α} {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ)
    {A B₁ B₂ B₁' B₂' : Finset α}
    (hB₁ : B₁ ∈ τ) (hB₂ : B₂ ∈ τ) (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = A)
    (hB₁' : B₁' ∈ τ) (hB₂' : B₂' ∈ τ) (hdisj' : Disjoint B₁' B₂') (hun' : B₁' ∪ B₂' = A) :
    (B₁ = B₁' ∧ B₂ = B₂') ∨ (B₁ = B₂' ∧ B₂ = B₁') := by
  have hne₁ := (hτ.isTube hB₁).nonempty
  have hne₂ := (hτ.isTube hB₂).nonempty
  have hne₁' := (hτ.isTube hB₁').nonempty
  have hne₂' := (hτ.isTube hB₂').nonempty
  have hss₁ : B₁ ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_left, fun hEq ↦ ?_⟩
    obtain ⟨y, hy₂⟩ := hne₂
    have hy₁ : y ∈ B₁ := hEq.symm ▸ hun ▸ Finset.mem_union_right _ hy₂
    exact Finset.disjoint_left.mp hdisj hy₁ hy₂
  have hss₁' : B₁' ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hun' ▸ Finset.subset_union_left, fun hEq ↦ ?_⟩
    obtain ⟨y, hy₂⟩ := hne₂'
    have hy₁ : y ∈ B₁' := hEq.symm ▸ hun' ▸ Finset.mem_union_right _ hy₂
    exact Finset.disjoint_left.mp hdisj' hy₁ hy₂
  have hss₂' : B₂' ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hun' ▸ Finset.subset_union_right, fun hEq ↦ ?_⟩
    obtain ⟨y, hy₁⟩ := hne₁'
    have hy₂ : y ∈ B₂' := hEq.symm ▸ hun' ▸ Finset.mem_union_left _ hy₁
    exact Finset.disjoint_left.mp hdisj' hy₁ hy₂
  rcases ssubset_subset_bipartition hτ.isLaminar hB₁' hB₂' hne₁' hdisj' hun' hB₁ hne₁ hss₁ with
    hsub₁ | hsub₂
  · left
    have hB₁_eq : B₁ = B₁' := by
      rcases ssubset_subset_bipartition hτ.isLaminar hB₁ hB₂ hne₁ hdisj hun hB₁' hne₁' hss₁' with
        hrev | hbad
      · exact Finset.Subset.antisymm hsub₁ hrev
      · obtain ⟨x, hx⟩ := hne₁
        exact absurd (hbad (hsub₁ hx)) (Finset.disjoint_left.mp hdisj hx)
    refine ⟨hB₁_eq, ?_⟩
    have hs₁ : A \ B₁ = B₂ := by
      rw [← hun]; exact Finset.union_sdiff_cancel_left hdisj
    have hs₂ : A \ B₁' = B₂' := by
      rw [← hun']; exact Finset.union_sdiff_cancel_left hdisj'
    rw [← hs₁, ← hs₂, hB₁_eq]
  · right
    have hB₁_eq : B₁ = B₂' := by
      rcases ssubset_subset_bipartition hτ.isLaminar hB₁ hB₂ hne₁ hdisj hun hB₂' hne₂' hss₂' with
        hrev | hbad
      · exact Finset.Subset.antisymm hsub₂ hrev
      · obtain ⟨x, hx⟩ := hne₁
        exact absurd (hbad (hsub₂ hx)) (Finset.disjoint_left.mp hdisj hx)
    refine ⟨hB₁_eq, ?_⟩
    have hs₁ : A \ B₁ = B₂ := by
      rw [← hun]; exact Finset.union_sdiff_cancel_left hdisj
    have hs₂ : A \ B₂' = B₁' := by
      rw [← hun', Finset.union_comm]; exact Finset.union_sdiff_cancel_left hdisj'.symm
    rw [← hs₁, ← hs₂, hB₁_eq]

/-- Every singleton `{v}` (`v ∈ t.vertexFinset`) belongs to any binary tubing `τ` of `t`. -/
theorem singleton_mem_of_isBinaryTubing {t : OrderedTree α} {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) : {v} ∈ τ := by
  have haux : ∀ (n : ℕ) (A : Finset α), A.card ≤ n → A ∈ τ → v ∈ A → {v} ∈ τ := by
    intro n
    induction n with
    | zero =>
      intro A hcard hA hvA
      exact absurd (Finset.card_pos.mpr ⟨v, hvA⟩) (by omega)
    | succ n ih =>
      intro A hcard hA hvA
      by_cases h2 : 2 ≤ A.card
      · obtain ⟨B₁, hB₁, B₂, hB₂, hdisj, hun⟩ := hτ.exists_bipartition hA h2
        have hsum : B₁.card + B₂.card = A.card := by
          rw [← hun, Finset.card_union_of_disjoint hdisj]
        have hpos₁ : 1 ≤ B₁.card := (hτ.isTube hB₁).nonempty.card_pos
        have hpos₂ : 1 ≤ B₂.card := (hτ.isTube hB₂).nonempty.card_pos
        rcases Finset.mem_union.mp (hun ▸ hvA) with hv₁ | hv₂
        · exact ih B₁ (by omega) hB₁ hv₁
        · exact ih B₂ (by omega) hB₂ hv₂
      · have hc1 : A.card = 1 := by
          have hpos : 1 ≤ A.card := ⟨v, hvA⟩ |> Finset.card_pos.mpr
          omega
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.mem_singleton.mp hvA]
        exact hA
  exact haux t.vertexFinset.card t.vertexFinset le_rfl hτ.vertexFinset_mem hv

/-- Restriction `τ|_U = {C ∈ τ | C ⊆ U}` of a subset family `τ` to subsets of `U`. -/
def restrictTubing (τ : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
  τ.filter (· ⊆ U)

/-- Definitional characterization of `OrderedTree.restrictTubing`. -/
theorem restrictTubing_def (τ : Finset (Finset α)) (U : Finset α) :
    restrictTubing τ U = τ.filter (· ⊆ U) := by rfl

@[simp, grind =]
theorem mem_restrictTubing_iff {τ : Finset (Finset α)} {U C : Finset α} :
    C ∈ restrictTubing τ U ↔ C ∈ τ ∧ C ⊆ U :=
  Finset.mem_filter

/-- Restricting a binary tubing `τ` of a distinct-label tree `t` to any tube `U ∈ τ` yields a
binary tubing of the induced subtree `t.inducedSubtree U`. -/
theorem restrict_isBinaryTubing {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {U : Finset α} (hU : U ∈ τ) :
    (t.inducedSubtree U).IsBinaryTubing (restrictTubing τ U) := by
  have hUtube : t.IsTube U := hτ.isTube hU
  refine ⟨hτ.isLaminar.subset (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hCτ, hCU⟩ := mem_restrictTubing_iff.mp hC
    exact (isTube_inducedSubtree_iff ht hUtube hCU).mpr (hτ.isTube hCτ)
  · rw [vertexFinset_inducedSubtree ht hUtube, mem_restrictTubing_iff]
    exact ⟨hU, Finset.Subset.refl U⟩
  · intro A hA hcard
    obtain ⟨hAτ, hAU⟩ := mem_restrictTubing_iff.mp hA
    obtain ⟨B₁, hB₁, B₂, hB₂, hdisj, hun⟩ := hτ.exists_bipartition hAτ hcard
    refine ⟨B₁, mem_restrictTubing_iff.mpr ⟨hB₁, (hun ▸ Finset.subset_union_left).trans hAU⟩,
      B₂, mem_restrictTubing_iff.mpr ⟨hB₂, (hun ▸ Finset.subset_union_right).trans hAU⟩,
      hdisj, hun⟩

end BasicProperties

/-! ### 3. Laminar Cardinality Bound, Maximal Laminar Characterization, and Corolla Witness -/

section LaminarBoundAndMaximality

variable {α : Type*} [DecidableEq α]

/-- **General laminar cardinality bound**: every laminar family `L` of nonempty subsets of a
finite nonempty set `S` satisfies `L.card ≤ 2 * S.card - 1`. -/
theorem card_laminar_le {S : Finset α} (hSne : S.Nonempty) {L : Finset (Finset α)}
    (hL : IsLaminar L) (hsub : ∀ A ∈ L, A.Nonempty ∧ A ⊆ S) :
    L.card ≤ 2 * S.card - 1 := by
  have haux : ∀ (n : ℕ) (T : Finset α), T.card ≤ n → T.Nonempty →
      ∀ (F : Finset (Finset α)), IsLaminar F → (∀ A ∈ F, A.Nonempty ∧ A ⊆ T) →
      F.card ≤ 2 * T.card - 1 := by
    intro n
    induction n with
    | zero =>
      intro T hcard hTne
      exact absurd hTne.card_pos (by omega)
    | succ n ih =>
      intro T hcard hTne F hFL hFsub
      by_cases hT1 : T.card = 1
      · have hsub_sing : F ⊆ {T} := by
          intro A hAF
          rw [Finset.mem_singleton]
          have hAT := (hFsub A hAF).2
          have hApos := (hFsub A hAF).1.card_pos
          exact Finset.eq_of_subset_of_card_le hAT (by omega)
        have hle := Finset.card_le_card hsub_sing
        rw [Finset.card_singleton] at hle
        omega
      · have hT2 : 2 ≤ T.card := by
          have hpos := hTne.card_pos
          omega
        let F' := F.erase T
        have hF_le : F.card ≤ F'.card + 1 := by
          by_cases hTF : T ∈ F
          · rw [Finset.card_erase_of_mem hTF]
            have := Finset.card_pos.mpr ⟨T, hTF⟩
            omega
          · dsimp only [F']
            rw [Finset.erase_eq_of_notMem hTF]
            omega
        by_cases hF'ne : F'.Nonempty
        · obtain ⟨M, hMF', hMmax⟩ := Finset.exists_max_image F' Finset.card hF'ne
          have hMF : M ∈ F := Finset.mem_of_mem_erase hMF'
          have hMne_T : M ≠ T := Finset.ne_of_mem_erase hMF'
          have hMne : M.Nonempty := (hFsub M hMF).1
          have hMsubT : M ⊆ T := (hFsub M hMF).2
          have hMss : M ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hMsubT, hMne_T⟩
          have hMcard_lt : M.card < T.card := Finset.card_lt_card hMss
          have hMpos : 1 ≤ M.card := hMne.card_pos
          have hdiff_ne : (T \ M).Nonempty := Finset.sdiff_nonempty.mpr hMss.not_subset
          have hdiff_card : (T \ M).card = T.card - M.card := Finset.card_sdiff_of_subset hMsubT
          let F₁ := F'.filter (· ⊆ M)
          let F₂ := F'.filter (· ⊆ T \ M)
          have hsplit : F' ⊆ F₁ ∪ F₂ := by
            intro A hAF'
            have hAF : A ∈ F := Finset.mem_of_mem_erase hAF'
            have hAT : A ⊆ T := (hFsub A hAF).2
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            by_cases hAM : (A ∩ M).Nonempty
            · rcases hFL A hAF M hMF hAM with hsubM | hMsubA
              · exact Or.inl ⟨hAF', hsubM⟩
              · have hA_le_M : A.card ≤ M.card := hMmax A hAF'
                have hMA_eq : M = A := Finset.eq_of_subset_of_card_le hMsubA hA_le_M
                exact Or.inl ⟨hAF', hMA_eq ▸ Finset.Subset.refl M⟩
            · rw [Finset.not_nonempty_iff_eq_empty,
                ← Finset.disjoint_iff_inter_eq_empty] at hAM
              exact Or.inr ⟨hAF', Finset.subset_sdiff.mpr ⟨hAT, hAM⟩⟩
          have hc₁ : F₁.card ≤ 2 * M.card - 1 :=
            ih M (by omega) hMne F₁ (hFL.subset ((Finset.filter_subset _ _).trans
              (Finset.erase_subset _ _)))
              fun A hA ↦ ⟨(hFsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
                (Finset.mem_filter.mp hA).2⟩
          have hc₂ : F₂.card ≤ 2 * (T \ M).card - 1 :=
            ih (T \ M) (by omega) hdiff_ne F₂
              (hFL.subset ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
              fun A hA ↦ ⟨(hFsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)).1,
                (Finset.mem_filter.mp hA).2⟩
          have hcF' : F'.card ≤ F₁.card + F₂.card :=
            (Finset.card_le_card hsplit).trans (Finset.card_union_le F₁ F₂)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hF'ne
          rw [hF'ne, Finset.card_empty] at hF_le
          omega
  exact haux S.card S le_rfl hSne L hL hsub

/-- Every binary tubing `τ` of a distinct-label tree `t` has exact cardinality
`2 * t.nodeCount - 1`. -/
theorem card_eq_of_isBinaryTubing {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    τ.card = 2 * t.nodeCount - 1 := by
  have haux : ∀ (n : ℕ) (s : OrderedTree α), s.IsDistinctLabels → s.nodeCount ≤ n →
      ∀ (σ : Finset (Finset α)), s.IsBinaryTubing σ → σ.card = 2 * s.nodeCount - 1 := by
    intro n
    induction n with
    | zero =>
      intro s hs hcard
      have hpos : 1 ≤ s.nodeCount := by
        rw [← card_vertexFinset_of_isDistinctLabels hs]
        exact s.vertexFinset_nonempty.card_pos
      omega
    | succ n ih =>
      intro s hs hcard σ hσ
      have hvcard : s.vertexFinset.card = s.nodeCount :=
        card_vertexFinset_of_isDistinctLabels hs
      by_cases hs1 : s.nodeCount = 1
      · have hσ_eq : σ = {s.vertexFinset} := by
          ext U
          rw [Finset.mem_singleton]
          refine ⟨fun hU ↦ ?_, fun hEq ↦ hEq ▸ hσ.vertexFinset_mem⟩
          have hsub := (hσ.isTube hU).subset_vertexFinset
          have hpos := (hσ.isTube hU).nonempty.card_pos
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hσ_eq, Finset.card_singleton, hs1]
      · have hs2 : 2 ≤ s.vertexFinset.card := by
          have hpos := s.vertexFinset_nonempty.card_pos
          omega
        obtain ⟨B₁, hB₁, B₂, hB₂, hdisj, hun⟩ :=
          hσ.exists_bipartition hσ.vertexFinset_mem hs2
        have hne₁ := (hσ.isTube hB₁).nonempty
        have hne₂ := (hσ.isTube hB₂).nonempty
        have hpos₁ : 1 ≤ B₁.card := hne₁.card_pos
        have hpos₂ : 1 ≤ B₂.card := hne₂.card_pos
        have hsum_B : B₁.card + B₂.card = s.nodeCount := by
          rw [← hvcard, ← hun, Finset.card_union_of_disjoint hdisj]
        have hpart : σ.erase s.vertexFinset = restrictTubing σ B₁ ∪ restrictTubing σ B₂ := by
          ext C
          simp only [Finset.mem_erase, Finset.mem_union, mem_restrictTubing_iff]
          constructor
          · rintro ⟨hne, hCσ⟩
            have hss : C ⊂ s.vertexFinset :=
              Finset.ssubset_iff_subset_ne.mpr ⟨(hσ.isTube hCσ).subset_vertexFinset, hne⟩
            rcases ssubset_subset_bipartition hσ.isLaminar hB₁ hB₂ hne₁ hdisj hun hCσ
              (hσ.isTube hCσ).nonempty hss with h1 | h2
            · exact Or.inl ⟨hCσ, h1⟩
            · exact Or.inr ⟨hCσ, h2⟩
          · rintro (⟨hCσ, hCB₁⟩ | ⟨hCσ, hCB₂⟩)
            · refine ⟨fun hEq ↦ ?_, hCσ⟩
              have := Finset.card_le_card (hEq ▸ hCB₁)
              omega
            · refine ⟨fun hEq ↦ ?_, hCσ⟩
              have := Finset.card_le_card (hEq ▸ hCB₂)
              omega
        have hdisj_part : Disjoint (restrictTubing σ B₁) (restrictTubing σ B₂) := by
          rw [Finset.disjoint_left]
          intro C hC₁ hC₂
          obtain ⟨hCσ, hsub₁⟩ := mem_restrictTubing_iff.mp hC₁
          obtain ⟨_, hsub₂⟩ := mem_restrictTubing_iff.mp hC₂
          obtain ⟨x, hx⟩ := (hσ.isTube hCσ).nonempty
          exact Finset.disjoint_left.mp hdisj (hsub₁ hx) (hsub₂ hx)
        have hB₁_tube := hσ.isTube hB₁
        have hB₂_tube := hσ.isTube hB₂
        have hc₁ : (restrictTubing σ B₁).card = 2 * B₁.card - 1 := by
          have := ih (s.inducedSubtree B₁) (isDistinctLabels_inducedSubtree hs hB₁_tube)
            (by rw [nodeCount_inducedSubtree hs hB₁_tube]; omega)
            (restrictTubing σ B₁) (restrict_isBinaryTubing hs hσ hB₁)
          rwa [nodeCount_inducedSubtree hs hB₁_tube] at this
        have hc₂ : (restrictTubing σ B₂).card = 2 * B₂.card - 1 := by
          have := ih (s.inducedSubtree B₂) (isDistinctLabels_inducedSubtree hs hB₂_tube)
            (by rw [nodeCount_inducedSubtree hs hB₂_tube]; omega)
            (restrictTubing σ B₂) (restrict_isBinaryTubing hs hσ hB₂)
          rwa [nodeCount_inducedSubtree hs hB₂_tube] at this
        have herase : (σ.erase s.vertexFinset).card = (restrictTubing σ B₁).card +
            (restrictTubing σ B₂).card := by
          rw [hpart, Finset.card_union_of_disjoint hdisj_part]
        have htot : σ.card = (σ.erase s.vertexFinset).card + 1 :=
          (Finset.card_erase_add_one hσ.vertexFinset_mem).symm
        omega
  exact haux t.nodeCount t ht le_rfl τ hτ

/-- If `B₁` and `B₂` are disjoint tubes of a distinct-label tree `t` joined by an edge
`(u, v) ∈ t.edgeFinset` with `u ∈ B₁` and `v ∈ B₂`, then `B₁ ∪ B₂` is a tube of `t` whose
induced edges are `insert (u, v) (t.inducedEdgeFinset B₁ ∪ t.inducedEdgeFinset B₂)`. -/
private theorem isTube_union_of_crossing_edge {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {B₁ B₂ : Finset α} (hB₁ : t.IsTube B₁) (hB₂ : t.IsTube B₂) (hdisj : Disjoint B₁ B₂)
    {u v : α} (huv : (u, v) ∈ t.edgeFinset) (hu : u ∈ B₁) (hv : v ∈ B₂) :
    t.IsTube (B₁ ∪ B₂) ∧
      t.inducedEdgeFinset (B₁ ∪ B₂) =
        insert (u, v) (t.inducedEdgeFinset B₁ ∪ t.inducedEdgeFinset B₂) := by
  have hu_rt : u = t.tubeRoot B₁ := by
    by_contra hne
    have hv₁ := parent_mem_of_isTube_of_ne_tubeRoot ht hB₁ hu hne huv
    exact Finset.disjoint_left.mp hdisj hv₁ hv
  have hno_rev : ∀ x ∈ B₂, ∀ y ∈ B₁, (x, y) ∉ t.edgeFinset := by
    intro x hx₂ y hy₁ hxy
    have hx_rt : x = t.tubeRoot B₂ := by
      by_contra hne
      have hy₂ := parent_mem_of_isTube_of_ne_tubeRoot ht hB₂ hx₂ hne hxy
      exact Finset.disjoint_left.mp hdisj hy₁ hy₂
    have hmono : ∀ {A : Finset α} {a b : α},
        Relation.ReflTransGen (fun p q ↦ (p, q) ∈ t.inducedEdgeFinset A) a b →
          Relation.ReflTransGen (fun p q ↦ (p, q) ∈ t.edgeFinset) a b := by
      intro A a b h
      induction h with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail (mem_inducedEdgeFinset_iff.mp he).1
    have hr₁ : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) v x :=
      hx_rt ▸ hmono (reflTransGen_tubeRoot ht hB₂ hv)
    have hr₂ : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) y u :=
      hu_rt ▸ hmono (reflTransGen_tubeRoot ht hB₁ hy₁)
    have hloop : Relation.TransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) u u := by
      have h1 : Relation.TransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) u x :=
        Relation.TransGen.trans_left (.single huv) hr₁
      have h2 : Relation.TransGen (fun a b ↦ (a, b) ∈ t.edgeFinset) u y := h1.tail hxy
      exact Relation.TransGen.trans_left h2 hr₂
    have hacyc : ∀ {a b : α},
        Relation.TransGen (fun p q ↦ (p, q) ∈ t.edgeFinset) a b → a ≠ b := by
      intro a b hab hEq
      subst hEq
      have hfin : ∃ S : Finset α, S.Nonempty ∧ ∀ z ∈ S, ∃ w ∈ S, (z, w) ∈ t.edgeFinset := by
        clear! B₁ B₂ u v
        let R : α → α → Prop := fun x y ↦ (x, y) ∈ t.edgeFinset
        have hchain : ∀ {p q : α}, Relation.TransGen R p q →
            ∃ S : Finset α, p ∈ S ∧ (∃ w ∈ S, R p w) ∧
              ∀ z ∈ S, z = q ∨ ∃ w ∈ S, R z w := by
          intro p q hpq
          induction hpq with
          | @single w hpw =>
            exact ⟨{p, w}, Finset.mem_insert_self p {w},
              ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hpw⟩,
              fun z hz ↦ by
                rcases Finset.mem_insert.mp hz with rfl | hzw
                · exact Or.inr ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hpw⟩
                · exact Or.inl (Finset.mem_singleton.mp hzw)⟩
          | @tail b c _ hbc ih =>
            obtain ⟨S₀, hpS₀, ⟨w₀, hw₀, hpw₀⟩, hstep₀⟩ := ih
            refine ⟨insert c S₀, Finset.mem_insert_of_mem hpS₀,
              ⟨w₀, Finset.mem_insert_of_mem hw₀, hpw₀⟩, fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hz₀
            · exact Or.inl rfl
            · rcases hstep₀ z hz₀ with rfl | ⟨w, hw, hzw⟩
              · exact Or.inr ⟨c, Finset.mem_insert_self c S₀, hbc⟩
              · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, hzw⟩
        obtain ⟨S, haS, haout, hstep⟩ := hchain hab
        exact ⟨S, ⟨a, haS⟩, fun z hz ↦ by
          rcases hstep z hz with rfl | ⟨w, hw, hzw⟩
          · exact haout
          · exact ⟨w, hw, hzw⟩⟩
      obtain ⟨S, hSne, hall⟩ := hfin
      obtain ⟨r, hrS, hrno⟩ := exists_no_parent_in_of_nonempty ht hSne
      obtain ⟨w, hwS, hrw⟩ := hall r hrS
      exact hrno w hwS hrw
    exact hacyc hloop rfl
  have hedges : t.inducedEdgeFinset (B₁ ∪ B₂) =
      insert (u, v) (t.inducedEdgeFinset B₁ ∪ t.inducedEdgeFinset B₂) := by
    ext ⟨x, y⟩
    simp only [mem_inducedEdgeFinset_iff, Finset.mem_union, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hx₁ | hx₂, hy₁ | hy₂⟩
      · exact Or.inr (Or.inl ⟨hxy, hx₁, hy₁⟩)
      · left
        have hx_u : x = u := by
          have hx_rt : x = t.tubeRoot B₁ := by
            by_contra hne
            have hy₁ := parent_mem_of_isTube_of_ne_tubeRoot ht hB₁ hx₁ hne hxy
            exact Finset.disjoint_left.mp hdisj hy₁ hy₂
          exact hx_rt.trans hu_rt.symm
        subst hx_u
        exact ⟨rfl, (Prod.mk.inj (fst_injOn_edgeFinset ht hxy huv rfl)).2⟩
      · exact absurd hxy (hno_rev x hx₂ y hy₁)
      · exact Or.inr (Or.inr ⟨hxy, hx₂, hy₂⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨hxy, hx₁, hy₁⟩ | ⟨hxy, hx₂, hy₂⟩)
      · exact ⟨huv, Or.inl hu, Or.inr hv⟩
      · exact ⟨hxy, Or.inl hx₁, Or.inl hy₁⟩
      · exact ⟨hxy, Or.inr hx₂, Or.inr hy₂⟩
  refine ⟨(isTube_def t (B₁ ∪ B₂)).mpr ⟨hB₁.nonempty.mono Finset.subset_union_left,
    Finset.union_subset hB₁.subset_vertexFinset hB₂.subset_vertexFinset, ?_⟩, hedges⟩
  have hnotMem : (u, v) ∉ t.inducedEdgeFinset B₁ ∪ t.inducedEdgeFinset B₂ := by
    simp only [Finset.mem_union, mem_inducedEdgeFinset_iff, not_or, not_and]
    exact ⟨fun _ _ hv₁ ↦ Finset.disjoint_left.mp hdisj hv₁ hv,
      fun _ hu₂ _ ↦ Finset.disjoint_left.mp hdisj hu hu₂⟩
  have hdisj_edges : Disjoint (t.inducedEdgeFinset B₁) (t.inducedEdgeFinset B₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Finset.disjoint_left.mp hdisj (mem_inducedEdgeFinset_iff.mp he₁).2.1
      (mem_inducedEdgeFinset_iff.mp he₂).2.1
  rw [hedges, Finset.card_insert_of_notMem hnotMem, Finset.card_union_of_disjoint hdisj_edges,
    hB₁.card_inducedEdgeFinset, hB₂.card_inducedEdgeFinset, Finset.card_union_of_disjoint hdisj]
  have hp₁ := hB₁.nonempty.card_pos
  have hp₂ := hB₂.nonempty.card_pos
  omega

/-- **Maximal-laminar characterization of binary tubings**: a family `τ` of tubes of a
distinct-label tree `t` is a binary tubing iff `τ` is inclusion-maximal among laminar families of
tubes of `t`. -/
theorem isBinaryTubing_iff_maximal_laminar {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (τ : Finset (Finset α)) :
    t.IsBinaryTubing τ ↔
      IsLaminar τ ∧ (∀ U ∈ τ, t.IsTube U) ∧
        ∀ τ' : Finset (Finset α), IsLaminar τ' → (∀ U ∈ τ', t.IsTube U) → τ ⊆ τ' → τ' = τ := by
  constructor
  · intro hτ
    refine ⟨hτ.isLaminar, fun U hU ↦ hτ.isTube hU, fun τ' hL' hT' hsub ↦ ?_⟩
    have hcτ := card_eq_of_isBinaryTubing ht hτ
    have hvcard := card_vertexFinset_of_isDistinctLabels ht
    have hcτ' : τ'.card ≤ 2 * t.nodeCount - 1 := by
      rw [← hvcard]
      exact card_laminar_le t.vertexFinset_nonempty hL'
        fun A hA ↦ ⟨(hT' A hA).nonempty, (hT' A hA).subset_vertexFinset⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro ⟨hL, hT, hmax⟩
    have hv_mem : t.vertexFinset ∈ τ := by
      have hL' : IsLaminar (insert t.vertexFinset τ) := by
        intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with rfl | hAτ <;>
          rcases Finset.mem_insert.mp hB with rfl | hBτ
        · exact Or.inl (Finset.Subset.refl _)
        · exact Or.inr (hT B hBτ).subset_vertexFinset
        · exact Or.inl (hT A hAτ).subset_vertexFinset
        · exact hL A hAτ B hBτ hne
      have hT' : ∀ U ∈ insert t.vertexFinset τ, t.IsTube U := by
        intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hUτ
        · exact isTube_vertexFinset ht
        · exact hT U hUτ
      have hEq := hmax (insert t.vertexFinset τ) hL' hT' (Finset.subset_insert _ _)
      rw [← hEq]
      exact Finset.mem_insert_self _ _
    have hsing_mem : ∀ v ∈ t.vertexFinset, {v} ∈ τ := by
      intro v hv
      have hL' : IsLaminar (insert {v} τ) := by
        intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with rfl | hAτ <;>
          rcases Finset.mem_insert.mp hB with rfl | hBτ
        · exact Or.inl (Finset.Subset.refl _)
        · obtain ⟨x, hx⟩ := hne
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1] at hx
          exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hx).2)
        · obtain ⟨x, hx⟩ := hne
          rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2] at hx
          exact Or.inr (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hx).1)
        · exact hL A hAτ B hBτ hne
      have hT' : ∀ U ∈ insert {v} τ, t.IsTube U := by
        intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hUτ
        · exact isTube_singleton ht hv
        · exact hT U hUτ
      have hEq := hmax (insert {v} τ) hL' hT' (Finset.subset_insert _ _)
      rw [← hEq]
      exact Finset.mem_insert_self _ _
    refine ⟨hL, hT, hv_mem, fun A hA hA2 ↦ ?_⟩
    let P := τ.filter (· ⊂ A)
    let M := P.filter fun B ↦ ∀ C ∈ P, B ⊆ C → C = B
    have hex_max : ∀ C ∈ P, ∃ B ∈ M, C ⊆ B := by
      intro C hCP
      let S := P.filter (C ⊆ ·)
      have hSne : S.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hCP, Finset.Subset.refl C⟩⟩
      obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card hSne
      obtain ⟨hBP, hCB⟩ := Finset.mem_filter.mp hBS
      refine ⟨B, Finset.mem_filter.mpr ⟨hBP, fun D hDP hBD ↦ ?_⟩, hCB⟩
      have hDS : D ∈ S := Finset.mem_filter.mpr ⟨hDP, hCB.trans hBD⟩
      exact (Finset.eq_of_subset_of_card_le hBD (hBmax D hDS)).symm
    have hcov : M.biUnion id = A := by
      ext v
      simp only [Finset.mem_biUnion, id_eq]
      refine ⟨fun ⟨B, hBM, hvB⟩ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hBM).1).2.subset hvB,
        fun hvA ↦ ?_⟩
      have hv_sing : {v} ∈ P := by
        refine Finset.mem_filter.mpr ⟨hsing_mem v ((hT A hA).subset_vertexFinset hvA), ?_⟩
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hvA, fun hEq ↦ ?_⟩
        rw [← hEq, Finset.card_singleton] at hA2
        omega
      obtain ⟨B, hBM, hvB⟩ := hex_max {v} hv_sing
      exact ⟨B, hBM, Finset.singleton_subset_iff.mp hvB⟩
    have hpw : (M : Set (Finset α)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, id_eq, Finset.disjoint_iff_inter_eq_empty,
        ← Finset.not_nonempty_iff_eq_empty]
      intro hcap
      have h₁τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
      have h₂τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1
      have h₁P := (Finset.mem_filter.mp hB₁).1
      have h₂P := (Finset.mem_filter.mp hB₂).1
      rcases hL B₁ h₁τ B₂ h₂τ hcap with h12 | h21
      · exact hne ((Finset.mem_filter.mp hB₁).2 B₂ h₂P h12).symm
      · exact hne ((Finset.mem_filter.mp hB₂).2 B₁ h₁P h21)
    have hM2 : 2 ≤ M.card := by
      by_contra hlt
      rcases (by omega : M.card = 0 ∨ M.card = 1) with hMc | hMc
      · have hM0 : M = ∅ := Finset.card_eq_zero.mp hMc
        rw [hM0, Finset.biUnion_empty] at hcov
        rw [← hcov, Finset.card_empty] at hA2
        omega
      · obtain ⟨B, hMB⟩ := Finset.card_eq_one.mp hMc
        have hBM : B ∈ M := hMB ▸ Finset.mem_singleton_self B
        have hBeq : B = A := by
          ext v
          rw [← hcov, Finset.mem_biUnion, hMB]
          simp
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hBM).1).2.ne hBeq
    by_cases hM_eq : M.card = 2
    · obtain ⟨B₁, B₂, hne, hMpair⟩ := Finset.card_eq_two.mp hM_eq
      have hB₁M : B₁ ∈ M := hMpair ▸ Finset.mem_insert_self B₁ {B₂}
      have hB₂M : B₂ ∈ M := hMpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂)
      have hdisj : Disjoint B₁ B₂ := hpw hB₁M hB₂M hne
      have hun : B₁ ∪ B₂ = A := by
        ext v
        rw [← hcov, Finset.mem_biUnion, hMpair]
        simp
      exact ⟨B₁, (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁M).1).1,
        B₂, (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂M).1).1, hdisj, hun⟩
    · exfalso
      have hM3 : 3 ≤ M.card := by omega
      -- Count induced edges inside members of M vs in A
      let E_in := M.biUnion t.inducedEdgeFinset
      have hE_sub : E_in ⊆ t.inducedEdgeFinset A := by
        intro e he
        obtain ⟨B, hBM, heB⟩ := Finset.mem_biUnion.mp he
        have hBA := (Finset.mem_filter.mp (Finset.mem_filter.mp hBM).1).2.subset
        obtain ⟨het, he₁, he₂⟩ := mem_inducedEdgeFinset_iff.mp heB
        exact mem_inducedEdgeFinset_iff.mpr ⟨het, hBA he₁, hBA he₂⟩
      have hpw_E : (M : Set (Finset α)).PairwiseDisjoint t.inducedEdgeFinset := by
        intro B₁ hB₁ B₂ hB₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        exact Finset.disjoint_left.mp (hpw hB₁ hB₂ hne)
          (mem_inducedEdgeFinset_iff.mp he₁).2.1 (mem_inducedEdgeFinset_iff.mp he₂).2.1
      have hcard_A : ∑ B ∈ M, B.card = A.card := by
        rw [← hcov, Finset.card_biUnion hpw]
        rfl
      have hcard_Ein : E_in.card + M.card = A.card := by
        rw [Finset.card_biUnion hpw_E, ← hcard_A, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hBM ↦ ?_
        have hBt := hT B (Finset.mem_filter.mp (Finset.mem_filter.mp hBM).1).1
        have hp := hBt.nonempty.card_pos
        rw [hBt.card_inducedEdgeFinset]
        omega
      have hcard_EA := (hT A hA).card_inducedEdgeFinset
      have hss_E : E_in ⊂ t.inducedEdgeFinset A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hE_sub, fun hEq ↦ ?_⟩
        rw [hEq, hcard_EA] at hcard_Ein
        omega
      obtain ⟨⟨u, v⟩, huvA, huv_not⟩ := Finset.exists_of_ssubset hss_E
      obtain ⟨huv_e, huA, hvA⟩ := mem_inducedEdgeFinset_iff.mp huvA
      rw [← hcov, Finset.mem_biUnion] at huA hvA
      obtain ⟨B₁, hB₁M, huB₁⟩ := huA
      obtain ⟨B₂, hB₂M, hvB₂⟩ := hvA
      have hBne : B₁ ≠ B₂ := by
        rintro rfl
        exact huv_not (Finset.mem_biUnion.mpr ⟨B₁, hB₁M,
          mem_inducedEdgeFinset_iff.mpr ⟨huv_e, huB₁, hvB₂⟩⟩)
      have hB₁τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁M).1).1
      have hB₂τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂M).1).1
      have hdisj12 : Disjoint B₁ B₂ := hpw hB₁M hB₂M hBne
      have htubeU : t.IsTube (B₁ ∪ B₂) :=
        (isTube_union_of_crossing_edge ht (hT B₁ hB₁τ) (hT B₂ hB₂τ) hdisj12 huv_e huB₁ hvB₂).1
      let W := B₁ ∪ B₂
      have hW_ss_A : W ⊂ A := by
        have hWsub : W ⊆ A :=
          Finset.union_subset (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁M).1).2.subset
            (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂M).1).2.subset
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hWsub, fun hEq ↦ ?_⟩
        have hsubM : (M \ {B₁, B₂}).Nonempty := by
          have hc : ({B₁, B₂} : Finset (Finset α)).card ≤ 2 := Finset.card_insert_le B₁ {B₂}
          have hsd : 1 ≤ (M \ {B₁, B₂}).card := by
            have := Finset.card_sdiff_add_card_inter M {B₁, B₂}
            have hinter : (M ∩ {B₁, B₂}).card ≤ ({B₁, B₂} : Finset (Finset α)).card :=
              Finset.card_le_card Finset.inter_subset_right
            omega
          exact Finset.card_pos.mp hsd
        obtain ⟨B₃, hB₃sd⟩ := hsubM
        obtain ⟨hB₃M, hB₃not⟩ := Finset.mem_sdiff.mp hB₃sd
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hB₃not
        obtain ⟨z, hz₃⟩ := (hT B₃ (Finset.mem_filter.mp (Finset.mem_filter.mp hB₃M).1).1).nonempty
        have hzA : z ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₃M).1).2.subset hz₃
        rw [← hEq] at hzA
        rcases Finset.mem_union.mp hzA with hz₁ | hz₂
        · exact Finset.disjoint_left.mp (hpw hB₃M hB₁M hB₃not.1) hz₃ hz₁
        · exact Finset.disjoint_left.mp (hpw hB₃M hB₂M hB₃not.2) hz₃ hz₂
      have hW_not_τ : W ∉ τ := by
        intro hWτ
        have hWP : W ∈ P := Finset.mem_filter.mpr ⟨hWτ, hW_ss_A⟩
        have hEq : W = B₁ := (Finset.mem_filter.mp hB₁M).2 W hWP Finset.subset_union_left
        obtain ⟨z, hz₂⟩ := (hT B₂ hB₂τ).nonempty
        have hz₁ : z ∈ B₁ := hEq ▸ Finset.mem_union_right B₁ hz₂
        exact Finset.disjoint_left.mp hdisj12 hz₁ hz₂
      have hLW : IsLaminar (insert W τ) := by
        have hstep : ∀ C ∈ τ, (C ∩ W).Nonempty → C ⊆ W ∨ W ⊆ C := by
          intro C hCτ hCW
          have hCA : (C ∩ A).Nonempty := hCW.mono (Finset.inter_subset_inter_left hW_ss_A.subset)
          rcases hL C hCτ A hA hCA with hCsubA | hAsubC
          · by_cases hCA_eq : C = A
            · exact Or.inr (hCA_eq ▸ hW_ss_A.subset)
            · have hCP : C ∈ P :=
                Finset.mem_filter.mpr ⟨hCτ, Finset.ssubset_iff_subset_ne.mpr ⟨hCsubA, hCA_eq⟩⟩
              obtain ⟨D, hDM, hCD⟩ := hex_max C hCP
              obtain ⟨x, hxCW⟩ := hCW
              obtain ⟨hxC, hxW⟩ := Finset.mem_inter.mp hxCW
              rcases Finset.mem_union.mp hxW with hx₁ | hx₂
              · have hDB₁ : D = B₁ := by
                  by_contra hne'
                  exact Finset.disjoint_left.mp (hpw hDM hB₁M hne') (hCD hxC) hx₁
                exact Or.inl (hCD.trans (hDB₁ ▸ Finset.subset_union_left))
              · have hDB₂ : D = B₂ := by
                  by_contra hne'
                  exact Finset.disjoint_left.mp (hpw hDM hB₂M hne') (hCD hxC) hx₂
                exact Or.inl (hCD.trans (hDB₂ ▸ Finset.subset_union_right))
          · exact Or.inr (hW_ss_A.subset.trans hAsubC)
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXτ <;>
          rcases Finset.mem_insert.mp hY with rfl | hYτ
        · exact Or.inl (Finset.Subset.refl W)
        · exact (hstep Y hYτ (Finset.inter_comm W Y ▸ hXY)).symm
        · exact hstep X hXτ hXY
        · exact hL X hXτ Y hYτ hXY
      have hTW : ∀ U ∈ insert W τ, t.IsTube U := by
        intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hUτ
        · exact htubeU
        · exact hT U hUτ
      have hEq := hmax (insert W τ) hLW hTW (Finset.subset_insert _ _)
      exact hW_not_τ (hEq ▸ Finset.mem_insert_self W τ)

/-- **Cardinality characterization of binary tubings**: a family `τ` of tubes of a distinct-label
tree `t` is a binary tubing iff `τ` is laminar and has cardinality `2 * t.nodeCount - 1`. -/
theorem isBinaryTubing_iff_laminar_card {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (τ : Finset (Finset α)) :
    t.IsBinaryTubing τ ↔
      IsLaminar τ ∧ (∀ U ∈ τ, t.IsTube U) ∧ τ.card = 2 * t.nodeCount - 1 := by
  refine ⟨fun hτ ↦ ⟨hτ.isLaminar, fun U hU ↦ hτ.isTube hU, card_eq_of_isBinaryTubing ht hτ⟩,
    fun ⟨hL, hT, hcard⟩ ↦ (isBinaryTubing_iff_maximal_laminar ht τ).mpr ⟨hL, hT, ?_⟩⟩
  intro τ' hL' hT' hsub
  have hvcard := card_vertexFinset_of_isDistinctLabels ht
  have hc' : τ'.card ≤ 2 * t.nodeCount - 1 := by
    rw [← hvcard]
    exact card_laminar_le t.vertexFinset_nonempty hL'
      fun A hA ↦ ⟨(hT' A hA).nonempty, (hT' A hA).subset_vertexFinset⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Canonical `3`-vertex labeled corolla `node 0 [node 1 [], node 2 []]`. -/
def corollaThree : OrderedTree ℕ := node 0 [node 1 [], node 2 []]

/-- Family of all six tubes `{{0, 1, 2}, {0, 1}, {0, 2}, {0}, {1}, {2}}` of `corollaThree`. -/
def corollaAllTubes : Finset (Finset ℕ) :=
  {{0, 1, 2}, {0, 1}, {0, 2}, {0}, {1}, {2}}

private theorem corollaThree_vertexFinset : corollaThree.vertexFinset = {0, 1, 2} := by
  ext x
  simp only [corollaThree, vertexFinset_node, Finset.mem_insert,
    Finset.mem_biUnion, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨c, rfl | rfl, hc⟩) <;> simp_all [vertexFinset_node]
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨node 1 [], Or.inl rfl, by simp [vertexFinset_node]⟩
    · exact Or.inr ⟨node 2 [], Or.inr rfl, by simp [vertexFinset_node]⟩

private theorem corollaThree_edgeFinset : corollaThree.edgeFinset = {(1, 0), (2, 0)} := by
  ext ⟨a, b⟩
  simp only [corollaThree, edgeFinset_node, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨c, rfl | rfl, hc⟩ <;> simp_all [edgeFinset_node, label_node]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨node 1 [], Or.inl rfl, Or.inl (by simp [label_node])⟩
    · exact ⟨node 2 [], Or.inr rfl, Or.inl (by simp [label_node])⟩

/-- **Sharpness of laminarity**: on the `3`-vertex corolla `corollaThree`, the `6`-element family
`corollaAllTubes` consists of tubes, contains `corollaThree.vertexFinset`, and bipartitions every
member of cardinality at least `2` inside `corollaAllTubes`, yet is non-laminar and has cardinality
`6 ≠ 5 = 2 * 3 - 1`. -/
theorem corollaWitness_not_isLaminar :
    corollaThree.IsDistinctLabels ∧
    (∀ U ∈ corollaAllTubes, corollaThree.IsTube U) ∧
    corollaThree.vertexFinset ∈ corollaAllTubes ∧
    (∀ A ∈ corollaAllTubes, 2 ≤ A.card →
      ∃ B₁ ∈ corollaAllTubes, ∃ B₂ ∈ corollaAllTubes, Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A) ∧
    ¬ IsLaminar corollaAllTubes ∧
    corollaAllTubes.card = 6 ∧
    2 * corollaThree.nodeCount - 1 = 5 := by
  have hD : corollaThree.IsDistinctLabels := by decide
  have hV := corollaThree_vertexFinset
  have hE := corollaThree_edgeFinset
  have hTubes : ∀ U ∈ corollaAllTubes, corollaThree.IsTube U := by
    intro U hU
    simp only [corollaAllTubes, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [hV] using isTube_vertexFinset hD
    · refine (isTube_def corollaThree {0, 1}).mpr ⟨by decide, by rw [hV]; decide, ?_⟩
      have hfilt : corollaThree.inducedEdgeFinset {0, 1} = {(1, 0)} := by
        ext ⟨a, b⟩
        rw [mem_inducedEdgeFinset_iff, hE]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [hfilt]; decide
    · refine (isTube_def corollaThree {0, 2}).mpr ⟨by decide, by rw [hV]; decide, ?_⟩
      have hfilt : corollaThree.inducedEdgeFinset {0, 2} = {(2, 0)} := by
        ext ⟨a, b⟩
        rw [mem_inducedEdgeFinset_iff, hE]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [hfilt]; decide
    · exact isTube_singleton hD (by rw [hV]; decide)
    · exact isTube_singleton hD (by rw [hV]; decide)
    · exact isTube_singleton hD (by rw [hV]; decide)
  refine ⟨hD, hTubes, by rw [hV]; decide, by decide, by decide, by decide, ?_⟩
  rw [← card_vertexFinset_of_isDistinctLabels hD, hV]
  decide

end LaminarBoundAndMaximality

end OrderedTree
