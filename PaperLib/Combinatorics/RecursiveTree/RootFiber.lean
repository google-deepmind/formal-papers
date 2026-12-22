module

public import PaperLib.Combinatorics.RecursiveTree.BinaryTubing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Edge–Bipartition Bijection, Upper/Lower Tubes, and Nested Root Fibers

Builds on `PaperLib.Combinatorics.RecursiveTree.BinaryTubing` to decompose every binary
tubing `τ` of a distinct-label plane rooted tree `t` into upper tubes (`OrderedTree.upperTubes`)
and lower tubes (`OrderedTree.lowerTubes`), construct the edge–bipartition bijection
(`OrderedTree.bipartitionEdge`, `OrderedTree.bipartitionEquivEdge`) and lower-tube–vertex
bijection (`OrderedTree.lowerTubesEquivVertex`), and establish the nested root-fiber structure
(`OrderedTree.rootFiber`, `OrderedTree.rootMultiplicity`, `OrderedTree.lowerTubeAt`) together
with `1 ≤ b(v, τ)`, `∑ v ∈ t.vertexFinset, b(v, τ) = 2 * t.nodeCount - 1`, and the exact count
`b(v, τ) - 1` of upper tubes rooted at `v`. All results are proved under standard Lean axioms.

## Main declarations

- `OrderedTree.nonSingletonTubes`, `OrderedTree.upperPart`, `OrderedTree.lowerPart`,
  `OrderedTree.upperTubes`, `OrderedTree.lowerTubes`: non-singleton tubes and upper/lower parts.
- `OrderedTree.bipartitionEdge`, `OrderedTree.bipartitionEquivEdge`,
  `OrderedTree.lowerTubesEquivVertex`: edge–bipartition and lower-tube–vertex bijections.
- `OrderedTree.rootFiber`, `OrderedTree.rootMultiplicity`, `OrderedTree.lowerTubeAt`,
  `OrderedTree.rootFiber_pairwise_ssubset_or`, `OrderedTree.lowerTube_mem_rootFiber`,
  `OrderedTree.subset_of_mem_rootFiber`, `OrderedTree.one_le_rootMultiplicity`,
  `OrderedTree.sum_rootMultiplicity`, `OrderedTree.card_upperTubes_rootFiber`: nested root fibers
  and root multiplicities.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace OrderedTree

section UpperLowerAndRootFibers

/-- Non-singleton members `{A ∈ τ | 2 ≤ A.card}` of a subset family `τ`. -/
def nonSingletonTubes {α : Type*} (τ : Finset (Finset α)) : Finset (Finset α) :=
  τ.filter fun A ↦ 2 ≤ A.card

/-- Definitional characterization of `OrderedTree.nonSingletonTubes`. -/
theorem nonSingletonTubes_def {α : Type*} (τ : Finset (Finset α)) :
    nonSingletonTubes τ = τ.filter fun A ↦ 2 ≤ A.card := by rfl

@[simp, grind =]
theorem mem_nonSingletonTubes_iff {α : Type*} {τ : Finset (Finset α)} {A : Finset α} :
    A ∈ nonSingletonTubes τ ↔ A ∈ τ ∧ 2 ≤ A.card :=
  Finset.mem_filter

variable {α : Type*} [DecidableEq α]

/-- Upper part `B_up(A)` of the bipartition of `A` in `τ` (containing `t.tubeRoot A` when
`A ∈ nonSingletonTubes τ` in a binary tubing `τ` of `t`, defaulting to `A` otherwise). -/
noncomputable def upperPart (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    Finset α := by
  classical
  exact if h : ∃ B ∈ τ, A \ B ∈ τ ∧ B ⊂ A ∧ t.tubeRoot A ∈ B then h.choose else A

/-- Lower part `B_low(A) = A \ B_up(A)` of the bipartition of `A` in `τ`. -/
noncomputable def lowerPart (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    Finset α :=
  A \ t.upperPart τ A

/-- Definitional characterization of `OrderedTree.lowerPart`. -/
theorem lowerPart_def (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    t.lowerPart τ A = A \ t.upperPart τ A := by rfl

/-- `t.upperPart τ A` is always a subset of `A`. -/
theorem upperPart_subset (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    t.upperPart τ A ⊆ A := by
  classical
  dsimp only [upperPart]
  split_ifs with h
  · exact h.choose_spec.2.2.1.subset
  · exact Finset.Subset.refl A

/-- `t.upperPart τ A` and `t.lowerPart τ A` are always disjoint. -/
theorem disjoint_upperPart_lowerPart (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    Disjoint (t.upperPart τ A) (t.lowerPart τ A) :=
  Finset.disjoint_sdiff

/-- `t.upperPart τ A ∪ t.lowerPart τ A = A` always holds. -/
@[simp, grind =]
theorem upperPart_union_lowerPart (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    t.upperPart τ A ∪ t.lowerPart τ A = A :=
  Finset.union_sdiff_of_subset (t.upperPart_subset τ A)

/-- Characterization of `upperPart` and `lowerPart` from any bipartition `B₁ ∪ B₂ = A` in `τ` with
`t.tubeRoot A ∈ B₁`. -/
theorem upperPart_and_lowerPart_eq_of_bipartition {t : OrderedTree α} {τ : Finset (Finset α)}
    (hτ : t.IsBinaryTubing τ) {A B₁ B₂ : Finset α}
    (hB₁ : B₁ ∈ τ) (hB₂ : B₂ ∈ τ) (hdisj : Disjoint B₁ B₂) (hun : B₁ ∪ B₂ = A)
    (hrt : t.tubeRoot A ∈ B₁) :
    t.upperPart τ A = B₁ ∧ t.lowerPart τ A = B₂ := by
  classical
  have hsdiff : A \ B₁ = B₂ := by
    rw [← hun]; exact Finset.union_sdiff_cancel_left hdisj
  have hB₁_ss : B₁ ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_left, fun hEq ↦ ?_⟩
    obtain ⟨y, hy₂⟩ := (hτ.isTube hB₂).nonempty
    exact Finset.disjoint_left.mp hdisj (hEq.symm ▸ hun ▸ Finset.mem_union_right _ hy₂) hy₂
  have hex : ∃ B ∈ τ, A \ B ∈ τ ∧ B ⊂ A ∧ t.tubeRoot A ∈ B :=
    ⟨B₁, hB₁, hsdiff ▸ hB₂, hB₁_ss, hrt⟩
  have hup_def : t.upperPart τ A = hex.choose := by
    dsimp only [upperPart]
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hCτ, hACτ, hCss, hrtC⟩ := hex.choose_spec
  have hdisjC : Disjoint hex.choose (A \ hex.choose) := Finset.disjoint_sdiff
  have hunC : hex.choose ∪ (A \ hex.choose) = A := Finset.union_sdiff_of_subset hCss.subset
  have hup : t.upperPart τ A = B₁ := by
    rw [hup_def]
    rcases bipartition_unique hτ hCτ hACτ hdisjC hunC hB₁ hB₂ hdisj hun with
      ⟨hEq, _⟩ | ⟨hEq, _⟩
    · exact hEq
    · exact absurd (hEq ▸ hrtC) (Finset.disjoint_left.mp hdisj hrt)
  exact ⟨hup, by rw [lowerPart_def, hup, hsdiff]⟩

/-- For any non-singleton tube `A` in a binary tubing `τ` of a distinct-label tree `t`, both
`t.upperPart τ A` and `t.lowerPart τ A` belong to `τ` as proper subtubes of `A`, with
`t.tubeRoot A ∈ t.upperPart τ A` and `t.tubeRoot A ∉ t.lowerPart τ A`. -/
theorem upperPart_and_lowerPart_spec {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {A : Finset α}
    (hA : A ∈ nonSingletonTubes τ) :
    t.upperPart τ A ∈ τ ∧ t.lowerPart τ A ∈ τ ∧
      t.upperPart τ A ⊂ A ∧ t.lowerPart τ A ⊂ A ∧
      t.tubeRoot A ∈ t.upperPart τ A ∧ t.tubeRoot A ∉ t.lowerPart τ A := by
  obtain ⟨hAτ, hA2⟩ := mem_nonSingletonTubes_iff.mp hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hdisj, hun⟩ := hτ.exists_bipartition hAτ hA2
  have hrtA : t.tubeRoot A ∈ A := tubeRoot_mem ht (hτ.isTube hAτ)
  have hrtA_un : t.tubeRoot A ∈ B₁ ∪ B₂ := hun ▸ hrtA
  rcases Finset.mem_union.mp hrtA_un with hrt₁ | hrt₂
  · obtain ⟨hup, hlow⟩ := upperPart_and_lowerPart_eq_of_bipartition hτ hB₁ hB₂ hdisj hun hrt₁
    rw [hup, hlow]
    refine ⟨hB₁, hB₂, ?_, ?_, hrt₁, Finset.disjoint_left.mp hdisj hrt₁⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_left, fun hEq ↦ ?_⟩
      obtain ⟨y, hy₂⟩ := (hτ.isTube hB₂).nonempty
      exact Finset.disjoint_left.mp hdisj (hEq.symm ▸ hun ▸ Finset.mem_union_right _ hy₂) hy₂
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_right, fun hEq ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj hrt₁ (hEq.symm ▸ hrtA)
  · obtain ⟨hup, hlow⟩ := upperPart_and_lowerPart_eq_of_bipartition hτ hB₂ hB₁ hdisj.symm
      (Finset.union_comm B₁ B₂ ▸ hun) hrt₂
    rw [hup, hlow]
    refine ⟨hB₂, hB₁, ?_, ?_, hrt₂, Finset.disjoint_right.mp hdisj hrt₂⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_right, fun hEq ↦ ?_⟩
      obtain ⟨y, hy₁⟩ := (hτ.isTube hB₁).nonempty
      exact Finset.disjoint_left.mp hdisj hy₁ (hEq.symm ▸ hun ▸ Finset.mem_union_left _ hy₁)
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hun ▸ Finset.subset_union_left, fun hEq ↦ ?_⟩
      exact Finset.disjoint_right.mp hdisj hrt₂ (hEq.symm ▸ hrtA)

/-- For any non-singleton tube `A` in a binary tubing `τ` of `t`,
`t.tubeRoot (t.upperPart τ A) = t.tubeRoot A`. -/
@[simp, grind =]
theorem tubeRoot_upperPart {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {A : Finset α}
    (hA : A ∈ nonSingletonTubes τ) :
    t.tubeRoot (t.upperPart τ A) = t.tubeRoot A := by
  obtain ⟨hupτ, _, hup_ss, _, hrt_in, _⟩ := upperPart_and_lowerPart_spec ht hτ hA
  have hAt := hτ.isTube (mem_nonSingletonTubes_iff.mp hA).1
  symm
  exact eq_tubeRoot_of_notMem_parent ht (hτ.isTube hupτ) hrt_in fun p hp ↦
    tubeRoot_notMem_parent ht hAt p (hup_ss.subset hp)

/-- Upper tubes `{t.upperPart τ A | A ∈ nonSingletonTubes τ}` of `τ`. -/
noncomputable def upperTubes (t : OrderedTree α) (τ : Finset (Finset α)) :
    Finset (Finset α) :=
  (nonSingletonTubes τ).image (t.upperPart τ)

/-- Definitional characterization of `OrderedTree.upperTubes`. -/
theorem upperTubes_def (t : OrderedTree α) (τ : Finset (Finset α)) :
    t.upperTubes τ = (nonSingletonTubes τ).image (t.upperPart τ) := by rfl

/-- Lower tubes `insert t.vertexFinset {t.lowerPart τ A | A ∈ nonSingletonTubes τ}` of `τ`. -/
noncomputable def lowerTubes (t : OrderedTree α) (τ : Finset (Finset α)) :
    Finset (Finset α) :=
  insert t.vertexFinset ((nonSingletonTubes τ).image (t.lowerPart τ))

/-- Definitional characterization of `OrderedTree.lowerTubes`. -/
theorem lowerTubes_def (t : OrderedTree α) (τ : Finset (Finset α)) :
    t.lowerTubes τ = insert t.vertexFinset ((nonSingletonTubes τ).image (t.lowerPart τ)) := by rfl

/-- In a binary tubing `τ` of a distinct-label tree `t`,
`(nonSingletonTubes τ).card = t.nodeCount - 1`. -/
theorem card_nonSingletonTubes {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    (nonSingletonTubes τ).card = t.nodeCount - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := τ) (p := fun A : Finset α ↦ 2 ≤ A.card)
  have hsing : (τ.filter fun A : Finset α ↦ ¬ 2 ≤ A.card) =
      t.vertexFinset.image (singleton : α → Finset α) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hAτ, hlt⟩
      have hpos := (hτ.isTube hAτ).nonempty.card_pos
      have hc1 : A.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      exact ⟨v, (hτ.isTube hAτ).subset_vertexFinset (Finset.mem_singleton_self v), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨singleton_mem_of_isBinaryTubing hτ hv, by simp⟩
  have hsing_card : (t.vertexFinset.image (singleton : α → Finset α)).card = t.nodeCount := by
    rw [Finset.card_image_of_injective _ (Finset.singleton_injective (α := α)),
      card_vertexFinset_of_isDistinctLabels ht]
  have htot := card_eq_of_isBinaryTubing ht hτ
  have hpos : 1 ≤ t.nodeCount := by
    rw [← card_vertexFinset_of_isDistinctLabels ht]
    exact t.vertexFinset_nonempty.card_pos
  rw [← nonSingletonTubes_def, hsing, hsing_card, htot] at hpart
  omega

/-- In a binary tubing `τ` of a distinct-label tree `t`, `upperTubes` and `lowerTubes` form a
disjoint partition of `τ` of cardinalities `t.nodeCount - 1` and `t.nodeCount`. -/
theorem upperTubes_and_lowerTubes_partition {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    t.upperTubes τ ∪ t.lowerTubes τ = τ ∧
    Disjoint (t.upperTubes τ) (t.lowerTubes τ) ∧
    (t.upperTubes τ).card = t.nodeCount - 1 ∧
    (t.lowerTubes τ).card = t.nodeCount := by
  have hun : t.upperTubes τ ∪ t.lowerTubes τ = τ := by
    ext C
    rw [Finset.mem_union]
    constructor
    · rintro (hup | hlow)
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (upperTubes_def t τ ▸ hup)
        exact (upperPart_and_lowerPart_spec ht hτ hA).1
      · rcases Finset.mem_insert.mp (lowerTubes_def t τ ▸ hlow) with rfl | hlow'
        · exact hτ.vertexFinset_mem
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hlow'
          exact (upperPart_and_lowerPart_spec ht hτ hA).2.1
    · intro hCτ
      by_cases hCv : C = t.vertexFinset
      · exact Or.inr (lowerTubes_def t τ ▸ hCv ▸ Finset.mem_insert_self _ _)
      · let S := τ.filter (C ⊂ ·)
        have hSne : S.Nonempty :=
          ⟨t.vertexFinset, Finset.mem_filter.mpr ⟨hτ.vertexFinset_mem,
            Finset.ssubset_iff_subset_ne.mpr ⟨(hτ.isTube hCτ).subset_vertexFinset, hCv⟩⟩⟩
        obtain ⟨A, hAS, hAmin⟩ := Finset.exists_min_image S Finset.card hSne
        obtain ⟨hAτ, hCA⟩ := Finset.mem_filter.mp hAS
        have hCpos := (hτ.isTube hCτ).nonempty.card_pos
        have hCltA := Finset.card_lt_card hCA
        have hA_ns : A ∈ nonSingletonTubes τ := mem_nonSingletonTubes_iff.mpr ⟨hAτ, by omega⟩
        obtain ⟨hupτ, hlowτ, hup_ss, hlow_ss, _, _⟩ := upperPart_and_lowerPart_spec ht hτ hA_ns
        rcases ssubset_subset_bipartition hτ.isLaminar hupτ hlowτ (hτ.isTube hupτ).nonempty
          (t.disjoint_upperPart_lowerPart τ A) (t.upperPart_union_lowerPart τ A)
          hCτ (hτ.isTube hCτ).nonempty hCA with hsub_up | hsub_low
        · by_cases hEq : C = t.upperPart τ A
          · exact Or.inl (upperTubes_def t τ ▸ hEq ▸ Finset.mem_image_of_mem _ hA_ns)
          · have hupS : t.upperPart τ A ∈ S :=
              Finset.mem_filter.mpr ⟨hupτ, Finset.ssubset_iff_subset_ne.mpr ⟨hsub_up, hEq⟩⟩
            exact absurd (Finset.card_lt_card hup_ss) (not_lt.mpr (hAmin _ hupS))
        · by_cases hEq : C = t.lowerPart τ A
          · exact Or.inr (lowerTubes_def t τ ▸
              Finset.mem_insert_of_mem (hEq ▸ Finset.mem_image_of_mem _ hA_ns))
          · have hlowS : t.lowerPart τ A ∈ S :=
              Finset.mem_filter.mpr ⟨hlowτ, Finset.ssubset_iff_subset_ne.mpr ⟨hsub_low, hEq⟩⟩
            exact absurd (Finset.card_lt_card hlow_ss) (not_lt.mpr (hAmin _ hlowS))
  have hc_ns := card_nonSingletonTubes ht hτ
  have hc_up : (t.upperTubes τ).card ≤ t.nodeCount - 1 := by
    rw [upperTubes_def]
    exact Finset.card_image_le.trans (le_of_eq hc_ns)
  have hc_low : (t.lowerTubes τ).card ≤ t.nodeCount := by
    have hpos : 1 ≤ t.nodeCount := by
      rw [← card_vertexFinset_of_isDistinctLabels ht]
      exact t.vertexFinset_nonempty.card_pos
    rw [lowerTubes_def]
    have h1 := Finset.card_insert_le t.vertexFinset ((nonSingletonTubes τ).image (t.lowerPart τ))
    have h2 : ((nonSingletonTubes τ).image (t.lowerPart τ)).card ≤ t.nodeCount - 1 :=
      Finset.card_image_le.trans (le_of_eq hc_ns)
    omega
  have hc_tot := card_eq_of_isBinaryTubing ht hτ
  have hsum := Finset.card_union_add_card_inter (t.upperTubes τ) (t.lowerTubes τ)
  rw [hun, hc_tot] at hsum
  have hinter : (t.upperTubes τ ∩ t.lowerTubes τ).card = 0 := by omega
  refine ⟨hun, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter),
    by omega, by omega⟩

/-- Unique directed edge `e_A ∈ E(t|_A)` crossing between `t.lowerPart τ A` and `t.upperPart τ A`
(defaulting to `(t.label, t.label)` off `nonSingletonTubes τ`). -/
noncomputable def bipartitionEdge (t : OrderedTree α) (τ : Finset (Finset α)) (A : Finset α) :
    α × α :=
  let cross := t.inducedEdgeFinset A \
    (t.inducedEdgeFinset (t.upperPart τ A) ∪ t.inducedEdgeFinset (t.lowerPart τ A))
  if h : cross.card = 1 then (Finset.card_eq_one.mp h).choose else (t.label, t.label)

/-- Specification of `t.bipartitionEdge τ A` for `A ∈ nonSingletonTubes τ`: `t.bipartitionEdge τ A`
is the unique edge in `t.inducedEdgeFinset A` crossing between `t.lowerPart τ A` and
`t.upperPart τ A`, with first coordinate `t.tubeRoot (t.lowerPart τ A) ∈ t.lowerPart τ A` and
second coordinate in `t.upperPart τ A`. -/
theorem bipartitionEdge_spec {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {A : Finset α}
    (hA : A ∈ nonSingletonTubes τ) :
    t.bipartitionEdge τ A ∈ t.inducedEdgeFinset A ∧
      (t.bipartitionEdge τ A).1 = t.tubeRoot (t.lowerPart τ A) ∧
      (t.bipartitionEdge τ A).1 ∈ t.lowerPart τ A ∧
      (t.bipartitionEdge τ A).2 ∈ t.upperPart τ A ∧
      t.inducedEdgeFinset A =
        insert (t.bipartitionEdge τ A)
          (t.inducedEdgeFinset (t.upperPart τ A) ∪ t.inducedEdgeFinset (t.lowerPart τ A)) := by
  obtain ⟨hupτ, hlowτ, hup_ss, hlow_ss, _, _⟩ := upperPart_and_lowerPart_spec ht hτ hA
  have hAt := hτ.isTube (mem_nonSingletonTubes_iff.mp hA).1
  have hupt := hτ.isTube hupτ
  have hlowt := hτ.isTube hlowτ
  have hdisj := t.disjoint_upperPart_lowerPart τ A
  have hun := t.upperPart_union_lowerPart τ A
  let E_sub := t.inducedEdgeFinset (t.upperPart τ A) ∪ t.inducedEdgeFinset (t.lowerPart τ A)
  have hE_sub : E_sub ⊆ t.inducedEdgeFinset A := by
    refine Finset.union_subset ?_ ?_
    · intro e he
      obtain ⟨het, h1, h2⟩ := mem_inducedEdgeFinset_iff.mp he
      exact mem_inducedEdgeFinset_iff.mpr ⟨het, hup_ss.subset h1, hup_ss.subset h2⟩
    · intro e he
      obtain ⟨het, h1, h2⟩ := mem_inducedEdgeFinset_iff.mp he
      exact mem_inducedEdgeFinset_iff.mpr ⟨het, hlow_ss.subset h1, hlow_ss.subset h2⟩
  have hdisj_E : Disjoint (t.inducedEdgeFinset (t.upperPart τ A))
      (t.inducedEdgeFinset (t.lowerPart τ A)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Finset.disjoint_left.mp hdisj (mem_inducedEdgeFinset_iff.mp he₁).2.1
      (mem_inducedEdgeFinset_iff.mp he₂).2.1
  have hcard_cross : (t.inducedEdgeFinset A \ E_sub).card = 1 := by
    rw [Finset.card_sdiff_of_subset hE_sub, Finset.card_union_of_disjoint hdisj_E,
      hAt.card_inducedEdgeFinset, hupt.card_inducedEdgeFinset, hlowt.card_inducedEdgeFinset]
    have hcA : A.card = (t.upperPart τ A).card + (t.lowerPart τ A).card := by
      conv_lhs => rw [← hun]
      exact Finset.card_union_of_disjoint hdisj
    have hp₁ := hupt.nonempty.card_pos
    have hp₂ := hlowt.nonempty.card_pos
    omega
  have he_def : t.bipartitionEdge τ A = (Finset.card_eq_one.mp hcard_cross).choose := by
    dsimp only [bipartitionEdge]
    exact dite_eq_left_of_eq_true (eq_true hcard_cross)
  have hspec : t.inducedEdgeFinset A \ E_sub = {t.bipartitionEdge τ A} := by
    rw [he_def]
    exact (Finset.card_eq_one.mp hcard_cross).choose_spec
  have he_mem : t.bipartitionEdge τ A ∈ t.inducedEdgeFinset A \ E_sub := by
    rw [hspec]; exact Finset.mem_singleton_self _
  obtain ⟨heA, he_not⟩ := Finset.mem_sdiff.mp he_mem
  obtain ⟨het, he1A, he2A⟩ := mem_inducedEdgeFinset_iff.mp heA
  have he1A_un : (t.bipartitionEdge τ A).1 ∈ t.upperPart τ A ∪ t.lowerPart τ A :=
    (Finset.ext_iff.mp hun _).mpr he1A
  have he2A_un : (t.bipartitionEdge τ A).2 ∈ t.upperPart τ A ∪ t.lowerPart τ A :=
    (Finset.ext_iff.mp hun _).mpr he2A
  have hcross_dir : (t.bipartitionEdge τ A).1 ∈ t.lowerPart τ A ∧
      (t.bipartitionEdge τ A).2 ∈ t.upperPart τ A := by
    rcases Finset.mem_union.mp he1A_un with h1u | h1l <;>
      rcases Finset.mem_union.mp he2A_un with h2u | h2l
    · exact absurd (Finset.mem_union_left _ (mem_inducedEdgeFinset_iff.mpr ⟨het, h1u, h2u⟩)) he_not
    · exfalso
      have h1_rt : (t.bipartitionEdge τ A).1 = t.tubeRoot (t.upperPart τ A) := by
        by_contra hne
        have h2u := parent_mem_of_isTube_of_ne_tubeRoot ht hupt h1u hne het
        exact Finset.disjoint_left.mp hdisj h2u h2l
      rw [tubeRoot_upperPart ht hτ hA] at h1_rt
      exact tubeRoot_notMem_parent ht hAt (t.bipartitionEdge τ A).2 (hlow_ss.subset h2l)
        (h1_rt ▸ het)
    · exact ⟨h1l, h2u⟩
    · exact absurd (Finset.mem_union_right _ (mem_inducedEdgeFinset_iff.mpr ⟨het, h1l, h2l⟩)) he_not
  have h1_rt_low : (t.bipartitionEdge τ A).1 = t.tubeRoot (t.lowerPart τ A) := by
    by_contra hne
    have h2l := parent_mem_of_isTube_of_ne_tubeRoot ht hlowt hcross_dir.1 hne het
    exact Finset.disjoint_left.mp hdisj hcross_dir.2 h2l
  have hins : t.inducedEdgeFinset A = insert (t.bipartitionEdge τ A) E_sub := by
    ext x
    rw [Finset.mem_insert, ← Finset.mem_singleton, ← hspec, Finset.mem_sdiff]
    by_cases hx : x ∈ E_sub
    · simp [hx, hE_sub hx]
    · simp [hx]
  exact ⟨heA, h1_rt_low, hcross_dir.1, hcross_dir.2, hins⟩

/-- **Edge–bipartition bijection** ( part 1): on a
distinct-label tree `t` with binary tubing `τ`, `A ↦ t.bipartitionEdge τ A` defines a bijection
between `nonSingletonTubes τ` and `t.edgeFinset`. -/
noncomputable def bipartitionEquivEdge {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    {A // A ∈ nonSingletonTubes τ} ≃ {e // e ∈ t.edgeFinset} := by
  let f : {A // A ∈ nonSingletonTubes τ} → {e // e ∈ t.edgeFinset} := fun A ↦
    ⟨t.bipartitionEdge τ A.val,
      (mem_inducedEdgeFinset_iff.mp (bipartitionEdge_spec ht hτ A.property).1).1⟩
  have hinj : Function.Injective f := by
    intro A₁ A₂ hEq
    have he : t.bipartitionEdge τ A₁.val = t.bipartitionEdge τ A₂.val := congrArg Subtype.val hEq
    obtain ⟨heA₁, _, he1_low₁, he2_up₁, _⟩ := bipartitionEdge_spec ht hτ A₁.property
    obtain ⟨heA₂, _, he1_low₂, he2_up₂, _⟩ := bipartitionEdge_spec ht hτ A₂.property
    have hA₁τ := (mem_nonSingletonTubes_iff.mp A₁.property).1
    have hA₂τ := (mem_nonSingletonTubes_iff.mp A₂.property).1
    have hu_in : (t.bipartitionEdge τ A₁.val).1 ∈ A₁.val ∩ A₂.val :=
      Finset.mem_inter.mpr ⟨(mem_inducedEdgeFinset_iff.mp heA₁).2.1,
        he ▸ (mem_inducedEdgeFinset_iff.mp heA₂).2.1⟩
    apply Subtype.ext
    rcases (isLaminar_def _).mp hτ.isLaminar A₁.val hA₁τ A₂.val hA₂τ ⟨_, hu_in⟩ with h12 | h21
    · by_contra hne
      obtain ⟨hup₂, hlow₂, _, _, _, _⟩ := upperPart_and_lowerPart_spec ht hτ A₂.property
      rcases ssubset_subset_bipartition hτ.isLaminar hup₂ hlow₂ (hτ.isTube hup₂).nonempty
        (t.disjoint_upperPart_lowerPart τ A₂.val) (t.upperPart_union_lowerPart τ A₂.val)
        hA₁τ (hτ.isTube hA₁τ).nonempty (Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne⟩) with
        hsub_up | hsub_low
      · have h1_up₂ := hsub_up (mem_inducedEdgeFinset_iff.mp heA₁).2.1
        rw [he] at h1_up₂
        exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A₂.val) h1_up₂ he1_low₂
      · have h2_low₂ := hsub_low (mem_inducedEdgeFinset_iff.mp heA₁).2.2
        rw [he] at h2_low₂
        exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A₂.val) he2_up₂ h2_low₂
    · by_contra hne
      obtain ⟨hup₁, hlow₁, _, _, _, _⟩ := upperPart_and_lowerPart_spec ht hτ A₁.property
      rcases ssubset_subset_bipartition hτ.isLaminar hup₁ hlow₁ (hτ.isTube hup₁).nonempty
        (t.disjoint_upperPart_lowerPart τ A₁.val) (t.upperPart_union_lowerPart τ A₁.val)
        hA₂τ (hτ.isTube hA₂τ).nonempty (Finset.ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hne⟩) with
        hsub_up | hsub_low
      · have h1_up₁ := hsub_up (he ▸ (mem_inducedEdgeFinset_iff.mp heA₂).2.1)
        exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A₁.val) h1_up₁ he1_low₁
      · have h2_low₁ := hsub_low (he ▸ (mem_inducedEdgeFinset_iff.mp heA₂).2.2)
        exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A₁.val) he2_up₁ h2_low₁
  have hcard : Fintype.card {A // A ∈ nonSingletonTubes τ} =
      Fintype.card {e // e ∈ t.edgeFinset} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_nonSingletonTubes ht hτ,
      card_edgeFinset_of_isDistinctLabels ht]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp, grind =]
theorem coe_bipartitionEquivEdge_apply {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ)
    (A : {A // A ∈ nonSingletonTubes τ}) :
    ((t.bipartitionEquivEdge ht hτ A) : α × α) = t.bipartitionEdge τ A.val := by rfl

/-- The inverse of `bipartitionEquivEdge` maps each directed edge `e = (u, v) ∈ t.edgeFinset` to
the unique inclusion-minimal tube in `τ` containing both `u` and `v`. -/
theorem symm_bipartitionEquivEdge_minimal {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) (e : {e // e ∈ t.edgeFinset}) :
    let A := ((t.bipartitionEquivEdge ht hτ).symm e).val
    e.val.1 ∈ A ∧ e.val.2 ∈ A ∧ ∀ A' ∈ τ, e.val.1 ∈ A' → e.val.2 ∈ A' → A ⊆ A' := by
  let A_sub := (t.bipartitionEquivEdge ht hτ).symm e
  have hfe : t.bipartitionEdge τ A_sub.val = e.val :=
    congrArg Subtype.val ((t.bipartitionEquivEdge ht hτ).apply_symm_apply e)
  obtain ⟨heA, _, he1_low, he2_up, _⟩ := bipartitionEdge_spec ht hτ A_sub.property
  obtain ⟨_, he1A, he2A⟩ := mem_inducedEdgeFinset_iff.mp heA
  rw [hfe] at he1A he2A he1_low he2_up
  refine ⟨he1A, he2A, fun A' hA'τ huA' hvA' ↦ ?_⟩
  have hAτ := (mem_nonSingletonTubes_iff.mp A_sub.property).1
  rcases (isLaminar_def _).mp hτ.isLaminar A_sub.val hAτ A' hA'τ
      ⟨e.val.1, Finset.mem_inter.mpr ⟨he1A, huA'⟩⟩ with
    hsub | hsup
  · exact hsub
  · by_cases hEq : A' = A_sub.val
    · exact hEq ▸ Finset.Subset.refl _
    · exfalso
      obtain ⟨hup, hlow, _, _, _, _⟩ := upperPart_and_lowerPart_spec ht hτ A_sub.property
      rcases ssubset_subset_bipartition hτ.isLaminar hup hlow (hτ.isTube hup).nonempty
        (t.disjoint_upperPart_lowerPart τ A_sub.val) (t.upperPart_union_lowerPart τ A_sub.val)
        hA'τ (hτ.isTube hA'τ).nonempty (Finset.ssubset_iff_subset_ne.mpr ⟨hsup, hEq⟩) with
        hsub_up | hsub_low
      · exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A_sub.val)
          (hsub_up huA') he1_low
      · exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A_sub.val)
          he2_up (hsub_low hvA')

/-- **Lower-tubes–vertex bijection** ( part 2):
restricting `t.tubeRoot` to `t.lowerTubes τ` defines a bijection onto `t.vertexFinset`. -/
noncomputable def lowerTubesEquivVertex {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    {L // L ∈ t.lowerTubes τ} ≃ {v // v ∈ t.vertexFinset} := by
  have hpart := upperTubes_and_lowerTubes_partition ht hτ
  have hL_in_τ : ∀ L ∈ t.lowerTubes τ, L ∈ τ :=
    fun L hL ↦ hpart.1 ▸ Finset.mem_union_right _ hL
  let f : {L // L ∈ t.lowerTubes τ} → {v // v ∈ t.vertexFinset} := fun L ↦
    ⟨t.tubeRoot L.val,
      (hτ.isTube (hL_in_τ L.val L.property)).subset_vertexFinset
        (tubeRoot_mem ht (hτ.isTube (hL_in_τ L.val L.property)))⟩
  have hinj : Function.Injective f := by
    intro L₁ L₂ hEq
    have hrt : t.tubeRoot L₁.val = t.tubeRoot L₂.val := congrArg Subtype.val hEq
    apply Subtype.ext
    have hL₁_mem :
        L₁.val ∈ insert t.vertexFinset ((nonSingletonTubes τ).image (t.lowerPart τ)) := by
      rw [← lowerTubes_def]; exact L₁.property
    have hL₂_mem :
        L₂.val ∈ insert t.vertexFinset ((nonSingletonTubes τ).image (t.lowerPart τ)) := by
      rw [← lowerTubes_def]; exact L₂.property
    rcases Finset.mem_insert.mp hL₁_mem with h₁ | h₁ <;>
      rcases Finset.mem_insert.mp hL₂_mem with h₂ | h₂
    · exact h₁.trans h₂.symm
    · exfalso
      obtain ⟨A₂, hA₂, hL₂⟩ := Finset.mem_image.mp h₂
      obtain ⟨heA₂, hfst₂, _, _, _⟩ := bipartitionEdge_spec ht hτ hA₂
      have het₂ : ((t.bipartitionEdge τ A₂).1, (t.bipartitionEdge τ A₂).2) ∈ t.edgeFinset :=
        (mem_inducedEdgeFinset_iff.mp heA₂).1
      rw [h₁, tubeRoot_vertexFinset ht, ← hL₂, ← hfst₂] at hrt
      rw [← hrt] at het₂
      exact fst_not_label_of_mem_edgeFinset ht het₂
    · exfalso
      obtain ⟨A₁, hA₁, hL₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨heA₁, hfst₁, _, _, _⟩ := bipartitionEdge_spec ht hτ hA₁
      have het₁ : ((t.bipartitionEdge τ A₁).1, (t.bipartitionEdge τ A₁).2) ∈ t.edgeFinset :=
        (mem_inducedEdgeFinset_iff.mp heA₁).1
      rw [h₂, tubeRoot_vertexFinset ht, ← hL₁, ← hfst₁] at hrt
      rw [hrt] at het₁
      exact fst_not_label_of_mem_edgeFinset ht het₁
    · obtain ⟨A₁, hA₁, hL₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨A₂, hA₂, hL₂⟩ := Finset.mem_image.mp h₂
      obtain ⟨heA₁, hfst₁, _, _, _⟩ := bipartitionEdge_spec ht hτ hA₁
      obtain ⟨heA₂, hfst₂, _, _, _⟩ := bipartitionEdge_spec ht hτ hA₂
      rw [← hL₁, ← hL₂, ← hfst₁, ← hfst₂] at hrt
      have he_eq : t.bipartitionEdge τ A₁ = t.bipartitionEdge τ A₂ :=
        fst_injOn_edgeFinset ht (mem_inducedEdgeFinset_iff.mp heA₁).1
          (mem_inducedEdgeFinset_iff.mp heA₂).1 hrt
      have hsub_eq : (⟨A₁, hA₁⟩ : {A // A ∈ nonSingletonTubes τ}) = ⟨A₂, hA₂⟩ :=
        (t.bipartitionEquivEdge ht hτ).injective (Subtype.ext he_eq)
      have hA_eq : A₁ = A₂ := congrArg Subtype.val hsub_eq
      rw [← hL₁, ← hL₂, hA_eq]
  have hcard : Fintype.card {L // L ∈ t.lowerTubes τ} =
      Fintype.card {v // v ∈ t.vertexFinset} := by
    rw [Fintype.card_coe, Fintype.card_coe, hpart.2.2.2, card_vertexFinset_of_isDistinctLabels ht]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp, grind =]
theorem coe_lowerTubesEquivVertex_apply {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) (L : {L // L ∈ t.lowerTubes τ}) :
    ((t.lowerTubesEquivVertex ht hτ L) : α) = t.tubeRoot L.val := by
  dsimp only [lowerTubesEquivVertex]; rfl

/-- Root fiber `τ_v = {C ∈ τ | t.tubeRoot C = v}` of tubes in `τ` rooted at `v`. -/
noncomputable def rootFiber (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) :
    Finset (Finset α) :=
  τ.filter fun C ↦ t.tubeRoot C = v

/-- Definitional characterization of `OrderedTree.rootFiber`. -/
theorem rootFiber_def (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) :
    t.rootFiber τ v = τ.filter fun C ↦ t.tubeRoot C = v := by rfl

@[simp, grind =]
theorem mem_rootFiber_iff {t : OrderedTree α} {τ : Finset (Finset α)} {v : α} {C : Finset α} :
    C ∈ t.rootFiber τ v ↔ C ∈ τ ∧ t.tubeRoot C = v :=
  Finset.mem_filter

/-- Root multiplicity `b(v, τ) = (t.rootFiber τ v).card`: count of tubes in `τ` rooted at `v`. -/
noncomputable def rootMultiplicity (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) : ℕ :=
  (t.rootFiber τ v).card

/-- Definitional characterization of `OrderedTree.rootMultiplicity`. -/
theorem rootMultiplicity_def (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) :
    t.rootMultiplicity τ v = (t.rootFiber τ v).card := by rfl

/-- Unique lower tube in `t.lowerTubes τ` rooted at `v` (defined as the union of all lower tubes
in `τ` rooted at `v`, which is the single matching lower tube when `v ∈ t.vertexFinset`). -/
noncomputable def lowerTubeAt (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) : Finset α :=
  ((t.lowerTubes τ).filter fun L ↦ t.tubeRoot L = v).sup id

/-- Distinct tubes in any root fiber `t.rootFiber τ v` are comparable by strict subset inclusion
`C₁ ⊂ C₂ ∨ C₂ ⊂ C₁`. -/
theorem rootFiber_pairwise_ssubset_or {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} {C₁ C₂ : Finset α}
    (hC₁ : C₁ ∈ t.rootFiber τ v) (hC₂ : C₂ ∈ t.rootFiber τ v) (hne : C₁ ≠ C₂) :
    C₁ ⊂ C₂ ∨ C₂ ⊂ C₁ := by
  obtain ⟨h₁τ, hrt₁⟩ := mem_rootFiber_iff.mp hC₁
  obtain ⟨h₂τ, hrt₂⟩ := mem_rootFiber_iff.mp hC₂
  have hv₁ : v ∈ C₁ := hrt₁ ▸ tubeRoot_mem ht (hτ.isTube h₁τ)
  have hv₂ : v ∈ C₂ := hrt₂ ▸ tubeRoot_mem ht (hτ.isTube h₂τ)
  rcases (isLaminar_def _).mp hτ.isLaminar C₁ h₁τ C₂ h₂τ
      ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩ with h12 | h21
  · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne⟩)
  · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hne⟩)

/-- For every `v ∈ t.vertexFinset`, `{v}` belongs to `t.rootFiber τ v` and is contained in every
member of `t.rootFiber τ v`. -/
theorem singleton_mem_rootFiber {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    {v} ∈ t.rootFiber τ v ∧ ∀ C ∈ t.rootFiber τ v, {v} ⊆ C := by
  refine ⟨mem_rootFiber_iff.mpr ⟨singleton_mem_of_isBinaryTubing hτ hv, tubeRoot_singleton ht v⟩,
    fun C hC ↦ ?_⟩
  obtain ⟨hCτ, hrtC⟩ := mem_rootFiber_iff.mp hC
  exact Finset.singleton_subset_iff.mpr (hrtC ▸ tubeRoot_mem ht (hτ.isTube hCτ))

/-- For every `v ∈ t.vertexFinset`, `t.lowerTubeAt τ v` is the unique element of
`t.lowerTubes τ ∩ t.rootFiber τ v`. -/
theorem lowerTube_mem_rootFiber {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    t.lowerTubeAt τ v ∈ t.lowerTubes τ ∧
      t.lowerTubeAt τ v ∈ t.rootFiber τ v ∧
      (t.lowerTubes τ).filter (fun L ↦ t.tubeRoot L = v) = {t.lowerTubeAt τ v} := by
  let L₀ := (t.lowerTubesEquivVertex ht hτ).symm ⟨v, hv⟩
  have hrt₀ : t.tubeRoot L₀.val = v := by
    rw [← coe_lowerTubesEquivVertex_apply ht hτ L₀]
    exact congrArg Subtype.val ((t.lowerTubesEquivVertex ht hτ).apply_symm_apply ⟨v, hv⟩)
  have hfilt : (t.lowerTubes τ).filter (fun L ↦ t.tubeRoot L = v) = {L₀.val} := by
    ext L
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hL, hrt⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨L₀.property, hrt₀⟩⟩
    have hEq_sub : (⟨L, hL⟩ : {L // L ∈ t.lowerTubes τ}) = L₀ := by
      apply (t.lowerTubesEquivVertex ht hτ).injective
      apply Subtype.ext
      rw [coe_lowerTubesEquivVertex_apply, coe_lowerTubesEquivVertex_apply, hrt, hrt₀]
    exact congrArg Subtype.val hEq_sub
  have hlow_eq : t.lowerTubeAt τ v = L₀.val := by
    dsimp only [lowerTubeAt]
    rw [hfilt, Finset.sup_singleton, id_eq]
  have hL₀_τ : L₀.val ∈ τ :=
    (Finset.ext_iff.mp (upperTubes_and_lowerTubes_partition ht hτ).1 L₀.val).mp
      (Finset.mem_union_right _ L₀.property)
  rw [hlow_eq]
  exact ⟨L₀.property, mem_rootFiber_iff.mpr ⟨hL₀_τ, hrt₀⟩, hfilt⟩

/-- Every tube `C ∈ t.rootFiber τ v` is contained in `t.lowerTubeAt τ v` (so `t.lowerTubeAt τ v`
is the unique outermost tube in `t.rootFiber τ v`). -/
theorem subset_of_mem_rootFiber {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset)
    {C : Finset α} (hC : C ∈ t.rootFiber τ v) :
    C ⊆ t.lowerTubeAt τ v := by
  obtain ⟨hL_low, hL_rf, _⟩ := lowerTube_mem_rootFiber ht hτ hv
  obtain ⟨hCτ, hrtC⟩ := mem_rootFiber_iff.mp hC
  have hrtL := (mem_rootFiber_iff.mp hL_rf).2
  rcases Finset.mem_insert.mp (lowerTubes_def t τ ▸ hL_low) with hLv | hLim
  · rw [hLv]
    exact (hτ.isTube hCτ).subset_vertexFinset
  · obtain ⟨A, hA_ns, hLA⟩ := Finset.mem_image.mp hLim
    obtain ⟨heA, hfstA, he1_low, he2_up, _⟩ := bipartitionEdge_spec ht hτ hA_ns
    obtain ⟨het, _, he2A⟩ := mem_inducedEdgeFinset_iff.mp heA
    have he1_eq : (t.bipartitionEdge τ A).1 = v := by
      rw [hfstA, hLA, hrtL]
    have hvC : v ∈ C := hrtC ▸ tubeRoot_mem ht (hτ.isTube hCτ)
    have hvA : v ∈ A := he1_eq ▸ (mem_inducedEdgeFinset_iff.mp heA).2.1
    have hnot_A_sub_C : ¬ A ⊆ C := by
      intro hAC
      have hpC : (t.bipartitionEdge τ A).2 ∈ C := hAC he2A
      exact tubeRoot_notMem_parent ht (hτ.isTube hCτ) (t.bipartitionEdge τ A).2 hpC
        (hrtC.symm ▸ he1_eq ▸ het)
    have hAτ := (mem_nonSingletonTubes_iff.mp hA_ns).1
    rcases (isLaminar_def _).mp hτ.isLaminar C hCτ A hAτ
        ⟨v, Finset.mem_inter.mpr ⟨hvC, hvA⟩⟩ with hCA | hAC
    · have hCA_ss : C ⊂ A :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hCA, fun hEq ↦ hnot_A_sub_C (hEq ▸ Finset.Subset.refl A)⟩
      obtain ⟨hup, hlow, _, _, _, _⟩ := upperPart_and_lowerPart_spec ht hτ hA_ns
      rcases ssubset_subset_bipartition hτ.isLaminar hup hlow (hτ.isTube hup).nonempty
        (t.disjoint_upperPart_lowerPart τ A) (t.upperPart_union_lowerPart τ A)
        hCτ (hτ.isTube hCτ).nonempty hCA_ss with hsub_up | hsub_low
      · exfalso
        exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A)
          (hsub_up hvC) (he1_eq ▸ he1_low)
      · exact hLA ▸ hsub_low
    · exact absurd hAC hnot_A_sub_C

/-- For every `v ∈ t.vertexFinset`, `1 ≤ t.rootMultiplicity τ v`. -/
theorem one_le_rootMultiplicity {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    1 ≤ t.rootMultiplicity τ v :=
  Finset.card_pos.mpr ⟨{v}, (singleton_mem_rootFiber ht hτ hv).1⟩

/-- The root multiplicities `b(v, τ)` over `v ∈ t.vertexFinset` sum to `2 * t.nodeCount - 1`. -/
theorem sum_rootMultiplicity {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) :
    ∑ v ∈ t.vertexFinset, t.rootMultiplicity τ v = 2 * t.nodeCount - 1 := by
  have hbi : t.vertexFinset.biUnion (t.rootFiber τ) = τ := by
    ext C
    simp only [Finset.mem_biUnion, mem_rootFiber_iff]
    refine ⟨fun ⟨_, _, hCτ, _⟩ ↦ hCτ, fun hCτ ↦ ?_⟩
    have hCt := hτ.isTube hCτ
    exact ⟨t.tubeRoot C, hCt.subset_vertexFinset (tubeRoot_mem ht hCt), hCτ, rfl⟩
  have hpw : (t.vertexFinset : Set α).PairwiseDisjoint (t.rootFiber τ) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro C hC₁ hC₂
    exact hne ((mem_rootFiber_iff.mp hC₁).2.symm.trans (mem_rootFiber_iff.mp hC₂).2)
  have hcard := Finset.card_biUnion hpw
  rw [hbi, card_eq_of_isBinaryTubing ht hτ] at hcard
  exact hcard.symm

/-- For every `v ∈ t.vertexFinset`, the upper tubes in `t.rootFiber τ v` are precisely
`(t.rootFiber τ v).erase (t.lowerTubeAt τ v)`, of cardinality `t.rootMultiplicity τ v - 1`. -/
theorem card_upperTubes_rootFiber {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsBinaryTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    t.rootFiber τ v ∩ t.upperTubes τ = (t.rootFiber τ v).erase (t.lowerTubeAt τ v) ∧
      (t.rootFiber τ v ∩ t.upperTubes τ).card = t.rootMultiplicity τ v - 1 := by
  obtain ⟨hun, hdisj, _, _⟩ := upperTubes_and_lowerTubes_partition ht hτ
  obtain ⟨hL_low, hL_rf, hfilt⟩ := lowerTube_mem_rootFiber ht hτ hv
  have hEq : t.rootFiber τ v ∩ t.upperTubes τ = (t.rootFiber τ v).erase (t.lowerTubeAt τ v) := by
    ext C
    rw [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hC_rf, hC_up⟩
      refine ⟨fun hCL ↦ Finset.disjoint_left.mp hdisj (hCL ▸ hC_up) hL_low, hC_rf⟩
    · rintro ⟨hne, hC_rf⟩
      refine ⟨hC_rf, ?_⟩
      obtain ⟨hCτ, hrtC⟩ := mem_rootFiber_iff.mp hC_rf
      rw [← hun, Finset.mem_union] at hCτ
      rcases hCτ with hup | hlow
      · exact hup
      · have hC_in : C ∈ (t.lowerTubes τ).filter (fun L ↦ t.tubeRoot L = v) :=
          Finset.mem_filter.mpr ⟨hlow, hrtC⟩
        rw [hfilt, Finset.mem_singleton] at hC_in
        exact absurd hC_in hne
  refine ⟨hEq, ?_⟩
  rw [hEq, Finset.card_erase_of_mem hL_rf, rootMultiplicity_def]

end UpperLowerAndRootFibers

end OrderedTree
