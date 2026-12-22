/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Coordinate Dependence, Product Splitting, and Product Markov Bounds

This module develops reusable probability and measure-theoretic infrastructure on finite product
spaces `(i : ι) → α i` equipped with Mathlib's product measure `MeasureTheory.Measure.pi μ`,
extending Mathlib's `DependsOn`, `MeasureTheory.Measure.pi`,
`MeasurableEquiv.piEquivPiSubtypeProd`, `TauCeti.Probability.blockSigma`,
`TauCeti.measurePreserving_pi_fiberwise`, and `ProbabilityTheory.IsEventDependencyDigraph`.

## Main declarations

- `Function.essentialCoords`, `Function.essentialCoords_def`, `Function.mem_essentialCoords_iff`,
  `Function.dependsOn_iff_essentialCoords_subset`,
  `Function.essentialCoords_eq_iff_minimal_dependsOn`, `Function.essentialCoordFinset`:
  unique minimal set of coordinates that a map on `Π i, α i` depends on, and its `Finset` form
  on `[Fintype ι]`.
- `Function.shareCoord`, `Function.coordConflictGraph`,
  `Function.coordConflictGraph_neighbor_card_le`: coordinate sharing relation and conflict
  simple graph on families of multivariate maps.
- `Function.coordSlice`, `Function.essentialCoords_coordSlice_subset`,
  `Function.essentialCoordFinset_coordSlice_card_lt_of_not_disjoint`,
  `Function.shareCoord_of_shareCoord_coordSlice`,
  `Function.outNeighborFinsetIn_coordConflictGraph_coordSlice_card_add_one_le`,
  `MeasureTheory.integral_measurePi_split`, `MeasureTheory.lintegral_measurePi_split`,
  `MeasureTheory.measure_measurePi_split`, `MeasureTheory.measureReal_measurePi_split`:
  coordinate slicing along a decidable predicate `p : ι → Prop`, strict reduction of essential
  coordinates and conflict neighbors, and Fubini/Tonelli product factorization.
- `MeasureTheory.integral_measureReal_prod_preimage_mk`, `MeasureTheory.prodMarkov_threshold`,
  `MeasureTheory.prodMarkov_lt`, `MeasureTheory.prodMarkov_ge_of_pos`,
  `MeasureTheory.exists_not_prodMarkov_ge_of_measure_eq_zero`: product-space Markov inequality for
  horizontal section probabilities under `μ₁.prod μ₂`, including strict-inequality,
  positive-measure, and positive-threshold forms plus the sharp zero-measure counterexample to
  the unguarded non-strict inequality.
- `ProbabilityTheory.measurable_blockSigma_of_dependsOn`,
  `ProbabilityTheory.measurableSet_blockSigma_of_dependsOn`,
  `ProbabilityTheory.isEventDependencyDigraph_coordConflictGraph`: coordinate-support `σ`-algebra
  bridge connecting `DependsOn` to `TauCeti.Probability.blockSigma` and
  `ProbabilityTheory.IsEventDependencyDigraph`.
- `Function.coordLumpSignature`, `Function.coordLumpFiber`, `Function.coordLumpEquiv`,
  `MeasureTheory.coordLumpMeasure`, `MeasureTheory.coordLumpMeasurableEquiv`,
  `MeasureTheory.measurePreserving_coordLumpMeasurableEquiv`,
  `Function.dependsOn_coordLump_range_inl`, `Function.essentialCoordFinset_coordLump_card_le`,
  `Function.essentialCoordFinset_coordLump_le`, `Function.shareCoord_coordLump_of_shareCoord`,
  `Function.shareCoord_coordLump_iff_of_mem`, `Function.coordConflictGraph_coordLump`:
  coordinate-lumping equivalence grouping coordinates satisfying `p` by conflict signature inside
  `I` while preserving product measures, conflict structure, and coordinate-count bounds.
- `Function.exists_nontrivial_essentialCoords`,
  `ProbabilityTheory.exists_nontrivial_coordConflictGraph_and_markov`: domain-authentic positive
  and negative witnesses on `Fin 3 → Bool`, `Fin 4 → Bool`, and `Bool × Bool`.

## References

* Alexander Barvinok, *Computing the probability of intersection*, arXiv:2507.10329 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Function

section EssentialCoords

variable {ι : Type*} {α : ι → Type*} {β γ : Type*}

/-- The minimal set of coordinates that `f : (Π i, α i) → β` depends on: index `j` belongs to
`essentialCoords f` iff two tuples differing at most at `j` map to different values. -/
def essentialCoords (f : (Π i, α i) → β) : Set ι :=
  {j | ∃ x y : Π i, α i, (∀ i, i ≠ j → x i = y i) ∧ f x ≠ f y}

/-- Definitional unfolding of `Function.essentialCoords`. -/
lemma essentialCoords_def (f : (Π i, α i) → β) :
    essentialCoords f = {j | ∃ x y : Π i, α i, (∀ i, i ≠ j → x i = y i) ∧ f x ≠ f y} := rfl

/-- Membership characterization for `Function.essentialCoords`. -/
@[simp, grind =]
theorem mem_essentialCoords_iff {f : (Π i, α i) → β} {j : ι} :
    j ∈ essentialCoords f ↔ ∃ x y : Π i, α i, (∀ i, i ≠ j → x i = y i) ∧ f x ≠ f y := Iff.rfl

/-- Any coordinate set `s` that `f` depends on contains `essentialCoords f`. -/
theorem essentialCoords_subset_of_dependsOn {f : (Π i, α i) → β} {s : Set ι}
    (hf : DependsOn f s) : essentialCoords f ⊆ s := by
  intro j hj
  by_contra hjs
  obtain ⟨x, y, hxy, hne⟩ := mem_essentialCoords_iff.mp hj
  exact hne (hf fun i hi ↦ hxy i (fun hij ↦ hjs (hij ▸ hi)))

/-- On a finite index type `ι`, if `x` and `y` agree on `essentialCoords f`, they give `f x = f y`.
That is, `f` depends on `essentialCoords f`. -/
theorem dependsOn_essentialCoords [Finite ι] (f : (Π i, α i) → β) :
    DependsOn f (essentialCoords f) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro x y hagree
  have hstep : ∀ n : ℕ, ∀ z w : Π i, α i,
      (Finset.univ.filter (fun i ↦ z i ≠ w i)).card ≤ n →
      (∀ i ∈ essentialCoords f, z i = w i) → f z = f w := by
    intro n
    induction n with
    | zero =>
      intro z w hcard _
      have hempty : Finset.univ.filter (fun i ↦ z i ≠ w i) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have heq : z = w := funext fun i ↦ by
        by_contra hne
        have hi : i ∈ Finset.univ.filter (fun k ↦ z k ≠ w k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at hi
        exact Finset.notMem_empty i hi
      rw [heq]
    | succ n ih =>
      intro z w hcard hz_eq
      by_cases hzw : z = w
      · rw [hzw]
      · have hex : ∃ j, z j ≠ w j := by
          by_contra hall
          push Not at hall
          exact hzw (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hj_not : j ∉ essentialCoords f := fun hj_mem ↦ hj (hz_eq j hj_mem)
        let z' := Function.update z j (w j)
        have hzz' : f z = f z' := by
          by_contra hne
          apply hj_not
          exact mem_essentialCoords_iff.mpr ⟨z, z', fun i hi ↦ by simp [z', hi], hne⟩
        have hdiff_sub : Finset.univ.filter (fun i ↦ z' i ≠ w i) ⊆
            (Finset.univ.filter (fun i ↦ z i ≠ w i)).erase j := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hne'⟩
          by_cases hij : i = j
          · subst hij; simp [z'] at hne'
          · exact Finset.mem_erase.mpr
              ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa [z', hij] using hne'⟩⟩
        have hj_mem : j ∈ Finset.univ.filter (fun i ↦ z i ≠ w i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hcard_lt : (Finset.univ.filter (fun i ↦ z' i ≠ w i)).card ≤ n := by
          have hle := Finset.card_le_card hdiff_sub
          rw [Finset.card_erase_of_mem hj_mem] at hle
          omega
        have hz'_eq : ∀ i ∈ essentialCoords f, z' i = w i := by
          intro i hi
          have hij : i ≠ j := fun heq ↦ hj_not (heq ▸ hi)
          simpa [z', hij] using hz_eq i hi
        exact hzz'.trans (ih z' w hcard_lt hz'_eq)
  exact hstep (Finset.univ.filter (fun i ↦ x i ≠ y i)).card x y le_rfl hagree

/-- On a finite index type `ι`, `f` depends on `s` iff `essentialCoords f ⊆ s`. -/
theorem dependsOn_iff_essentialCoords_subset [Finite ι] {f : (Π i, α i) → β} {s : Set ι} :
    DependsOn f s ↔ essentialCoords f ⊆ s :=
  ⟨essentialCoords_subset_of_dependsOn, fun hs ↦ (dependsOn_essentialCoords f).mono hs⟩

/-- On a finite index type `ι`, `essentialCoords f` is the unique minimal set `s` such that
`DependsOn f s`. -/
theorem essentialCoords_eq_iff_minimal_dependsOn [Finite ι] {f : (Π i, α i) → β} {s : Set ι} :
    essentialCoords f = s ↔ DependsOn f s ∧ ∀ t, DependsOn f t → s ⊆ t := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hmin⟩ ↦ ?_⟩
  · subst h
    exact ⟨dependsOn_essentialCoords f, fun _ ht ↦ essentialCoords_subset_of_dependsOn ht⟩
  · exact Subset.antisymm (essentialCoords_subset_of_dependsOn hs)
      (hmin _ (dependsOn_essentialCoords f))

/-- A constant function has empty essential coordinates. -/
@[simp]
theorem essentialCoords_const (c : β) : essentialCoords (fun _ : Π i, α i ↦ c) = ∅ := by
  ext j; simp

/-- Postcomposing a function cannot enlarge its essential coordinates. -/
theorem essentialCoords_comp_subset (g : β → γ) (f : (Π i, α i) → β) :
    essentialCoords (g ∘ f) ⊆ essentialCoords f := by
  rintro j ⟨x, y, hxy, hne⟩
  exact ⟨x, y, hxy, fun hfx ↦ hne (congrArg g hfx)⟩

/-- An indicator with nonzero constant value `c ≠ 0` has the same essential coordinates as the
underlying membership predicate. -/
theorem essentialCoords_indicator_eq [Zero β] {c : β} (hc : c ≠ 0) (A : Set (Π i, α i)) :
    essentialCoords (Set.indicator A fun _ ↦ c) = essentialCoords (fun x ↦ x ∈ A) := by
  classical
  ext j
  simp only [mem_essentialCoords_iff]
  constructor
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨x, y, hxy, fun heq ↦ hne ?_⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [Set.indicator]
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨x, y, hxy, fun heq ↦ hne ?_⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all [Set.indicator]

/-- On a finite index type, `essentialCoords f = ∅` iff `f` takes the same value everywhere. -/
theorem essentialCoords_empty_iff_forall_eq [Finite ι] {f : (Π i, α i) → β} :
    essentialCoords f = ∅ ↔ ∀ x y : Π i, α i, f x = f y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (dependsOn_iff_essentialCoords_subset.mpr (by rw [h])).empty
  · ext j; simp only [mem_essentialCoords_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and, not_not]
    intro x y _; exact h x y

/-- On a finite index type with nonempty product, `essentialCoords f = ∅` iff `f` is constant. -/
theorem essentialCoords_empty_iff_const [Finite ι] [Nonempty (Π i, α i)] {f : (Π i, α i) → β} :
    essentialCoords f = ∅ ↔ ∃ c : β, ∀ x : Π i, α i, f x = c := by
  rw [essentialCoords_empty_iff_forall_eq]
  exact ⟨fun h ↦ let ⟨x₀⟩ := ‹Nonempty (Π i, α i)›; ⟨f x₀, fun x ↦ h x x₀⟩,
    fun ⟨c, hc⟩ x y ↦ (hc x).trans (hc y).symm⟩

/-- Finite set of essential coordinates of `f : (Π i, α i) → β` when `ι` is finite. -/
noncomputable def essentialCoordFinset [Fintype ι] (f : (Π i, α i) → β) : Finset ι :=
  @Finset.filter ι (fun j ↦ j ∈ essentialCoords f) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Function.essentialCoordFinset`. -/
lemma essentialCoordFinset_def [Fintype ι] (f : (Π i, α i) → β) :
    essentialCoordFinset f =
      @Finset.filter ι (fun j ↦ j ∈ essentialCoords f) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Function.essentialCoordFinset`. -/
@[simp, grind =]
theorem mem_essentialCoordFinset [Fintype ι] {f : (Π i, α i) → β} {j : ι} :
    j ∈ essentialCoordFinset f ↔ j ∈ essentialCoords f := by
  simp [essentialCoordFinset_def]

/-- Coercing `essentialCoordFinset f` to a set yields `essentialCoords f`. -/
@[simp, grind =]
theorem coe_essentialCoordFinset [Fintype ι] (f : (Π i, α i) → β) :
    (essentialCoordFinset f : Set ι) = essentialCoords f := by
  ext j; simp

/-- If `f` depends on a finite set `s`, it has at most `s.card` essential coordinates. -/
theorem essentialCoordFinset_card_le_of_dependsOn [Fintype ι] {f : (Π i, α i) → β} {s : Finset ι}
    (hf : DependsOn f (s : Set ι)) : (essentialCoordFinset f).card ≤ s.card :=
  Finset.card_le_card fun _ hj ↦
    Finset.mem_coe.mp (essentialCoords_subset_of_dependsOn hf (mem_essentialCoordFinset.mp hj))

end EssentialCoords

section ShareCoord

variable {ι : Type*} {α : ι → Type*} {β γ : Type*}

/-- Two maps on `Π i, α i` share a coordinate if their essential coordinate sets intersect. -/
def shareCoord (f : (Π i, α i) → β) (g : (Π i, α i) → γ) : Prop :=
  ¬ Disjoint (essentialCoords f) (essentialCoords g)

/-- Definitional unfolding of `Function.shareCoord`. -/
lemma shareCoord_def (f : (Π i, α i) → β) (g : (Π i, α i) → γ) :
    shareCoord f g = ¬ Disjoint (essentialCoords f) (essentialCoords g) := rfl

/-- Characterization of `Function.shareCoord` as existence of a common essential coordinate. -/
@[simp, grind =]
theorem shareCoord_iff {f : (Π i, α i) → β} {g : (Π i, α i) → γ} :
    shareCoord f g ↔ ∃ j, j ∈ essentialCoords f ∧ j ∈ essentialCoords g := by
  rw [shareCoord_def, Set.not_disjoint_iff]

/-- Symmetry of coordinate sharing. -/
theorem shareCoord_symm {f : (Π i, α i) → β} {g : (Π i, α i) → γ} (h : shareCoord f g) :
    shareCoord g f :=
  fun hd ↦ h hd.symm

/-- Constant maps do not share coordinates with any map. -/
theorem not_shareCoord_const_left (c : β) (g : (Π i, α i) → γ) :
    ¬ shareCoord (fun _ : Π i, α i ↦ c) g := by
  simp

/-- Constant maps do not share coordinates with any map. -/
theorem not_shareCoord_const_right (f : (Π i, α i) → β) (c : γ) :
    ¬ shareCoord f (fun _ : Π i, α i ↦ c) := by
  simp

/-- Maps depending on disjoint coordinate sets cannot share a coordinate. -/
theorem not_shareCoord_of_disjoint_dependsOn {f : (Π i, α i) → β} {g : (Π i, α i) → γ}
    {s t : Set ι} (hf : DependsOn f s) (hg : DependsOn g t) (hst : Disjoint s t) :
    ¬ shareCoord f g := by
  rw [shareCoord_def, not_not]
  exact hst.mono (essentialCoords_subset_of_dependsOn hf) (essentialCoords_subset_of_dependsOn hg)

/-- Coordinate conflict simple graph on a family of multivariate maps: distinct indices `i ≠ j`
are adjacent iff `F i` and `F j` share an essential coordinate. -/
def coordConflictGraph {κ : Type*} {δ : κ → Type*} (F : ∀ k, (Π i, α i) → δ k) :
    SimpleGraph κ where
  Adj i j := i ≠ j ∧ shareCoord (F i) (F j)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, shareCoord_symm h⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional unfolding of adjacency in `Function.coordConflictGraph`. -/
lemma coordConflictGraph_def {κ : Type*} {δ : κ → Type*} (F : ∀ k, (Π i, α i) → δ k) :
    (coordConflictGraph F).Adj = fun i j ↦ i ≠ j ∧ shareCoord (F i) (F j) := rfl

/-- Adjacency characterization for `Function.coordConflictGraph`. -/
@[simp, grind =]
theorem coordConflictGraph_adj {κ : Type*} {δ : κ → Type*} {F : ∀ k, (Π i, α i) → δ k}
    {i j : κ} :
    (coordConflictGraph F).Adj i j ↔ i ≠ j ∧ shareCoord (F i) (F j) := Iff.rfl

/-- Restricted out-neighborhood cardinality in `(coordConflictGraph F).toDigraph` matches the
filter cardinality over `j ≠ k ∧ shareCoord (F k) (F j)`. -/
theorem coordConflictGraph_neighbor_card_le {κ : Type*} {δ : κ → Type*}
    (F : ∀ k, (Π i, α i) → δ k) (S : Finset κ) (k : κ) {d : ℕ}
    (hd : (@Finset.filter κ (fun j ↦ j ≠ k ∧ shareCoord (F k) (F j))
      (Classical.decPred _) S).card ≤ d) :
    ((coordConflictGraph F).toDigraph.outNeighborFinsetIn S k).card ≤ d := by
  refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hd
  rcases Digraph.mem_outNeighborFinsetIn.mp hj with ⟨hjS, hne, hadj⟩
  exact (@Finset.mem_filter _ _ (Classical.decPred _) S j).mpr
    ⟨hjS, hne, (coordConflictGraph_adj.mp ((SimpleGraph.toDigraph_adj _ _ _).mp hadj)).2⟩

end ShareCoord

section CoordSlice

variable {ι : Type*} {α : ι → Type*} {β γ : Type*}

/-- Slice of `f : (Π i, α i) → β` obtained by fixing the `p`-coordinates to `u` and varying the
complementary `¬ p`-coordinates via `Equiv.piEquivPiSubtypeProd`. -/
def coordSlice (p : ι → Prop) [DecidablePred p] (u : Π j : {j // p j}, α j)
    (f : (Π i, α i) → β) : (Π j : {j // ¬ p j}, α j) → β :=
  fun y ↦ f ((Equiv.piEquivPiSubtypeProd p α).symm (u, y))

/-- Definitional unfolding of `Function.coordSlice`. -/
lemma coordSlice_def (p : ι → Prop) [DecidablePred p] (u : Π j : {j // p j}, α j)
    (f : (Π i, α i) → β) :
    coordSlice p u f = fun y ↦ f ((Equiv.piEquivPiSubtypeProd p α).symm (u, y)) := rfl

/-- Pointwise evaluation of `Function.coordSlice`. -/
@[simp, grind =]
theorem coordSlice_apply (p : ι → Prop) [DecidablePred p] (u : Π j : {j // p j}, α j)
    (f : (Π i, α i) → β) (y : Π j : {j // ¬ p j}, α j) :
    coordSlice p u f y = f ((Equiv.piEquivPiSubtypeProd p α).symm (u, y)) := rfl

/-- If `f` depends on `S`, then any `p`-slice `coordSlice p u f` depends on `{j // j.1 ∈ S}`. -/
theorem dependsOn_coordSlice {p : ι → Prop} [DecidablePred p] {S : Set ι}
    (u : Π j : {j // p j}, α j) {f : (Π i, α i) → β} (hf : DependsOn f S) :
    DependsOn (coordSlice p u f) {j : {j // ¬ p j} | j.val ∈ S} := by
  intro y₁ y₂ hagree
  refine hf fun i hiS ↦ ?_
  by_cases hi : p i
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi, hagree ⟨i, hi⟩ hiS]

/-- Essential coordinates of a slice `coordSlice p u f` project into `essentialCoords f`. -/
theorem essentialCoords_coordSlice_subset {p : ι → Prop} [DecidablePred p]
    (u : Π j : {j // p j}, α j) (f : (Π i, α i) → β) {j : {j // ¬ p j}}
    (hj : j ∈ essentialCoords (coordSlice p u f)) :
    j.val ∈ essentialCoords f := by
  obtain ⟨y₁, y₂, hagree, hne⟩ := mem_essentialCoords_iff.mp hj
  refine mem_essentialCoords_iff.mpr
    ⟨(Equiv.piEquivPiSubtypeProd p α).symm (u, y₁),
      (Equiv.piEquivPiSubtypeProd p α).symm (u, y₂), ?_, hne⟩
  intro i hij
  by_cases hi : p i
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte]
    exact hagree ⟨i, hi⟩ (fun hsub ↦ hij (congrArg Subtype.val hsub))

/-- Any `p`-slice has no more essential coordinates than `f`. -/
theorem essentialCoordFinset_coordSlice_card_le [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (u : Π j : {j // p j}, α j) (f : (Π i, α i) → β) :
    (essentialCoordFinset (coordSlice p u f)).card ≤ (essentialCoordFinset f).card := by
  classical
  have hinj : ∀ a ∈ essentialCoordFinset (coordSlice p u f),
      ∀ b ∈ essentialCoordFinset (coordSlice p u f), a.val = b.val → a = b :=
    fun _ _ _ _ hab ↦ Subtype.ext hab
  have himg : (essentialCoordFinset (coordSlice p u f)).image Subtype.val ⊆
      essentialCoordFinset f := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact mem_essentialCoordFinset.mpr
      (essentialCoords_coordSlice_subset u f (mem_essentialCoordFinset.mp hj))
  simpa [Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj a ha b hb h)] using
    Finset.card_le_card himg

/-- Conditioning on a predicate `p` whose truth set meets `essentialCoords f` strictly decreases
the number of essential coordinates. -/
theorem essentialCoordFinset_coordSlice_card_lt_of_not_disjoint [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (u : Π j : {j // p j}, α j) {f : (Π i, α i) → β}
    (hmeet : ¬ Disjoint (essentialCoords f) {j | p j}) :
    (essentialCoordFinset (coordSlice p u f)).card < (essentialCoordFinset f).card := by
  classical
  obtain ⟨j₀, hj₀f, hj₀p⟩ := Set.not_disjoint_iff.mp hmeet
  have hinj : ∀ a ∈ essentialCoordFinset (coordSlice p u f),
      ∀ b ∈ essentialCoordFinset (coordSlice p u f), a.val = b.val → a = b :=
    fun _ _ _ _ hab ↦ Subtype.ext hab
  have hssub : (essentialCoordFinset (coordSlice p u f)).image Subtype.val ⊂
      essentialCoordFinset f := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j₀, mem_essentialCoordFinset.mpr hj₀f, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      exact k.property (hk.symm ▸ hj₀p)
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact mem_essentialCoordFinset.mpr
        (essentialCoords_coordSlice_subset u f (mem_essentialCoordFinset.mp hj))
  simpa [Finset.card_image_of_injOn (fun a ha b hb h ↦ hinj a ha b hb h)] using
    Finset.card_lt_card hssub

/-- If slices of `f` and `g` along `p` share a coordinate, then `f` and `g` share a coordinate
where `¬ p`. -/
theorem shareCoord_of_shareCoord_coordSlice {p : ι → Prop} [DecidablePred p]
    {u₁ u₂ : Π j : {j // p j}, α j} {f : (Π i, α i) → β} {g : (Π i, α i) → γ}
    (h : shareCoord (coordSlice p u₁ f) (coordSlice p u₂ g)) :
    ¬ Disjoint (essentialCoords f ∩ {j | ¬ p j}) (essentialCoords g ∩ {j | ¬ p j}) := by
  obtain ⟨j, hjf, hjg⟩ := shareCoord_iff.mp h
  exact Set.not_disjoint_iff.mpr
    ⟨j.val, ⟨essentialCoords_coordSlice_subset u₁ f hjf, j.property⟩,
      ⟨essentialCoords_coordSlice_subset u₂ g hjg, j.property⟩⟩

/-- Slice coordinate sharing implies ambient coordinate sharing. -/
theorem shareCoord_of_shareCoord_coordSlice' {p : ι → Prop} [DecidablePred p]
    {u₁ u₂ : Π j : {j // p j}, α j} {f : (Π i, α i) → β} {g : (Π i, α i) → γ}
    (h : shareCoord (coordSlice p u₁ f) (coordSlice p u₂ g)) :
    shareCoord f g := by
  obtain ⟨j, hjf, hjg⟩ := Set.not_disjoint_iff.mp (shareCoord_of_shareCoord_coordSlice h)
  exact shareCoord_iff.mpr ⟨j, hjf.1, hjg.1⟩

/-- Conditioning on `p` drops `k₀ ∉ I` when `F k` shares a coordinate with `F k₀`, decreasing the
restricted conflict out-degree of `k` by at least `1`. -/
theorem outNeighborFinsetIn_coordConflictGraph_coordSlice_card_add_one_le
    {κ : Type*} [DecidableEq κ] {δ : κ → Type*} {F : ∀ k, (Π i, α i) → δ k}
    {p : ι → Prop} [DecidablePred p] (u : Π j : {j // p j}, α j) {I : Finset κ} {k₀ k : κ}
    (hkI : k ∈ I) (hk₀I : k₀ ∉ I) (hshare_k₀ : shareCoord (F k) (F k₀)) :
    ((coordConflictGraph (fun j ↦ coordSlice p u (F j))).toDigraph.outNeighborFinsetIn I k).card +
        1 ≤
      ((coordConflictGraph F).toDigraph.outNeighborFinsetIn (insert k₀ I) k).card := by
  classical
  let S₁ := (coordConflictGraph (fun j ↦ coordSlice p u (F j))).toDigraph.outNeighborFinsetIn I k
  let S₂ := (coordConflictGraph F).toDigraph.outNeighborFinsetIn (insert k₀ I) k
  have hsub : insert k₀ S₁ ⊆ S₂ := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj₁
    · exact Digraph.mem_outNeighborFinsetIn.mpr
        ⟨Finset.mem_insert_self _ _, fun h ↦ hk₀I (h ▸ hkI),
          coordConflictGraph_adj.mpr ⟨fun h ↦ hk₀I (h ▸ hkI), hshare_k₀⟩⟩
    · rcases Digraph.mem_outNeighborFinsetIn.mp hj₁ with ⟨hjI, hjne, hadj⟩
      rw [SimpleGraph.toDigraph_adj, coordConflictGraph_adj] at hadj
      exact Digraph.mem_outNeighborFinsetIn.mpr
        ⟨Finset.mem_insert_of_mem hjI, hjne,
          coordConflictGraph_adj.mpr
            ⟨hjne.symm, shareCoord_of_shareCoord_coordSlice' hadj.2⟩⟩
  have hk₀_not : k₀ ∉ S₁ := fun h ↦ hk₀I (Digraph.mem_outNeighborFinsetIn.mp h).1
  simpa [S₁, S₂, Finset.card_insert_of_notMem hk₀_not] using Finset.card_le_card hsub

end CoordSlice

end Function

namespace MeasureTheory

section CoordSliceMeasurable

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Slicing along a decidable predicate `p` preserves measurability of functions on `Π i, α i`. -/
theorem measurable_coordSlice {β : Type*} [MeasurableSpace β] (p : ι → Prop) [DecidablePred p]
    (u : Π j : {j // p j}, α j) {f : (Π i, α i) → β} (hf : Measurable f) :
    Measurable (Function.coordSlice p u f) := by
  change Measurable (f ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd α p).symm ∘ Prod.mk u)
  exact hf.comp ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable.comp
    (measurable_prodMk_left (x := u)))

end CoordSliceMeasurable

section ProductSplitting

variable {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (α i)]

/-- Bochner integral on a finite product space splits along any decidable coordinate predicate
`p : ι → Prop`. -/
theorem integral_measurePi_split (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Π i, α i) → E}
    (hg : Integrable (fun q : (Π j : {j // p j}, α j) × (Π j : {j // ¬ p j}, α j) ↦
      g ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm q))
      ((Measure.pi fun j : {j // p j} ↦ μ j.val).prod
        (Measure.pi fun j : {j // ¬ p j} ↦ μ j.val))) :
    ∫ x, g x ∂Measure.pi μ =
      ∫ u : Π j : {j // p j}, α j,
        ∫ y : Π j : {j // ¬ p j}, α j,
          g ((Equiv.piEquivPiSubtypeProd p α).symm (u, y))
            ∂Measure.pi (fun j : {j // ¬ p j} ↦ μ j.val)
        ∂Measure.pi (fun j : {j // p j} ↦ μ j.val) := by
  have hmp := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  rw [← hmp.integral_comp']
  exact integral_prod _ hg

/-- Lebesgue integral on a finite product space splits along any decidable coordinate predicate
`p : ι → Prop`. -/
theorem lintegral_measurePi_split (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] {g : (Π i, α i) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂Measure.pi μ =
      ∫⁻ u : Π j : {j // p j}, α j,
        ∫⁻ y : Π j : {j // ¬ p j}, α j,
          g ((Equiv.piEquivPiSubtypeProd p α).symm (u, y))
            ∂Measure.pi (fun j : {j // ¬ p j} ↦ μ j.val)
        ∂Measure.pi (fun j : {j // p j} ↦ μ j.val) := by
  have hmp := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  rw [← hmp.lintegral_comp_emb
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurableEmbedding]
  exact lintegral_prod _
    (hg.comp (MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable).aemeasurable

/-- Measure of a measurable event on a finite product space splits along any decidable predicate
`p : ι → Prop`. -/
theorem measure_measurePi_split (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (p : ι → Prop) [DecidablePred p] {A : Set (Π i, α i)} (hA : MeasurableSet A) :
    Measure.pi μ A =
      ∫⁻ u : Π j : {j // p j}, α j,
        Measure.pi (fun j : {j // ¬ p j} ↦ μ j.val)
          {y | (Equiv.piEquivPiSubtypeProd p α).symm (u, y) ∈ A}
        ∂Measure.pi (fun j : {j // p j} ↦ μ j.val) := by
  have hmp := (measurePreserving_piEquivPiSubtypeProd μ p).symm
  have hpre : MeasurableSet ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm ⁻¹' A) :=
    hA.preimage (MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable
  rw [← hmp.measure_preimage hA.nullMeasurableSet, Measure.prod_apply hpre]
  rfl

/-- Real probability of a measurable event on a finite product space splits along any decidable
predicate `p : ι → Prop`. -/
theorem measureReal_measurePi_split (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] {A : Set (Π i, α i)} (hA : MeasurableSet A) :
    (Measure.pi μ).real A =
      ∫ u : Π j : {j // p j}, α j,
        (Measure.pi (fun j : {j // ¬ p j} ↦ μ j.val)).real
          {y | (Equiv.piEquivPiSubtypeProd p α).symm (u, y) ∈ A}
        ∂Measure.pi (fun j : {j // p j} ↦ μ j.val) := by
  let μ₁ := Measure.pi (fun j : {j // p j} ↦ μ j.val)
  let μ₂ := Measure.pi (fun j : {j // ¬ p j} ↦ μ j.val)
  have hA' : MeasurableSet ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm ⁻¹' A) :=
    hA.preimage (MeasurableEquiv.piEquivPiSubtypeProd α p).symm.measurable
  have hm : Measurable
      (fun u ↦ μ₂ (Prod.mk u ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm ⁻¹' A))) :=
    measurable_measure_prodMk_left hA'
  have hlt : ∀ᵐ u ∂μ₁,
      μ₂ (Prod.mk u ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm ⁻¹' A)) < ⊤ :=
    ae_of_all _ fun _ ↦ measure_lt_top μ₂ _
  rw [measureReal_def, measure_measurePi_split μ p hA]
  have heq : (fun u ↦ μ₂ {y | (Equiv.piEquivPiSubtypeProd p α).symm (u, y) ∈ A}) =
      fun u ↦ μ₂ (Prod.mk u ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd α p).symm ⁻¹' A)) := rfl
  rw [heq, ← integral_toReal hm.aemeasurable hlt]
  rfl

end ProductSplitting

section ProdMarkov

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Integral of horizontal section probabilities equals the product probability. -/
theorem integral_measureReal_prod_preimage_mk (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsFiniteMeasure μ₂] {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A) :
    ∫ ω₁ : Ω₁, μ₂.real (Prod.mk ω₁ ⁻¹' A) ∂μ₁ = (μ₁.prod μ₂).real A := by
  have hm : Measurable (fun ω₁ : Ω₁ ↦ μ₂ (Prod.mk ω₁ ⁻¹' A)) :=
    measurable_measure_prodMk_left hA
  have hlt : ∀ᵐ ω₁ ∂μ₁, μ₂ (Prod.mk ω₁ ⁻¹' A) < ⊤ :=
    ae_of_all _ fun _ ↦ measure_lt_top μ₂ _
  rw [measureReal_def, Measure.prod_apply hA, ← integral_toReal hm.aemeasurable hlt]
  rfl

/-- **Positive-threshold product Markov inequality**: if `0 < c`, `0 < τ`, and
`(μ₁.prod μ₂).real A ≤ c / τ`, then `μ₁.real {ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹`. -/
theorem prodMarkov_threshold {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hbound : (μ₁.prod μ₂).real A ≤ c / τ) :
    μ₁.real {ω₁ : Ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ := by
  have hm : AEStronglyMeasurable (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) μ₁ :=
    ((measurable_measure_prodMk_left hA).ennreal_toReal).aemeasurable.aestronglyMeasurable
  have hint : Integrable (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) μ₁ :=
    Integrable.of_bound hm (μ₂.real Set.univ) (ae_of_all _ fun ω₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (Set.subset_univ _))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg) hint c
  have hleft : c * μ₁.real {ω₁ : Ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ (μ₁.prod μ₂).real A := by
    rwa [← integral_measureReal_prod_preimage_mk μ₁ μ₂ hA]
  calc
    μ₁.real {ω₁ : Ω₁ | c ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)}
        ≤ (μ₁.prod μ₂).real A / c := (le_div_iff₀' hc).mpr hleft
    _ ≤ (c / τ) / c := div_le_div_of_nonneg_right hbound hc.le
    _ = τ⁻¹ := by field_simp

/-- **Strict-inequality product Markov inequality**: for every measurable `A` (even of measure `0`)
and `0 < τ`, `μ₁.real {ω₁ | τ * (μ₁.prod μ₂).real A < μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹`. -/
theorem prodMarkov_lt {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A)
    {τ : ℝ} (hτ : 0 < τ) :
    μ₁.real {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A < μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ₁.prod μ₂) (s := A)) with hp0 | hppos
  · have hm : AEStronglyMeasurable (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) μ₁ :=
      ((measurable_measure_prodMk_left hA).ennreal_toReal).aemeasurable.aestronglyMeasurable
    have hint : Integrable (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) μ₁ :=
      Integrable.of_bound hm (μ₂.real Set.univ) (ae_of_all _ fun ω₁ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (Set.subset_univ _))
    have hae : (fun ω₁ : Ω₁ ↦ μ₂.real (Prod.mk ω₁ ⁻¹' A)) =ᵐ[μ₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg) hint).mp
        (by rw [integral_measureReal_prod_preimage_mk μ₁ μ₂ hA, ← hp0])
    have hnull : μ₁ {ω₁ : Ω₁ | (0 : ℝ) < μ₂.real (Prod.mk ω₁ ⁻¹' A)} = 0 :=
      measure_mono_null (fun ω₁ (hω₁ : (0 : ℝ) < μ₂.real (Prod.mk ω₁ ⁻¹' A)) ↦ hω₁.ne') hae
    have hzero : μ₁.real {ω₁ : Ω₁ | (0 : ℝ) < μ₂.real (Prod.mk ω₁ ⁻¹' A)} = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    simpa [← hp0, hzero] using inv_nonneg.mpr hτ.le
  · have hc : 0 < τ * (μ₁.prod μ₂).real A := mul_pos hτ hppos
    have hsub : {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A < μ₂.real (Prod.mk ω₁ ⁻¹' A)} ⊆
        {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} := by
      intro _ (h : τ * (μ₁.prod μ₂).real A < μ₂.real _)
      exact h.le
    refine (measureReal_mono hsub).trans ?_
    exact prodMarkov_threshold hA hc hτ (by rw [mul_div_cancel_left₀ _ hτ.ne'])

/-- **Positive-measure product Markov inequality**: when `0 < (μ₁.prod μ₂).real A` and `0 < τ`,
the non-strict event `{ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)}` has
`μ₁`-measure at most `τ⁻¹`. -/
theorem prodMarkov_ge_of_pos {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {A : Set (Ω₁ × Ω₂)} (hA : MeasurableSet A)
    (hpos : 0 < (μ₁.prod μ₂).real A) {τ : ℝ} (hτ : 0 < τ) :
    μ₁.real {ω₁ : Ω₁ | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ :=
  prodMarkov_threshold hA (mul_pos hτ hpos) hτ (by rw [mul_div_cancel_left₀ _ hτ.ne'])

/-- **Zero-measure counterexample to unguarded non-strict product Markov**: for `Ω₁ = Ω₂ = PUnit`
with Dirac probability measures, `A = ∅`, and `τ = 2 ≥ 1`, every section satisfies
`μ₂.real (Prod.mk ω₁ ⁻¹' ∅) ≥ τ * (μ₁.prod μ₂).real ∅` (both sides equal `0`), so the
unguarded non-strict upper bound `≤ τ⁻¹` fails (`1 > 1 / 2`). -/
theorem exists_not_prodMarkov_ge_of_measure_eq_zero :
    ∃ (μ₁ : Measure PUnit.{1}) (μ₂ : Measure PUnit.{1}) (A : Set (PUnit.{1} × PUnit.{1}))
      (τ : ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧ MeasurableSet A ∧ 1 ≤ τ ∧
      ¬ μ₁.real {ω₁ : PUnit.{1} | τ * (μ₁.prod μ₂).real A ≤ μ₂.real (Prod.mk ω₁ ⁻¹' A)} ≤ τ⁻¹ := by
  refine ⟨Measure.dirac PUnit.unit, Measure.dirac PUnit.unit, ∅, 2, inferInstance, inferInstance,
    MeasurableSet.empty, by norm_num, ?_⟩
  have hset : {ω₁ : PUnit.{1} |
      (2 : ℝ) * ((Measure.dirac PUnit.unit).prod (Measure.dirac PUnit.unit)).real ∅ ≤
      (Measure.dirac PUnit.unit).real (Prod.mk ω₁ ⁻¹' ∅)} = Set.univ := by
    ext ω₁; simp
  rw [hset, measureReal_def, measure_univ]
  norm_num

end ProdMarkov

end MeasureTheory

namespace ProbabilityTheory

section BlockSigmaBridge

variable {ι : Type*} {α : ι → Type*} {β : Type*}
  [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)] [MeasurableSpace β]

/-- Any measurable map `f : (Π i, α i) → β` depending only on `S : Set ι` is measurable with
respect to the coordinate block `σ`-algebra `TauCeti.Probability.blockSigma (fun i x ↦ x i) S`. -/
theorem measurable_blockSigma_of_dependsOn {f : (Π i, α i) → β} {S : Set ι}
    (hf : Measurable f) (hdep : DependsOn f S) :
    Measurable[TauCeti.Probability.blockSigma (fun i (x : Π j, α j) ↦ x i) S] f := by
  classical
  let y₀ : Π j, α j := fun j ↦ Classical.arbitrary (α j)
  let extend : (Π i : S, α i) → (Π j, α j) := fun u j ↦ if h : j ∈ S then u ⟨j, h⟩ else y₀ j
  have hext : Measurable extend := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · convert measurable_pi_apply (⟨j, hj⟩ : S) using 1
      ext u; simp [extend, hj]
    · convert (measurable_const : Measurable fun _ : Π i : S, α i ↦ y₀ j) using 1
      ext u; simp [extend, hj]
  have hcomp : f = (f ∘ extend) ∘ (fun x (i : S) ↦ x i) := by
    ext x
    refine hdep fun j hj ↦ ?_
    simp [extend, hj]
  rw [hcomp, TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact (hf.comp hext).comp (comap_measurable _)

/-- Any measurable event `A : Set (Π i, α i)` whose membership predicate depends only on
`S : Set ι` belongs to `TauCeti.Probability.blockSigma (fun i x ↦ x i) S`. -/
theorem measurableSet_blockSigma_of_dependsOn {A : Set (Π i, α i)} {S : Set ι}
    (hA : MeasurableSet A) (hdep : DependsOn (fun x ↦ x ∈ A) S) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun i (x : Π j, α j) ↦ x i) S] A := by
  classical
  let ind : (Π i, α i) → Bool := fun x ↦ decide (x ∈ A)
  have hind_meas : Measurable ind := by
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have : ind ⁻¹' s = Set.univ := by
        ext x; by_cases hx : x ∈ A <;> simp [ind, hx, ht, hf]
      rw [this]; exact MeasurableSet.univ
    · have : ind ⁻¹' s = A := by
        ext x; by_cases hx : x ∈ A <;> simp [ind, hx, ht, hf]
      rw [this]; exact hA
    · have : ind ⁻¹' s = Aᶜ := by
        ext x; by_cases hx : x ∈ A <;> simp [ind, hx, ht, hf]
      rw [this]; exact hA.compl
    · have : ind ⁻¹' s = ∅ := by
        ext x; by_cases hx : x ∈ A <;> simp [ind, hx, ht, hf]
      rw [this]; exact MeasurableSet.empty
  have hdep_ind : DependsOn ind S := fun _ _ h ↦ by simp [ind, hdep h]
  have hA_pre : A = ind ⁻¹' ({true} : Set Bool) := by
    ext x; simp [ind]
  rw [hA_pre]
  exact (measurable_blockSigma_of_dependsOn hind_meas hdep_ind) (measurableSet_singleton true)

end BlockSigmaBridge

section CoordConflictDigraph

/-- For a measurable family of events `A : κ → Set (Π i, α i)` on a finite product probability
space, `(Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph` is an event dependency
digraph for `A` under `Measure.pi μ`. -/
theorem isEventDependencyDigraph_coordConflictGraph {ι κ : Type*} {α : ι → Type*}
    [Fintype ι] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : κ → Set (Π i, α i))
    (hA : ∀ k, MeasurableSet (A k)) :
    IsEventDependencyDigraph (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph
      A (Measure.pi μ) := by
  have hΞ_indep : iIndepFun (fun i (x : Π j, α j) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  refine isEventDependencyDigraph_of_blockSigma
    (Ξ := fun i (x : Π j, α j) ↦ x i)
    (fun i ↦ measurable_pi_apply i)
    hΞ_indep
    (fun k ↦ Function.essentialCoords (fun x ↦ x ∈ A k))
    (fun k ↦ measurableSet_blockSigma_of_dependsOn (hA k)
      (Function.dependsOn_essentialCoords (fun x ↦ x ∈ A k)))
    (fun i j hne hnd ↦ ⟨hne.symm, fun hd ↦ hnd hd⟩)

end CoordConflictDigraph

end ProbabilityTheory

universe u_ι u_α

namespace Function

section CoordLumping

variable {ι : Type u_ι} {κ : Type*} {α : ι → Type u_α} {δ : κ → Type*}

/-- The conflict signature of coordinate `j : ι` relative to a finite index set `I : Finset κ`:
the subset of indices `i ∈ I` whose function `F i` essentially depends on `j`, realized as an
element of the powerset `↥I.powerset`. -/
noncomputable def coordLumpSignature (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (j : ι) :
    ↥I.powerset :=
  ⟨@Finset.filter κ (fun i ↦ j ∈ essentialCoords (F i)) (Classical.decPred _) I,
    Finset.mem_powerset.mpr (@Finset.filter_subset κ _ (Classical.decPred _) I)⟩

/-- Definitional unfolding of `Function.coordLumpSignature`. -/
lemma coordLumpSignature_def (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (j : ι) :
    coordLumpSignature F I j =
      ⟨@Finset.filter κ (fun i ↦ j ∈ essentialCoords (F i)) (Classical.decPred _) I,
        Finset.mem_powerset.mpr (@Finset.filter_subset κ _ (Classical.decPred _) I)⟩ := rfl

/-- Membership characterization for `Function.coordLumpSignature`. -/
@[simp, grind =]
theorem mem_coordLumpSignature {F : ∀ k, (Π i, α i) → δ k} {I : Finset κ} {j : ι} {i : κ} :
    i ∈ (coordLumpSignature F I j).val ↔ i ∈ I ∧ j ∈ essentialCoords (F i) := by
  rw [coordLumpSignature_def]
  exact @Finset.mem_filter κ (fun k ↦ j ∈ essentialCoords (F k)) (Classical.decPred _) I i

/-- Lumped coordinate fiber types indexed by `↥I.powerset ⊕ {j : ι // ¬ p j}`: each
`S ∈ I.powerset` collects all `p`-coordinates having conflict signature `S`, while
`¬ p`-coordinates stay single (uniformly universe-lifted via `PUnit.{u_ι + 1}`). -/
@[reducible] def coordLumpFiber (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) : ↥I.powerset ⊕ {j : ι // ¬ p j} → Type (max u_ι u_α)
  | .inl S => Π j : {j : {j : ι // p j} // coordLumpSignature F I j.val = S}, α j.val.val
  | .inr j => PUnit.{u_ι + 1} → α j.val

/-- Equivalence regrouping `Π j : ι, α j` into the lumped product
`Π c : ↥I.powerset ⊕ {j : ι // ¬ p j}, coordLumpFiber α F I p c`. -/
noncomputable def coordLumpEquiv (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] :
    (Π j : ι, α j) ≃ Π c : ↥I.powerset ⊕ {j : ι // ¬ p j}, coordLumpFiber α F I p c where
  toFun x c := match c with
    | .inl _ => fun j ↦ x j.val.val
    | .inr j => fun _ ↦ x j.val
  invFun y j :=
    if hp : p j then y (.inl (coordLumpSignature F I j)) ⟨⟨j, hp⟩, rfl⟩
    else y (.inr ⟨j, hp⟩) PUnit.unit
  left_inv x := by
    ext j
    by_cases hp : p j <;> simp [hp]
  right_inv y := by
    funext c
    rcases c with S | j
    · funext ⟨⟨j, hp⟩, hj⟩
      simp only [dite_eq_left, hp]
      cases hj
      rfl
    · funext _
      simp [j.property]

/-- Forward evaluation of `Function.coordLumpEquiv` on a lumped bucket `.inl S`. -/
@[simp, grind =]
theorem coordLumpEquiv_apply_inl (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] (x : Π j : ι, α j) (S : ↥I.powerset) :
    coordLumpEquiv α F I p x (.inl S) =
      fun j : {j : {j : ι // p j} // coordLumpSignature F I j.val = S} ↦ x j.val.val := rfl

/-- Forward evaluation of `Function.coordLumpEquiv` on an unlumped coordinate `.inr j`. -/
@[simp, grind =]
theorem coordLumpEquiv_apply_inr (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] (x : Π j : ι, α j) (j : {j : ι // ¬ p j}) :
    coordLumpEquiv α F I p x (.inr j) = fun _ ↦ x j.val := rfl

/-- Inverse evaluation of `Function.coordLumpEquiv` at a coordinate satisfying `p`. -/
@[simp, grind =]
theorem coordLumpEquiv_symm_apply_of_pos (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k)
    (I : Finset κ) (p : ι → Prop) [DecidablePred p]
    (y : Π c : ↥I.powerset ⊕ {j : ι // ¬ p j}, coordLumpFiber α F I p c) {j : ι} (hp : p j) :
    (coordLumpEquiv α F I p).symm y j =
      y (.inl (coordLumpSignature F I j)) ⟨⟨j, hp⟩, rfl⟩ := by
  dsimp [coordLumpEquiv]
  simp [hp]

/-- Inverse evaluation of `Function.coordLumpEquiv` at a coordinate failing `p`. -/
@[simp, grind =]
theorem coordLumpEquiv_symm_apply_of_neg (α : ι → Type u_α) (F : ∀ k, (Π i, α i) → δ k)
    (I : Finset κ) (p : ι → Prop) [DecidablePred p]
    (y : Π c : ↥I.powerset ⊕ {j : ι // ¬ p j}, coordLumpFiber α F I p c) {j : ι}
    (hp : ¬ p j) :
    (coordLumpEquiv α F I p).symm y j = y (.inr ⟨j, hp⟩) PUnit.unit := by
  dsimp [coordLumpEquiv]
  simp [hp]

/-- If `F k` depends on `{j | p j}`, its lumped pull-back depends only on the `≤ 2 ^ |I|`
signature coordinates `Set.range Sum.inl`. -/
theorem dependsOn_coordLump_range_inl (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] {k : κ} (hk : DependsOn (F k) {j | p j}) :
    DependsOn (fun y ↦ F k ((coordLumpEquiv α F I p).symm y))
      (Set.range (Sum.inl : ↥I.powerset → ↥I.powerset ⊕ {j : ι // ¬ p j})) := by
  intro y₁ y₂ hagree
  refine hk fun j hpj ↦ ?_
  simp only [coordLumpEquiv_symm_apply_of_pos α F I p y₁ hpj,
    coordLumpEquiv_symm_apply_of_pos α F I p y₂ hpj]
  rw [hagree (.inl (coordLumpSignature F I j)) ⟨coordLumpSignature F I j, rfl⟩]

/-- Any `F k` depending on `{j | p j}` depends on at most `2 ^ |I|` lumped coordinates. -/
theorem essentialCoordFinset_coordLump_card_le [Fintype ι] (F : ∀ k, (Π i, α i) → δ k)
    (I : Finset κ) (p : ι → Prop) [DecidablePred p] {k : κ} (hk : DependsOn (F k) {j | p j}) :
    (essentialCoordFinset (fun y ↦ F k ((coordLumpEquiv α F I p).symm y))).card ≤ 2 ^ I.card := by
  classical
  let s : Finset (↥I.powerset ⊕ {j : ι // ¬ p j}) := Finset.univ.image Sum.inl
  have hs_coe : (s : Set (↥I.powerset ⊕ {j : ι // ¬ p j})) = Set.range Sum.inl := by
    ext c; simp [s]
  have hle := essentialCoordFinset_card_le_of_dependsOn
    (hs_coe ▸ dependsOn_coordLump_range_inl F I p hk)
  refine hle.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_coe, Finset.card_powerset]

/-- Every essential coordinate of `F k ∘ (coordLumpEquiv α F I p).symm` witnesses a nonempty
sub-fiber containing an essential coordinate of `F k`. -/
private lemma exists_essentialCoord_of_mem_essentialCoords_coordLump [Finite ι]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) [DecidablePred p] {k : κ}
    {c : ↥I.powerset ⊕ {j : ι // ¬ p j}}
    (hc : c ∈ essentialCoords (fun y ↦ F k ((coordLumpEquiv α F I p).symm y))) :
    match c with
    | .inl S => ∃ j : ι, p j ∧ coordLumpSignature F I j = S ∧ j ∈ essentialCoords (F k)
    | .inr j => j.val ∈ essentialCoords (F k) := by
  obtain ⟨y₁, y₂, hagree, hne⟩ := mem_essentialCoords_iff.mp hc
  rcases c with S | j
  · by_contra hall
    push Not at hall
    apply hne
    refine dependsOn_essentialCoords (F k) fun i hi ↦ ?_
    by_cases hpi : p i
    · have hsig : coordLumpSignature F I i ≠ S := fun hS ↦ hall i hpi hS hi
      simp only [coordLumpEquiv_symm_apply_of_pos α F I p _ hpi]
      have hne_inl : (Sum.inl (coordLumpSignature F I i) :
          ↥I.powerset ⊕ {j : ι // ¬ p j}) ≠ Sum.inl S := fun h ↦ hsig (Sum.inl.inj h)
      rw [hagree _ hne_inl]
    · simp only [coordLumpEquiv_symm_apply_of_neg α F I p _ hpi]
      have hne_inr : (Sum.inr ⟨i, hpi⟩ : ↥I.powerset ⊕ {j : ι // ¬ p j}) ≠ Sum.inl S := by
        simp
      rw [hagree _ hne_inr]
  · refine mem_essentialCoords_iff.mpr
      ⟨(coordLumpEquiv α F I p).symm y₁, (coordLumpEquiv α F I p).symm y₂, fun i hij ↦ ?_, hne⟩
    by_cases hpi : p i
    · simp only [coordLumpEquiv_symm_apply_of_pos α F I p _ hpi]
      have hne_inl : (Sum.inl (coordLumpSignature F I i) :
          ↥I.powerset ⊕ {j : ι // ¬ p j}) ≠ Sum.inr j := by
        simp
      rw [hagree _ hne_inl]
    · simp only [coordLumpEquiv_symm_apply_of_neg α F I p _ hpi]
      rw [hagree (.inr ⟨i, hpi⟩) fun hsub ↦ hij (congrArg Subtype.val (Sum.inr.inj hsub))]

/-- Lumping coordinates never increases the number of essential coordinates of any map `F k`. -/
theorem essentialCoordFinset_coordLump_le [Fintype ι] (F : ∀ k, (Π i, α i) → δ k)
    (I : Finset κ) (p : ι → Prop) [DecidablePred p] (k : κ) :
    (essentialCoordFinset (fun y ↦ F k ((coordLumpEquiv α F I p).symm y))).card ≤
      (essentialCoordFinset (F k)).card := by
  classical
  let s₁ := essentialCoordFinset (fun y ↦ F k ((coordLumpEquiv α F I p).symm y))
  let s₂ := essentialCoordFinset (F k)
  let lift : ↥s₁ → ↥s₂ := fun ⟨c, hc⟩ ↦
    match c with
    | .inl S =>
      have hc' : Sum.inl S ∈ essentialCoords (fun y ↦ F k ((coordLumpEquiv α F I p).symm y)) :=
        mem_essentialCoordFinset.mp hc
      let hex := exists_essentialCoord_of_mem_essentialCoords_coordLump F I p hc'
      ⟨Classical.choose hex, mem_essentialCoordFinset.mpr (Classical.choose_spec hex).2.2⟩
    | .inr j =>
      have hc' : Sum.inr j ∈ essentialCoords (fun y ↦ F k ((coordLumpEquiv α F I p).symm y)) :=
        mem_essentialCoordFinset.mp hc
      ⟨j.val, mem_essentialCoordFinset.mpr
        (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p hc')⟩
  have hlift_inj : Function.Injective lift := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    have hval : (lift ⟨c₁, hc₁⟩).val = (lift ⟨c₂, hc₂⟩).val := congrArg Subtype.val heq
    rcases c₁ with S₁ | j₁ <;> rcases c₂ with S₂ | j₂
    · have hspec₁ := Classical.choose_spec
        (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
          (c := .inl S₁) (mem_essentialCoordFinset.mp hc₁))
      have hspec₂ := Classical.choose_spec
        (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
          (c := .inl S₂) (mem_essentialCoordFinset.mp hc₂))
      have hval' : Classical.choose
          (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
            (c := .inl S₁) (mem_essentialCoordFinset.mp hc₁)) =
          Classical.choose
          (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
            (c := .inl S₂) (mem_essentialCoordFinset.mp hc₂)) := hval
      have hS : S₁ = S₂ := by
        rw [← hspec₁.2.1, ← hspec₂.2.1]
        exact congrArg (coordLumpSignature F I) hval'
      subst hS
      rfl
    · have hspec₁ := Classical.choose_spec
        (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
          (c := .inl S₁) (mem_essentialCoordFinset.mp hc₁))
      have hval' : Classical.choose
          (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
            (c := .inl S₁) (mem_essentialCoordFinset.mp hc₁)) = j₂.val := hval
      exact False.elim (j₂.property (hval' ▸ hspec₁.1))
    · have hspec₂ := Classical.choose_spec
        (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
          (c := .inl S₂) (mem_essentialCoordFinset.mp hc₂))
      have hval' : j₁.val = Classical.choose
          (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (k := k)
            (c := .inl S₂) (mem_essentialCoordFinset.mp hc₂)) := hval
      exact False.elim (j₁.property (hval'.symm ▸ hspec₂.1))
    · have hj : j₁ = j₂ := Subtype.ext hval
      subst hj
      rfl
  have hcard := Fintype.card_le_of_injective lift hlift_inj
  rwa [Fintype.card_coe, Fintype.card_coe] at hcard

/-- Every essential coordinate of `F k` induces an essential coordinate of its lumped pull-back:
`.inl (coordLumpSignature F I j)` when `p j`, and `.inr ⟨j, h⟩` when `¬ p j`. -/
theorem mem_essentialCoords_coordLump_of_mem (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] {k : κ} {j : ι} (hj : j ∈ essentialCoords (F k)) :
    (if hp : p j then Sum.inl (coordLumpSignature F I j) else Sum.inr ⟨j, hp⟩) ∈
      essentialCoords (fun y ↦ F k ((coordLumpEquiv α F I p).symm y)) := by
  obtain ⟨x₁, x₂, hagree, hne⟩ := mem_essentialCoords_iff.mp hj
  refine mem_essentialCoords_iff.mpr
    ⟨coordLumpEquiv α F I p x₁, coordLumpEquiv α F I p x₂, fun c hc ↦ ?_, by simpa using hne⟩
  by_cases hpj : p j
  · simp only [hpj, ↓reduceDIte] at hc
    rcases c with S | i
    · have hS : S ≠ coordLumpSignature F I j := fun h ↦ hc (congrArg Sum.inl h)
      funext ⟨⟨i, hpi⟩, hiS⟩
      simp only [coordLumpEquiv_apply_inl]
      refine hagree i fun hij ↦ hS ?_
      exact hiS.symm.trans (congrArg (coordLumpSignature F I) hij)
    · funext _
      simp only [coordLumpEquiv_apply_inr]
      exact hagree i.val fun hij ↦ i.property (hij ▸ hpj)
  · simp only [hpj, ↓reduceDIte] at hc
    rcases c with S | i
    · funext ⟨⟨i, hpi⟩, _⟩
      exact hagree i fun hij ↦ hpj (hij.symm ▸ hpi)
    · have hi : i.val ≠ j := fun hij ↦ hc (congrArg Sum.inr (Subtype.ext hij))
      funext _
      simp only [coordLumpEquiv_apply_inr]
      exact hagree i.val hi

/-- Coordinate sharing between maps implies coordinate sharing between their lumped pull-backs. -/
theorem shareCoord_coordLump_of_shareCoord (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] {k₁ k₂ : κ} (h : shareCoord (F k₁) (F k₂)) :
    shareCoord (fun y ↦ F k₁ ((coordLumpEquiv α F I p).symm y))
      (fun y ↦ F k₂ ((coordLumpEquiv α F I p).symm y)) := by
  obtain ⟨j, hj₁, hj₂⟩ := shareCoord_iff.mp h
  exact shareCoord_iff.mpr
    ⟨_, mem_essentialCoords_coordLump_of_mem F I p hj₁,
      mem_essentialCoords_coordLump_of_mem F I p hj₂⟩

/-- If at least one of `k₁, k₂` belongs to `I`, then lumping preserves `shareCoord` strictly. -/
theorem shareCoord_coordLump_iff_of_mem [Finite ι] (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) [DecidablePred p] {k₁ k₂ : κ} (hmem : k₁ ∈ I ∨ k₂ ∈ I) :
    shareCoord (fun y ↦ F k₁ ((coordLumpEquiv α F I p).symm y))
        (fun y ↦ F k₂ ((coordLumpEquiv α F I p).symm y)) ↔
      shareCoord (F k₁) (F k₂) := by
  refine ⟨fun h ↦ ?_, shareCoord_coordLump_of_shareCoord F I p⟩
  obtain ⟨c, hc₁, hc₂⟩ := shareCoord_iff.mp h
  rcases c with S | j
  · obtain ⟨j₁, _, hS₁, hj₁⟩ :=
      exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inl S) hc₁
    obtain ⟨j₂, _, hS₂, hj₂⟩ :=
      exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inl S) hc₂
    rcases hmem with hk₁ | hk₂
    · have hk₁S : k₁ ∈ (coordLumpSignature F I j₂).val := by
        rw [hS₂, ← hS₁]
        exact mem_coordLumpSignature.mpr ⟨hk₁, hj₁⟩
      exact shareCoord_iff.mpr ⟨j₂, (mem_coordLumpSignature.mp hk₁S).2, hj₂⟩
    · have hk₂S : k₂ ∈ (coordLumpSignature F I j₁).val := by
        rw [hS₁, ← hS₂]
        exact mem_coordLumpSignature.mpr ⟨hk₂, hj₂⟩
      exact shareCoord_iff.mpr ⟨j₁, hj₁, (mem_coordLumpSignature.mp hk₂S).2⟩
  · exact shareCoord_iff.mpr
      ⟨j.val, exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inr j) hc₁,
        exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inr j) hc₂⟩

/-- Lumping the essential coordinates of `F k₀` along a finset `I` containing all conflict
neighbors of `k₀` preserves the entire coordinate conflict graph `coordConflictGraph F`. -/
theorem coordConflictGraph_coordLump [Finite ι] (F : ∀ k, (Π i, α i) → δ k) {k₀ : κ}
    (I : Finset κ) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j, p j ↔ j ∈ essentialCoords (F k₀))
    (hI : ∀ i, i ≠ k₀ → shareCoord (F k₀) (F i) → i ∈ I) :
    coordConflictGraph (fun k y ↦ F k ((coordLumpEquiv α F I p).symm y)) =
      coordConflictGraph F := by
  ext k₁ k₂
  refine ⟨fun ⟨hne, hshare⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, hshare⟩ ↦ ⟨hne, shareCoord_coordLump_of_shareCoord F I p hshare⟩⟩
  by_cases hk₁ : k₁ = k₀
  · subst hk₁
    have hk₂I : k₂ ∈ I := by
      obtain ⟨c, hc₁, hc₂⟩ := shareCoord_iff.mp hshare
      rcases c with S | j
      · obtain ⟨j₂, hpj₂, _, hj₂⟩ :=
          exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inl S) hc₂
        exact hI k₂ hne.symm (shareCoord_iff.mpr ⟨j₂, (hp j₂).mp hpj₂, hj₂⟩)
      · exact False.elim (j.property ((hp j.val).mpr
          (exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inr j) hc₁)))
    exact (shareCoord_coordLump_iff_of_mem F I p (Or.inr hk₂I)).mp hshare
  · obtain ⟨c, hc₁, hc₂⟩ := shareCoord_iff.mp hshare
    rcases c with S | j
    · obtain ⟨j₁, hpj₁, _, hj₁⟩ :=
        exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inl S) hc₁
      have hk₁I : k₁ ∈ I := hI k₁ hk₁ (shareCoord_iff.mpr ⟨j₁, (hp j₁).mp hpj₁, hj₁⟩)
      exact (shareCoord_coordLump_iff_of_mem F I p (Or.inl hk₁I)).mp hshare
    · exact shareCoord_iff.mpr
        ⟨j.val, exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inr j) hc₁,
          exists_essentialCoord_of_mem_essentialCoords_coordLump F I p (c := .inr j) hc₂⟩

@[instance_reducible]
private noncomputable def fintypeCoordLumpSubfiber [Fintype ι]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) (S : ↥I.powerset) :
    Fintype {j : {j : ι // p j} // coordLumpSignature F I j.val = S} :=
  @Subtype.fintype {j : ι // p j} (fun j ↦ coordLumpSignature F I j.val = S)
    (Classical.decPred _) (@Subtype.fintype ι p (Classical.decPred _) _)

/-- Product measurable space on `Function.coordLumpFiber`. -/
@[reducible] instance instMeasurableSpaceCoordLumpFiber [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) :
    ∀ c, MeasurableSpace (coordLumpFiber α F I p c)
  | .inl _ => MeasurableSpace.pi
  | .inr _ => MeasurableSpace.pi

end CoordLumping

end Function

end

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

universe u_ι u_α

namespace MeasureTheory

section CoordLumpingMeasure

variable {ι : Type u_ι} {κ : Type*} {α : ι → Type u_α} {δ : κ → Type*}

/-- Lumped product probability/measure family corresponding to `Function.coordLumpFiber`. -/
noncomputable def coordLumpMeasure [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop)
    (μ : ∀ i, Measure (α i)) :
    ∀ c : ↥I.powerset ⊕ {j : ι // ¬ p j}, Measure (Function.coordLumpFiber α F I p c)
  | .inl S =>
      @Measure.pi {j : {j : ι // p j} // Function.coordLumpSignature F I j.val = S}
        (fun j ↦ α j.val.val) (Function.fintypeCoordLumpSubfiber F I p S) _
        (fun j ↦ μ j.val.val)
  | .inr j => Measure.pi fun _ : PUnit.{u_ι + 1} ↦ μ j.val

private theorem coordLumpMeasure_inl [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop)
    (μ : ∀ i, Measure (α i)) (S : ↥I.powerset) :
    coordLumpMeasure F I p μ (.inl S) =
      @Measure.pi {j : {j : ι // p j} // Function.coordLumpSignature F I j.val = S}
        (fun j ↦ α j.val.val) (Function.fintypeCoordLumpSubfiber F I p S) _
        (fun j ↦ μ j.val.val) := rfl

private theorem coordLumpMeasure_inr [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop)
    (μ : ∀ i, Measure (α i)) (j : {j : ι // ¬ p j}) :
    coordLumpMeasure F I p μ (.inr j) = Measure.pi (fun _ : PUnit.{u_ι + 1} ↦ μ j.val) := rfl

/-- Probability measure instance on `MeasureTheory.coordLumpMeasure`. -/
noncomputable instance instIsProbabilityMeasureCoordLumpMeasure [Fintype ι]
    [∀ i, MeasurableSpace (α i)] (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (c : ↥I.powerset ⊕ {j : ι // ¬ p j}) :
    IsProbabilityMeasure (coordLumpMeasure F I p μ c) := by
  rcases c with S | j
  · let _ := Function.fintypeCoordLumpSubfiber F I p S
    rw [coordLumpMeasure_inl]
    exact Measure.pi.instIsProbabilityMeasure _
  · rw [coordLumpMeasure_inr]
    exact Measure.pi.instIsProbabilityMeasure _

/-- Sigma-finite measure instance on `MeasureTheory.coordLumpMeasure`. -/
noncomputable instance instSigmaFiniteCoordLumpMeasure [Fintype ι]
    [∀ i, MeasurableSpace (α i)] (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ)
    (p : ι → Prop) (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (c : ↥I.powerset ⊕ {j : ι // ¬ p j}) :
    SigmaFinite (coordLumpMeasure F I p μ c) := by
  rcases c with S | j
  · let _ := Function.fintypeCoordLumpSubfiber F I p S
    rw [coordLumpMeasure_inl]
    exact Measure.pi.sigmaFinite _
  · rw [coordLumpMeasure_inr]
    exact Measure.pi.sigmaFinite _

/-- Measurable equivalence lifting `Function.coordLumpEquiv`. -/
@[expose] noncomputable def coordLumpMeasurableEquiv (α : ι → Type u_α) [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) [DecidablePred p] :
    (Π j : ι, α j) ≃ᵐ
      Π c : ↥I.powerset ⊕ {j : ι // ¬ p j}, Function.coordLumpFiber α F I p c where
  toEquiv := Function.coordLumpEquiv α F I p
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun c ↦ ?_
    rcases c with S | j
    · exact measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val.val
    · exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply j.val
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hp : p j
    · have hfn : (fun y : Π c : ↥I.powerset ⊕ {j : ι // ¬ p j},
          Function.coordLumpFiber α F I p c ↦
          (Function.coordLumpEquiv α F I p).symm y j) =
          fun y ↦ y (Sum.inl (Function.coordLumpSignature F I j)) ⟨⟨j, hp⟩, rfl⟩ := by
        ext y
        exact Function.coordLumpEquiv_symm_apply_of_pos α F I p y hp
      rw [hfn]
      exact (measurable_pi_apply (⟨⟨j, hp⟩, rfl⟩ :
        {j' : {j' : ι // p j'} //
          Function.coordLumpSignature F I j'.val = Function.coordLumpSignature F I j})).comp
        (measurable_pi_apply (Sum.inl (Function.coordLumpSignature F I j)))
    · have hfn : (fun y : Π c : ↥I.powerset ⊕ {j : ι // ¬ p j},
          Function.coordLumpFiber α F I p c ↦
          (Function.coordLumpEquiv α F I p).symm y j) =
          fun y ↦ y (Sum.inr ⟨j, hp⟩) PUnit.unit := by
        ext y
        exact Function.coordLumpEquiv_symm_apply_of_neg α F I p y hp
      rw [hfn]
      exact (measurable_pi_apply (PUnit.unit : PUnit.{u_ι + 1})).comp
        (measurable_pi_apply (Sum.inr ⟨j, hp⟩ : ↥I.powerset ⊕ {j : ι // ¬ p j}))

/-- Coercion to `Equiv` of `MeasureTheory.coordLumpMeasurableEquiv`. -/
@[simp]
theorem coe_coordLumpMeasurableEquiv (α : ι → Type u_α) [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) [DecidablePred p] :
    ⇑(coordLumpMeasurableEquiv α F I p) = Function.coordLumpEquiv α F I p := rfl

/-- Inverse coercion of `MeasureTheory.coordLumpMeasurableEquiv`. -/
@[simp]
theorem coe_coordLumpMeasurableEquiv_symm (α : ι → Type u_α) [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) [DecidablePred p] :
    ⇑(coordLumpMeasurableEquiv α F I p).symm = (Function.coordLumpEquiv α F I p).symm := rfl

/-- Coordinate lumping pushes forward `Measure.pi μ` to `Measure.pi (coordLumpMeasure F I p μ)`. -/
theorem measurePreserving_coordLumpMeasurableEquiv [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (F : ∀ k, (Π i, α i) → δ k) (I : Finset κ) (p : ι → Prop) [DecidablePred p]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (coordLumpMeasurableEquiv α F I p) (Measure.pi μ)
      (Measure.pi (coordLumpMeasure F I p μ)) := by
  classical
  have hsf_inl : ∀ S : ↥I.powerset, SigmaFinite (coordLumpMeasure F I p μ (.inl S)) :=
    fun S ↦ instSigmaFiniteCoordLumpMeasure F I p μ (.inl S)
  have hsf_inr : ∀ j : {j : ι // ¬ p j}, SigmaFinite (coordLumpMeasure F I p μ (.inr j)) :=
    fun j ↦ instSigmaFiniteCoordLumpMeasure F I p μ (.inr j)
  have hsplit : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd α p) (Measure.pi μ)
      ((Measure.pi fun j : {j : ι // p j} ↦ μ j.val).prod
        (Measure.pi fun j : {j : ι // ¬ p j} ↦ μ j.val)) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  let fsig : {j : ι // p j} → ↥I.powerset := fun j ↦ Function.coordLumpSignature F I j.val
  have hfib : MeasurePreserving
      (fun (u : Π j : {j : ι // p j}, α j.val) (S : ↥I.powerset)
        (j : {j : {j : ι // p j} // fsig j = S}) ↦ u j.val)
      (Measure.pi fun j : {j : ι // p j} ↦ μ j.val)
      (Measure.pi fun S : ↥I.powerset ↦ coordLumpMeasure F I p μ (.inl S)) := by
    refine TauCeti.measurePreserving_pi_fiberwise fsig (fun j ↦ μ j.val)
      (fun S : ↥I.powerset ↦ coordLumpMeasure F I p μ (.inl S))
      (g := fun _ u ↦ u) fun S ↦ ?_
    refine ⟨measurable_id, ?_⟩
    rw [show (fun (u : Π j : {j : {j : ι // p j} // fsig j = S}, α j.val.val) ↦ u) = id from rfl,
      Measure.map_id]
    simp only [coordLumpMeasure_inl]
    congr 1
    exact Subsingleton.elim _ _
  have hright : MeasurePreserving
      (fun (v : Π j : {j : ι // ¬ p j}, α j.val) (j : {j : ι // ¬ p j}) (_ : PUnit.{u_ι + 1}) ↦
        v j)
      (Measure.pi fun j : {j : ι // ¬ p j} ↦ μ j.val)
      (Measure.pi fun j : {j : ι // ¬ p j} ↦ coordLumpMeasure F I p μ (.inr j)) := by
    refine measurePreserving_pi (fun j : {j : ι // ¬ p j} ↦ μ j.val)
      (fun j : {j : ι // ¬ p j} ↦ coordLumpMeasure F I p μ (.inr j))
      (f := fun (j : {j : ι // ¬ p j}) (a : α j.val) (_ : PUnit.{u_ι + 1}) ↦ a) fun j ↦ ?_
    have hm : Measurable (fun (a : α j.val) (_ : PUnit.{u_ι + 1}) ↦ a) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    refine ⟨hm, ?_⟩
    rw [coordLumpMeasure_inr]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : (fun (a : α j.val) (_ : PUnit.{u_ι + 1}) ↦ a) ⁻¹' (Set.univ.pi s) =
        s PUnit.unit := by
      ext a
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h ↦ h _, fun h _ ↦ h⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Finset.univ_unique,
      Finset.prod_singleton]
  have hprod := hfib.prod hright
  have hsum : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (Function.coordLumpFiber α F I p)).symm
      ((Measure.pi fun S : ↥I.powerset ↦ coordLumpMeasure F I p μ (.inl S)).prod
        (Measure.pi fun j : {j : ι // ¬ p j} ↦ coordLumpMeasure F I p μ (.inr j)))
      (Measure.pi (coordLumpMeasure F I p μ)) :=
    measurePreserving_sumPiEquivProdPi_symm (coordLumpMeasure F I p μ)
  have hcomp := hsum.comp (hprod.comp hsplit)
  have hfun : ⇑(MeasurableEquiv.sumPiEquivProdPi (Function.coordLumpFiber α F I p)).symm ∘
      (Prod.map
        (fun (u : Π j : {j : ι // p j}, α j.val) (S : ↥I.powerset)
          (j : {j : {j : ι // p j} // fsig j = S}) ↦ u j.val)
        (fun (v : Π j : {j : ι // ¬ p j}, α j.val) (j : {j : ι // ¬ p j}) (_ : PUnit.{u_ι + 1}) ↦
          v j) ∘
      ⇑(MeasurableEquiv.piEquivPiSubtypeProd α p)) =
      ⇑(coordLumpMeasurableEquiv α F I p) := by
    ext x c
    rcases c with S | j <;> rfl
  rwa [← hfun]

end CoordLumpingMeasure

end MeasureTheory

namespace Function

section Witnesses

/-- Domain-authentic positive and negative witness for `Function.essentialCoords`,
`Function.shareCoord`, `Function.coordConflictGraph`, and `Function.coordLumpEquiv`:
on `Fin 4 → Bool` with `F 0 x = x 0 && x 1 && x 2`, `F 1 x = x 1 && x 3`, and `F 2 x = !x 3`,
`F 0` has 3 essential coordinates (`j < 3`) that compress to at most `2 ^ 1 = 2` lumped
coordinates when lumping with neighbor set `I = {1}`, while preserving the coordinate conflict graph
and separating intersecting from disjoint supports. -/
theorem exists_nontrivial_essentialCoords :
    ∃ (F : Fin 3 → (Fin 4 → Bool) → Bool),
      (essentialCoordFinset (F 0)).card = 3 ∧
      (essentialCoordFinset (F 1)).card = 2 ∧
      (essentialCoordFinset (F 2)).card = 1 ∧
      shareCoord (F 0) (F 1) ∧ ¬ shareCoord (F 0) (F 2) ∧
      (coordConflictGraph F).Adj 0 1 ∧ ¬ (coordConflictGraph F).Adj 0 2 ∧
      let I : Finset (Fin 3) := {1}
      let p : Fin 4 → Prop := fun j ↦ j.val < 3
      (essentialCoordFinset (fun y ↦ F 0 ((coordLumpEquiv (fun _ ↦ Bool) F I p).symm y))).card ≤
        2 ∧
      coordConflictGraph (fun k y ↦ F k ((coordLumpEquiv (fun _ ↦ Bool) F I p).symm y)) =
        coordConflictGraph F := by
  let F : Fin 3 → (Fin 4 → Bool) → Bool
    | 0 => fun x ↦ x 0 && x 1 && x 2
    | 1 => fun x ↦ x 1 && x 3
    | 2 => fun x ↦ !x 3
  refine ⟨F, ?_⟩
  have h0_sub : essentialCoords (F 0) ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
    refine essentialCoords_subset_of_dependsOn fun x y hxy ↦ ?_
    simp [F, hxy 0 (by simp), hxy 1 (by simp), hxy 2 (by simp)]
  have h0_mem0 : (0 : Fin 4) ∈ essentialCoords (F 0) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 0 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h0_mem1 : (1 : Fin 4) ∈ essentialCoords (F 0) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 1 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h0_mem2 : (2 : Fin 4) ∈ essentialCoords (F 0) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 2 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h0_eq : essentialCoordFinset (F 0) = {0, 1, 2} := by
    ext j
    simp only [mem_essentialCoordFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hj ↦ by simpa using h0_sub hj, ?_⟩
    rintro (rfl | rfl | rfl) <;> assumption
  have h1_sub : essentialCoords (F 1) ⊆ ({1, 3} : Finset (Fin 4)) := by
    refine essentialCoords_subset_of_dependsOn fun x y hxy ↦ ?_
    simp [F, hxy 1 (by simp), hxy 3 (by simp)]
  have h1_mem1 : (1 : Fin 4) ∈ essentialCoords (F 1) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 1 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h1_mem3 : (3 : Fin 4) ∈ essentialCoords (F 1) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 3 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h1_eq : essentialCoordFinset (F 1) = {1, 3} := by
    ext j
    simp only [mem_essentialCoordFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hj ↦ by simpa using h1_sub hj, ?_⟩
    rintro (rfl | rfl) <;> assumption
  have h2_sub : essentialCoords (F 2) ⊆ ({3} : Finset (Fin 4)) := by
    refine essentialCoords_subset_of_dependsOn fun x y hxy ↦ ?_
    simp [F, hxy 3 (by simp)]
  have h2_mem3 : (3 : Fin 4) ∈ essentialCoords (F 2) :=
    ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 3 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 4 ↦ true)).symm, by simp [F]⟩
  have h2_eq : essentialCoordFinset (F 2) = {3} := by
    ext j
    simp only [mem_essentialCoordFinset, Finset.mem_singleton]
    refine ⟨fun hj ↦ by simpa using h2_sub hj, fun h ↦ h ▸ h2_mem3⟩
  have hshare01 : shareCoord (F 0) (F 1) := shareCoord_iff.mpr ⟨1, h0_mem1, h1_mem1⟩
  have hnot02 : ¬ shareCoord (F 0) (F 2) :=
    not_shareCoord_of_disjoint_dependsOn (s := ({0, 1, 2} : Set (Fin 4)))
      (t := ({3} : Set (Fin 4)))
      ((dependsOn_essentialCoords (F 0)).mono fun j hj ↦ by
        simpa [Finset.coe_insert, Finset.coe_singleton] using h0_sub hj)
      ((dependsOn_essentialCoords (F 2)).mono fun j hj ↦ by
        simpa [Finset.coe_singleton] using h2_sub hj)
      (Set.disjoint_iff.mpr fun j ⟨hj₁, hj₂⟩ ↦ by fin_cases j <;> simp at hj₁ hj₂)
  have hI : ∀ i : Fin 3, i ≠ 0 → shareCoord (F 0) (F i) → i ∈ ({1} : Finset (Fin 3)) := by
    intro i hi hsi
    fin_cases i
    · exact absurd rfl hi
    · exact Finset.mem_singleton_self 1
    · exact absurd hsi hnot02
  have hp : ∀ j : Fin 4, j.val < 3 ↔ j ∈ essentialCoords (F 0) := by
    intro j
    rw [← mem_essentialCoordFinset, h0_eq]
    fin_cases j <;> simp
  have hdep0 : DependsOn (F 0) {j : Fin 4 | j.val < 3} :=
    (dependsOn_essentialCoords (F 0)).mono fun j hj ↦ (hp j).mpr hj
  refine ⟨by rw [h0_eq]; decide, by rw [h1_eq]; decide, by rw [h2_eq]; decide, hshare01, hnot02,
    ⟨by decide, hshare01⟩, fun h ↦ hnot02 h.2, ?_, ?_⟩
  · exact (essentialCoordFinset_coordLump_card_le F {1} (fun j : Fin 4 ↦ j.val < 3) (k := 0)
      hdep0).trans (by rw [Finset.card_singleton]; norm_num)
  · exact coordConflictGraph_coordLump F (k₀ := 0) {1} (fun j : Fin 4 ↦ j.val < 3) hp hI

end Witnesses

end Function

namespace ProbabilityTheory

section Witnesses

/-- Domain-authentic joint witness connecting product-space Markov inequalities and
`IsEventDependencyDigraph` on uniform `Fin 3 → Bool` and `Bool × Bool` probability spaces. -/
theorem exists_nontrivial_coordConflictGraph_and_markov :
    ∃ (μb : Measure Bool) (A : Fin 3 → Set (Fin 3 → Bool)) (B : Set (Bool × Bool)),
      IsProbabilityMeasure μb ∧
      (∀ k, MeasurableSet (A k)) ∧
      MeasurableSet B ∧
      IsEventDependencyDigraph (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).toDigraph
        A (Measure.pi fun _ ↦ μb) ∧
      (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).Adj 0 1 ∧
      ¬ (Function.coordConflictGraph (fun k x ↦ x ∈ A k)).Adj 0 2 ∧
      (μb.prod μb).real B = 1 / 4 ∧
      μb.real {ω₁ : Bool | 2 * (μb.prod μb).real B ≤ μb.real (Prod.mk ω₁ ⁻¹' B)} ≤ 1 / 2 := by
  let μb : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμb_prob : IsProbabilityMeasure μb := by
    refine ⟨by simp [μb, ENNReal.inv_two_add_inv_two]⟩
  let A : Fin 3 → Set (Fin 3 → Bool)
    | 0 => {x | x 0 = true ∧ x 1 = true}
    | 1 => {x | x 1 = true ∧ x 2 = true}
    | 2 => {x | x 2 = false}
  let B : Set (Bool × Bool) := {(true, false)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (Set.toFinite (A k)).measurableSet
  have hB_meas : MeasurableSet B := measurableSet_singleton _
  have h0_ess1 : (1 : Fin 3) ∈ Function.essentialCoords (fun x ↦ x ∈ A 0) := by
    refine ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 1 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 3 ↦ true)).symm, ?_⟩
    simp [A]
  have h1_ess1 : (1 : Fin 3) ∈ Function.essentialCoords (fun x ↦ x ∈ A 1) := by
    refine ⟨fun _ ↦ true, Function.update (fun _ ↦ true) 1 false,
      fun i hi ↦ (Function.update_of_ne hi false (fun _ : Fin 3 ↦ true)).symm, ?_⟩
    simp [A]
  have h0_sub : Function.essentialCoords (fun x ↦ x ∈ A 0) ⊆ ({0, 1} : Set (Fin 3)) := by
    refine Function.essentialCoords_subset_of_dependsOn fun x y hxy ↦ ?_
    simp [A, hxy 0 (by simp), hxy 1 (by simp)]
  have h2_sub : Function.essentialCoords (fun x ↦ x ∈ A 2) ⊆ ({2} : Set (Fin 3)) := by
    refine Function.essentialCoords_subset_of_dependsOn fun x y hxy ↦ ?_
    simp [A, hxy 2 (by simp)]
  have hnot02 : ¬ Function.shareCoord (fun x ↦ x ∈ A 0) (fun x ↦ x ∈ A 2) :=
    Function.not_shareCoord_of_disjoint_dependsOn
      ((Function.dependsOn_essentialCoords _).mono h0_sub)
      ((Function.dependsOn_essentialCoords _).mono h2_sub)
      (Set.disjoint_iff.mpr fun j ⟨hj₁, hj₂⟩ ↦ by fin_cases j <;> simp_all)
  have hB_prob : (μb.prod μb).real B = 1 / 4 := by
    have hprod : (μb.prod μb) {(true, false)} = μb {true} * μb {false} := by
      simpa [Set.singleton_prod_singleton] using
        Measure.prod_prod (μ := μb) (ν := μb) {true} {false}
    have htrue : μb {true} = 2⁻¹ := by simp [μb]
    have hfalse : μb {false} = 2⁻¹ := by simp [μb]
    rw [measureReal_def, hprod, htrue, hfalse]
    norm_num [ENNReal.toReal_mul]
  refine ⟨μb, A, B, hμb_prob, hA_meas, hB_meas,
    isEventDependencyDigraph_coordConflictGraph (fun _ ↦ μb) A hA_meas,
    ⟨by decide, Function.shareCoord_iff.mpr ⟨1, h0_ess1, h1_ess1⟩⟩,
    fun h ↦ hnot02 h.2, hB_prob, ?_⟩
  simpa using MeasureTheory.prodMarkov_threshold hB_meas (c := 2 * (μb.prod μb).real B) (τ := 2)
    (by linarith) (by norm_num) (by linarith)

end Witnesses

end ProbabilityTheory
