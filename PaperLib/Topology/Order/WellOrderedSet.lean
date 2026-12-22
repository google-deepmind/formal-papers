module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Well-Ordered Subsets of Linearly Ordered Spaces

This module develops the order-theoretic, topological, and measure-theoretic structure of
well-ordered subsets (`Set.IsWF`) of linearly ordered spaces:

1. **Order well-ordering and strict upper successors**: on a linear order `α`, any well-founded
   subset `s : Set α` induces a well-order on the subtype `s` (`Set.IsWF.wellFoundedLT_subtype`,
   `Set.IsWF.isWellOrder_subtype`). Every upper slice `s ∩ (a, ∞)` is again well-founded
   (`Set.IsWF.upperSlice`), yielding a canonical least strict successor `Set.IsWF.strictSucc`
   whenever `s ∩ (a, ∞)` is nonempty, separated from `s` by a disjoint open gap
   `(a, hs.strictSucc hne)` (`Set.IsWF.disjoint_Ioo_strictSucc`). Distinct elements of `s` with
   nonempty upper slices have pairwise disjoint successor gap intervals
   (`Set.IsWF.disjoint_Ioo_strictSucc_of_ne`), while at most one element of `s` has empty strict
   upper slice (`Set.subsingleton_maximalSlice`).
2. **Countability in second-countable and separable dense order topologies**: every well-ordered
   subset of a second-countable linearly ordered topological space is countable
   (`Set.IsWF.countable`), and consequently every well-ordered subset of a separable densely
   ordered space with the order topology is countable (`Set.IsWF.countable_of_separableSpace`).
3. **Nowhere density in nontrivial densely ordered spaces**: in any nontrivial densely ordered
   linearly ordered space equipped with the order topology (without any countability or
   metrizability assumption), every well-ordered subset is nowhere dense
   (`Set.IsWF.isNowhereDense`), and dually every co-well-founded subset is nowhere dense
   (`Set.WellFoundedOn.isNowhereDense_gt`).
4. **Atomless and absolutely continuous measure zero**: in a second-countable (or separable dense)
   linearly ordered space with the order topology, every well-ordered subset has measure zero under
   any measure vanishing on singletons (`Set.IsWF.measure_zero`,
   `Set.IsWF.measure_zero_of_separableSpace`) and under any measure absolutely continuous with
   respect to such a measure (`Set.IsWF.measure_zero_of_absolutelyContinuous`,
   `Set.IsWF.measure_zero_of_absolutelyContinuous_of_separableSpace`).
5. **Sharpness and counterexamples**: concrete examples in `OrderTopology` showing that
   nontriviality (`OrderTopology.unitUniv_isWF_and_not_isNowhereDense`) and dense ordering
   (`OrderTopology.intNonneg_isWF_and_not_isNowhereDense`) are essential for nowhere density, that
   infinite well-ordered subsets of `ℝ` need not be closed (`OrderTopology.negReciprocalSet`,
   `OrderTopology.zero_mem_closure_diff_negReciprocalSet`), and that countable nowhere-dense
   subsets of `ℝ` need not be well-ordered (`OrderTopology.posReciprocalSet`,
   `OrderTopology.posReciprocalSet_countable_isNowhereDense_not_isWF`).

## Main declarations

- `Set.IsWF.wellFoundedLT_subtype`, `Set.IsWF.isWellOrder_subtype`, `Set.IsWF.upperSlice`:
  subtype well-ordering and hereditary well-foundedness of strict upper slices.
- `Set.IsWF.strictSucc`, `Set.IsWF.strictSucc_def`, `Set.IsWF.strictSucc_mem`,
  `Set.IsWF.lt_strictSucc`, `Set.IsWF.strictSucc_le_of_lt`, `Set.IsWF.lt_strictSucc_iff_le`,
  `Set.IsWF.le_strictSucc_iff`, `Set.IsWF.strictSucc_eq_iff`,
  `Set.IsWF.disjoint_Ioo_strictSucc`, `Set.IsWF.disjoint_Ioo_strictSucc_of_ne`,
  `Set.subsingleton_maximalSlice`: least strict upper successor and pairwise disjoint open-gap
  decomposition.
- `Set.IsWF.countable`, `Set.IsWF.countable_of_separableSpace`: countability of well-ordered
  subsets in second-countable and separable dense order topologies.
- `Set.IsWF.isNowhereDense`, `Set.WellFoundedOn.isNowhereDense_gt`: nowhere density of
  well-ordered and co-well-founded subsets in nontrivial densely ordered order topologies.
- `Set.IsWF.measure_zero`, `Set.IsWF.measure_zero_of_absolutelyContinuous`,
  `Set.IsWF.measure_zero_of_separableSpace`,
  `Set.IsWF.measure_zero_of_absolutelyContinuous_of_separableSpace`: vanishing of atomless and
  absolutely continuous measures on well-ordered subsets.
- `OrderTopology.unitUniv_isWF_and_not_isNowhereDense`,
  `OrderTopology.intNonneg_isWF_and_not_isNowhereDense`, `OrderTopology.negReciprocalSet`,
  `OrderTopology.negReciprocalSet_def`, `OrderTopology.mem_negReciprocalSet`,
  `OrderTopology.mem_negReciprocalSet_iff`, `OrderTopology.negReciprocal_mem_negReciprocalSet`,
  `OrderTopology.negReciprocalSet_infinite`, `OrderTopology.negReciprocalSet_isWF`,
  `OrderTopology.negReciprocalSet_countable`, `OrderTopology.negReciprocalSet_isNowhereDense`,
  `OrderTopology.zero_mem_closure_diff_negReciprocalSet`, `OrderTopology.posReciprocalSet`,
  `OrderTopology.posReciprocalSet_def`, `OrderTopology.mem_posReciprocalSet`,
  `OrderTopology.mem_posReciprocalSet_iff`, `OrderTopology.posReciprocal_mem_posReciprocalSet`,
  `OrderTopology.posReciprocalSet_countable`, `OrderTopology.posReciprocalSet_isNowhereDense`,
  `OrderTopology.not_isWF_posReciprocalSet`,
  `OrderTopology.posReciprocalSet_countable_isNowhereDense_not_isWF`: hypothesis-sharpness
  examples and counterexamples.

## References

* Ulvi Yurtsever, *Does the Hardin-Taylor Predictor Actually Predict the Future? Yes; but Only
  in Retrospect*, arXiv:2608.13899 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped MeasureTheory

namespace Set

/-! ### Order well-ordering and strict upper successors -/

section LinearOrder

variable {α : Type*} [LinearOrder α] {s : Set α}

/-- A well-founded subset of a linearly ordered type has a well-founded strict order on the
induced subtype. -/
theorem IsWF.wellFoundedLT_subtype (hs : s.IsWF) : WellFoundedLT s :=
  Subrelation.wf (fun h ↦ Subtype.coe_lt_coe.mpr h) hs

/-- A well-founded subset of a linearly ordered type is well-ordered by `<` on the induced
subtype. -/
theorem IsWF.isWellOrder_subtype (hs : s.IsWF) : IsWellOrder s (· < ·) := by
  let _ := hs.wellFoundedLT_subtype
  infer_instance

/-- Intersecting a well-founded subset `s` with the strict upper ray `Set.Ioi a` preserves
well-foundedness. -/
theorem IsWF.upperSlice (hs : s.IsWF) (a : α) : (s ∩ Set.Ioi a).IsWF :=
  hs.mono Set.inter_subset_left

/-- The least element of `s` strictly greater than `a`, defined whenever the strict upper slice
`s ∩ Set.Ioi a` is nonempty. -/
noncomputable def IsWF.strictSucc (hs : s.IsWF) {a : α}
    (hne : (s ∩ Set.Ioi a).Nonempty) : α :=
  (hs.mono Set.inter_subset_left).min hne

/-- Unfolding identity expressing `Set.IsWF.strictSucc` as the `Set.IsWF.min` of the strict upper
slice `s ∩ Set.Ioi a`. -/
theorem IsWF.strictSucc_def (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) :
    hs.strictSucc hne = (hs.mono Set.inter_subset_left).min hne := by
  rfl

/-- The least strict upper successor `hs.strictSucc hne` belongs to `s`. -/
@[simp, grind ←]
theorem IsWF.strictSucc_mem (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) :
    hs.strictSucc hne ∈ s :=
  ((hs.mono Set.inter_subset_left).min_mem hne).1

/-- The least strict upper successor `hs.strictSucc hne` is strictly greater than `a`. -/
@[simp]
theorem IsWF.lt_strictSucc (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) :
    a < hs.strictSucc hne :=
  ((hs.mono Set.inter_subset_left).min_mem hne).2

/-- Minimality of `hs.strictSucc hne` among all elements of `s` strictly greater than `a`. -/
theorem IsWF.strictSucc_le_of_lt (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty)
    {b : α} (hb : b ∈ s) (hab : a < b) : hs.strictSucc hne ≤ b :=
  (hs.mono Set.inter_subset_left).min_le hne ⟨hb, hab⟩

/-- An element `b ∈ s` lies strictly below `hs.strictSucc hne` if and only if `b ≤ a`. -/
theorem IsWF.lt_strictSucc_iff_le (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty)
    {b : α} (hb : b ∈ s) : b < hs.strictSucc hne ↔ b ≤ a :=
  ⟨fun h ↦ le_of_not_gt fun hab ↦ h.not_ge (hs.strictSucc_le_of_lt hne hb hab),
    fun hba ↦ hba.trans_lt (hs.lt_strictSucc hne)⟩

/-- Lower bounds for `hs.strictSucc hne` coincide with uniform lower bounds for all elements of `s`
strictly greater than `a`. -/
theorem IsWF.le_strictSucc_iff (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) {c : α} :
    c ≤ hs.strictSucc hne ↔ ∀ b ∈ s, a < b → c ≤ b :=
  ⟨fun hc _ hb hab ↦ hc.trans (hs.strictSucc_le_of_lt hne hb hab),
    fun h ↦ h _ (hs.strictSucc_mem hne) (hs.lt_strictSucc hne)⟩

/-- Characterization of `hs.strictSucc hne` as the unique least element of `s` strictly above
`a`. -/
theorem IsWF.strictSucc_eq_iff (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) {c : α} :
    hs.strictSucc hne = c ↔ c ∈ s ∧ a < c ∧ ∀ b ∈ s, a < b → c ≤ b := by
  constructor
  · rintro rfl
    exact ⟨hs.strictSucc_mem hne, hs.lt_strictSucc hne,
      fun _ hb hab ↦ hs.strictSucc_le_of_lt hne hb hab⟩
  · rintro ⟨hcs, hac, hmin⟩
    exact le_antisymm (hs.strictSucc_le_of_lt hne hcs hac)
      (hmin _ (hs.strictSucc_mem hne) (hs.lt_strictSucc hne))

/-- The open interval `(a, hs.strictSucc hne)` contains no elements of `s`. -/
theorem IsWF.disjoint_Ioo_strictSucc (hs : s.IsWF) {a : α} (hne : (s ∩ Set.Ioi a).Nonempty) :
    Disjoint (Set.Ioo a (hs.strictSucc hne)) s :=
  Set.disjoint_left.mpr fun _ hx hxs ↦ hx.2.not_ge (hs.strictSucc_le_of_lt hne hxs hx.1)

/-- For distinct elements `a, b ∈ s` possessing strict upper elements in `s`, their open successor
gap intervals `(a, hs.strictSucc hne_a)` and `(b, hs.strictSucc hne_b)` are disjoint. -/
theorem IsWF.disjoint_Ioo_strictSucc_of_ne (hs : s.IsWF) {a b : α}
    (hne_a : (s ∩ Set.Ioi a).Nonempty) (hne_b : (s ∩ Set.Ioi b).Nonempty)
    (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    Disjoint (Set.Ioo a (hs.strictSucc hne_a)) (Set.Ioo b (hs.strictSucc hne_b)) := by
  rcases hab.lt_or_gt with hlt | hgt
  · exact Set.disjoint_left.mpr fun x hxa hxb ↦
      (hxa.2.trans_le (hs.strictSucc_le_of_lt hne_a hb hlt)).not_gt hxb.1
  · exact Set.disjoint_left.mpr fun x hxa hxb ↦
      (hxb.2.trans_le (hs.strictSucc_le_of_lt hne_b ha hgt)).not_gt hxa.1

/-- In any linearly ordered type, a subset `s` contains at most one element whose strict upper
slice `s ∩ Set.Ioi a` is empty (namely, its maximum when one exists). -/
theorem subsingleton_maximalSlice (s : Set α) : {a ∈ s | s ∩ Set.Ioi a = ∅}.Subsingleton := by
  rintro a ⟨ha, ha_emp⟩ b ⟨hb, hb_emp⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim <| Set.eq_empty_iff_forall_notMem.mp ha_emp b ⟨hb, hlt⟩
  · rfl
  · exact False.elim <| Set.eq_empty_iff_forall_notMem.mp hb_emp a ⟨ha, hgt⟩

end LinearOrder

/-! ### Countability in second-countable and separable dense order topologies -/

section Countable

/-- Every well-founded subset of a linearly ordered second-countable space with the order topology
is countable. -/
theorem IsWF.countable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] {s : Set α} (hs : s.IsWF) : s.Countable := by
  have hsep : {x ∈ s | ∃ z, x < z ∧ ∀ y ∈ s, x < y → z ≤ y}.Countable :=
    countable_image_lt_image_Ioi_within s id
  refine (hsep.union (subsingleton_maximalSlice s).countable).mono fun x hx ↦ ?_
  rcases Set.eq_empty_or_nonempty (s ∩ Set.Ioi x) with hemp | hne
  · exact Or.inr ⟨hx, hemp⟩
  · exact Or.inl ⟨hx, hs.strictSucc hne, hs.lt_strictSucc hne,
      fun y hy hxy ↦ hs.strictSucc_le_of_lt hne hy hxy⟩

/-- Every well-founded subset of a separable densely ordered linear order equipped with the order
topology is countable. -/
theorem IsWF.countable_of_separableSpace {α : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] [TopologicalSpace.SeparableSpace α] {s : Set α}
    (hs : s.IsWF) : s.Countable := by
  have : SecondCountableTopology α := .of_separableSpace_orderTopology α
  exact hs.countable

end Countable

/-! ### Nowhere density in nontrivial densely ordered spaces -/

section NowhereDense

/-- In a nontrivial densely ordered linear order equipped with the order topology, every
well-founded subset is nowhere dense. -/
theorem IsWF.isNowhereDense {α : Type*} [LinearOrder α] [DenselyOrdered α] [Nontrivial α]
    [TopologicalSpace α] [OrderTopology α] {s : Set α} (hs : s.IsWF) : IsNowhereDense s := by
  rw [IsNowhereDense]
  by_contra hne_int
  obtain ⟨a, b, hab, hIoo⟩ :=
    isOpen_interior.exists_Ioo_subset (Set.ne_empty_iff_nonempty.mp hne_int)
  have hcl : Set.Ioo a b ⊆ closure s := hIoo.trans interior_subset
  have hstep : ∀ u, a < u → u ≤ b → ∃ y ∈ s, a < y ∧ y < u := by
    intro u hau hub
    obtain ⟨c, hac, hcu⟩ := exists_between hau
    have hc_cl : c ∈ closure s := hcl ⟨hac, hcu.trans_le hub⟩
    obtain ⟨y, ⟨hay, hyu⟩, hys⟩ := mem_closure_iff.mp hc_cl (Set.Ioo a u) isOpen_Ioo ⟨hac, hcu⟩
    exact ⟨y, hys, hay, hyu⟩
  obtain ⟨y₀, hy₀s, hay₀, hy₀b⟩ := hstep b hab le_rfl
  let step : {y : α // y ∈ s ∧ a < y ∧ y < b} → {y : α // y ∈ s ∧ a < y ∧ y < b} := fun y ↦
    let h := hstep y.val y.property.2.1 y.property.2.2.le
    ⟨Classical.choose h,
      let hspec := Classical.choose_spec h
      ⟨hspec.1, hspec.2.1, hspec.2.2.trans y.property.2.2⟩⟩
  let seq : ℕ → {y : α // y ∈ s ∧ a < y ∧ y < b} := Nat.rec ⟨y₀, hy₀s, hay₀, hy₀b⟩ fun _ y ↦ step y
  have hanti : StrictAnti fun n ↦ (seq n).val :=
    strictAnti_nat_of_succ_lt fun n ↦ (Classical.choose_spec
      (hstep (seq n).val (seq n).property.2.1 (seq n).property.2.2.le)).2.2
  exact Set.isWF_iff_no_descending_seq.mp hs (fun n ↦ (seq n).val) hanti fun n ↦ (seq n).property.1

/-- Dual version of `Set.IsWF.isNowhereDense`: in a nontrivial densely ordered linear order
equipped with the order topology, every subset well-founded with respect to `>` (containing no
strictly increasing sequence) is nowhere dense. -/
theorem WellFoundedOn.isNowhereDense_gt {α : Type*} [LinearOrder α] [DenselyOrdered α]
    [Nontrivial α] [TopologicalSpace α] [OrderTopology α] {s : Set α}
    (hs : s.WellFoundedOn (· > ·)) : IsNowhereDense s :=
  Set.IsWF.isNowhereDense (α := αᵒᵈ) (s := OrderDual.ofDual ⁻¹' s) hs

end NowhereDense

/-! ### Vanishing under atomless and absolutely continuous measures -/

section MeasureZero

/-- In a second-countable linearly ordered space with the order topology, every well-founded subset
has measure zero under any measure vanishing on singletons. -/
theorem IsWF.measure_zero {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] {s : Set α} (hs : s.IsWF)
    (μ : MeasureTheory.Measure α) [MeasureTheory.NullSingletonClass μ] : μ s = 0 :=
  hs.countable.measure_zero μ

/-- In a second-countable linearly ordered space with the order topology, every well-founded subset
has measure zero under any measure absolutely continuous with respect to a measure vanishing on
singletons. -/
theorem IsWF.measure_zero_of_absolutelyContinuous {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    {s : Set α} (hs : s.IsWF) {μ ν : MeasureTheory.Measure α}
    [MeasureTheory.NullSingletonClass μ] (hν : ν ≪ μ) : ν s = 0 :=
  hν (hs.measure_zero μ)

/-- Separable densely ordered version of `Set.IsWF.measure_zero`: every well-founded subset has
measure zero under any measure vanishing on singletons. -/
theorem IsWF.measure_zero_of_separableSpace {α : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] [TopologicalSpace.SeparableSpace α]
    [MeasurableSpace α] {s : Set α} (hs : s.IsWF) (μ : MeasureTheory.Measure α)
    [MeasureTheory.NullSingletonClass μ] : μ s = 0 :=
  hs.countable_of_separableSpace.measure_zero μ

/-- Separable densely ordered version of `Set.IsWF.measure_zero_of_absolutelyContinuous`: every
well-founded subset has measure zero under any measure absolutely continuous with respect to a
measure vanishing on singletons. -/
theorem IsWF.measure_zero_of_absolutelyContinuous_of_separableSpace {α : Type*} [LinearOrder α]
    [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α] [TopologicalSpace.SeparableSpace α]
    [MeasurableSpace α] {s : Set α} (hs : s.IsWF) {μ ν : MeasureTheory.Measure α}
    [MeasureTheory.NullSingletonClass μ] (hν : ν ≪ μ) : ν s = 0 :=
  hν (hs.measure_zero_of_separableSpace μ)

end MeasureZero

end Set

/-! ### Sharpness examples and counterexamples -/

namespace OrderTopology

/-- Sharpness of `[Nontrivial α]` in `Set.IsWF.isNowhereDense`: on the one-point linearly ordered
space `Unit` (which is vacuously densely ordered and carries the order topology), `Set.univ` is
well-founded yet not nowhere dense. -/
theorem unitUniv_isWF_and_not_isNowhereDense :
    (Set.univ : Set Unit).IsWF ∧ ¬ IsNowhereDense (Set.univ : Set Unit) := by
  refine ⟨Set.IsWF.of_wellFoundedLT _, ?_⟩
  rw [IsNowhereDense, closure_univ, interior_univ]
  exact Set.univ_nonempty.ne_empty

/-- Sharpness of `[DenselyOrdered α]` in `Set.IsWF.isNowhereDense`: on the nontrivial linearly
ordered space `ℤ` with its order (discrete) topology, the nonnegative ray `Set.Ici 0` is
well-founded yet not nowhere dense. -/
theorem intNonneg_isWF_and_not_isNowhereDense :
    (Set.Ici (0 : ℤ)).IsWF ∧ ¬ IsNowhereDense (Set.Ici (0 : ℤ)) := by
  refine ⟨BddBelow.wellFoundedOn_lt bddBelow_Ici, ?_⟩
  rw [IsNowhereDense, (isClosed_discrete _).closure_eq, (isOpen_discrete _).interior_eq]
  exact Set.nonempty_Ici.ne_empty

/-- The well-ordered subset `{-1/(n + 1) | n ∈ ℕ}` of `ℝ`, which has order type `ω` and
accumulates at `0` from the left without containing `0`. -/
noncomputable def negReciprocalSet : Set ℝ :=
  Set.range fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))

/-- Explicit range unfolding for `OrderTopology.negReciprocalSet`. -/
theorem negReciprocalSet_def :
    negReciprocalSet = Set.range fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) := by
  rfl

/-- Membership characterization for `OrderTopology.negReciprocalSet` in `1 / (n + 1)` form. -/
theorem mem_negReciprocalSet {x : ℝ} :
    x ∈ negReciprocalSet ↔ ∃ n : ℕ, -(1 / ((n : ℝ) + 1)) = x := by
  rfl

/-- Membership characterization for `OrderTopology.negReciprocalSet` in inverse form. -/
theorem mem_negReciprocalSet_iff {x : ℝ} :
    x ∈ negReciprocalSet ↔ ∃ n : ℕ, -((n : ℝ) + 1)⁻¹ = x := by
  simp [negReciprocalSet_def]

/-- Every term `-(1 / (n + 1))` belongs to `OrderTopology.negReciprocalSet`. -/
theorem negReciprocal_mem_negReciprocalSet (n : ℕ) :
    -(1 / ((n : ℝ) + 1)) ∈ negReciprocalSet :=
  ⟨n, rfl⟩

private lemma strictAnti_posReciprocal : StrictAnti fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
  intro m n hmn
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt : ((m : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
  exact one_div_lt_one_div_of_lt hm hlt

private lemma strictMono_negReciprocal : StrictMono fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) :=
  fun _ _ hmn ↦ neg_lt_neg (strictAnti_posReciprocal hmn)

/-- The set `OrderTopology.negReciprocalSet` is infinite. -/
theorem negReciprocalSet_infinite : negReciprocalSet.Infinite :=
  Set.infinite_range_of_injective strictMono_negReciprocal.injective

/-- The set `OrderTopology.negReciprocalSet` is a well-founded (hence well-ordered) subset of
`ℝ`. -/
theorem negReciprocalSet_isWF : negReciprocalSet.IsWF := by
  rw [negReciprocalSet_def, Set.IsWF, Set.wellFoundedOn_range]
  exact WellFounded.mono wellFounded_lt fun _ _ h ↦ strictMono_negReciprocal.lt_iff_lt.mp h

/-- The set `OrderTopology.negReciprocalSet` is countable, instantiating `Set.IsWF.countable` on
`ℝ`. -/
theorem negReciprocalSet_countable : negReciprocalSet.Countable :=
  negReciprocalSet_isWF.countable

/-- The set `OrderTopology.negReciprocalSet` is nowhere dense in `ℝ`, instantiating
`Set.IsWF.isNowhereDense` on `ℝ`. -/
theorem negReciprocalSet_isNowhereDense : IsNowhereDense negReciprocalSet :=
  negReciprocalSet_isWF.isNowhereDense

/-- A well-ordered subset of `ℝ` need not be closed: `0` lies in the topological closure of
`OrderTopology.negReciprocalSet` but not in `OrderTopology.negReciprocalSet` itself. -/
theorem zero_mem_closure_diff_negReciprocalSet :
    (0 : ℝ) ∈ closure negReciprocalSet \ negReciprocalSet := by
  refine ⟨mem_closure_iff.mpr fun U hU h0U ↦ ?_, ?_⟩
  · obtain ⟨l, u, ⟨hl0, h0u⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds h0U)
    have hpos : 0 < -l := neg_pos.mpr hl0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / -l)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((n : ℝ) + 1) < -l := by
      have hlt : 1 / -l < (n : ℝ) + 1 := hn.trans (lt_add_one (n : ℝ))
      exact (one_div_lt hn1 hpos).mpr hlt
    have hx_gt : l < -(1 / ((n : ℝ) + 1)) := lt_neg.mp hinv_lt
    have hx_lt : -(1 / ((n : ℝ) + 1)) < u :=
      (neg_neg_of_pos (one_div_pos.mpr hn1)).trans h0u
    exact ⟨-(1 / ((n : ℝ) + 1)), hsub ⟨hx_gt, hx_lt⟩, negReciprocal_mem_negReciprocalSet n⟩
  · rintro ⟨n, hn⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hneg : -(1 / ((n : ℝ) + 1)) < 0 := neg_neg_of_pos (one_div_pos.mpr hn1)
    exact hneg.ne hn

/-- The co-well-ordered subset `{1/(n + 1) | n ∈ ℕ}` of `ℝ`, which has order type `ω*` and
witnesses that countable nowhere-dense subsets of `ℝ` need not be well-ordered. -/
noncomputable def posReciprocalSet : Set ℝ :=
  Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)

/-- Explicit range unfolding for `OrderTopology.posReciprocalSet`. -/
theorem posReciprocalSet_def :
    posReciprocalSet = Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
  rfl

/-- Membership characterization for `OrderTopology.posReciprocalSet` in `1 / (n + 1)` form. -/
theorem mem_posReciprocalSet {x : ℝ} :
    x ∈ posReciprocalSet ↔ ∃ n : ℕ, 1 / ((n : ℝ) + 1) = x := by
  rfl

/-- Membership characterization for `OrderTopology.posReciprocalSet` in inverse form. -/
theorem mem_posReciprocalSet_iff {x : ℝ} :
    x ∈ posReciprocalSet ↔ ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ = x := by
  simp [posReciprocalSet_def]

/-- Every term `1 / (n + 1)` belongs to `OrderTopology.posReciprocalSet`. -/
theorem posReciprocal_mem_posReciprocalSet (n : ℕ) :
    1 / ((n : ℝ) + 1) ∈ posReciprocalSet :=
  ⟨n, rfl⟩

/-- The set `OrderTopology.posReciprocalSet` is countable. -/
theorem posReciprocalSet_countable : posReciprocalSet.Countable :=
  Set.countable_range _

/-- The set `OrderTopology.posReciprocalSet` is nowhere dense in `ℝ`. -/
theorem posReciprocalSet_isNowhereDense : IsNowhereDense posReciprocalSet := by
  apply Set.WellFoundedOn.isNowhereDense_gt
  rw [posReciprocalSet_def, Set.wellFoundedOn_range]
  exact WellFounded.mono wellFounded_lt fun _ _ h ↦ strictAnti_posReciprocal.lt_iff_gt.mp h

/-- The set `OrderTopology.posReciprocalSet` is not well-founded with respect to `<`. -/
theorem not_isWF_posReciprocalSet : ¬ posReciprocalSet.IsWF := fun hwf ↦
  Set.isWF_iff_no_descending_seq.mp hwf (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    strictAnti_posReciprocal posReciprocal_mem_posReciprocalSet

/-- Failure of the converse to `Set.IsWF.countable` and `Set.IsWF.isNowhereDense`: the positive
reciprocal sequence `{1/(n + 1) | n ∈ ℕ}` in `ℝ` is both countable and nowhere dense, yet fails to
be well-ordered. -/
theorem posReciprocalSet_countable_isNowhereDense_not_isWF :
    posReciprocalSet.Countable ∧ IsNowhereDense posReciprocalSet ∧ ¬ posReciprocalSet.IsWF :=
  ⟨posReciprocalSet_countable, posReciprocalSet_isNowhereDense, not_isWF_posReciprocalSet⟩

end OrderTopology
