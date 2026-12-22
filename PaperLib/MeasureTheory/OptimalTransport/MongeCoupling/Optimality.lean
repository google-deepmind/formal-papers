module

public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Finite.Basic
public import TauCeti.Order.Lattice.Submodular

/-!
# Comonotone Multi-Marginal Couplings and Submodular Cost Optimality

For a family of probability mass functions `μ : ∀ i, PMF (X i)` on finite linear orders, a
multi-marginal coupling `π : TauCeti.FiniteMultiCoupling μ` is **monotone** (comonotone /
chain-supported) when its support `{x : ∀ i, X i | π.1 x ≠ 0}` is a chain in the coordinatewise
product order.

This module constructs the canonical quantile-interval overlap coupling
`TauCeti.FiniteMultiCoupling.monotone μ`, proves existence and uniqueness of monotone multi-marginal
couplings together with the lower-orthant cumulative distribution formula, and proves the
multi-marginal Monge optimality theorem of Bein, Brucker, Park, and Pathak in Lean with standard
axioms: a cost `c : (∀ i, X i) → ℝ` is submodular (`TauCeti.IsSubmodular c`) if and only if
`TauCeti.FiniteMultiCoupling.monotone μ` minimizes `π ↦ π.cost c` for every choice of marginals `μ`.

## Main declarations

- `PMF.prefixLtSum`, `PMF.prefixLtSum_def`, `PMF.prefixLeSum`, `PMF.prefixLeSum_def`,
  `PMF.prefixLtSum_nonneg`, `PMF.prefixLeSum_nonneg`, `PMF.prefixLtSum_le_prefixLeSum`,
  `PMF.prefixLeSum_le_one`, `PMF.prefixLtSum_le_one`, `PMF.prefixLeSum_sub_prefixLtSum`,
  `PMF.prefixLeSum_le_prefixLtSum_of_lt`, `PMF.prefixLeSum_mono`,
  `PMF.disjoint_Ico_prefix_of_ne`, `PMF.pairwise_disjoint_Ico_prefix`, `PMF.iUnion_Ico_prefix`:
  strict and weak cumulative prefix sums of a finite linear-order PMF and the half-open quantile
  partition of `[0, 1)`.
- `PMF.quantileCell`, `PMF.quantileCell_def`, `PMF.quantileCell_eq_iInter`,
  `PMF.measurableSet_quantileCell`, `PMF.pairwise_disjoint_quantileCell`,
  `PMF.iUnion_quantileCell`: multi-marginal quantile-interval overlap cells in `[0, 1)`.
- `TauCeti.FiniteMultiCoupling.IsMonotone`, `TauCeti.FiniteMultiCoupling.isMonotone_def`,
  `TauCeti.FiniteMultiCoupling.isMonotone_iff`: chain-supported finite multi-marginal couplings.
- `TauCeti.FiniteMultiCoupling.monotone`, `TauCeti.FiniteMultiCoupling.monotone_apply`,
  `TauCeti.FiniteMultiCoupling.monotone_toReal_apply`,
  `TauCeti.FiniteMultiCoupling.isMonotone_monotone`,
  `TauCeti.FiniteMultiCoupling.IsMonotone.eq_monotone`,
  `TauCeti.FiniteMultiCoupling.IsMonotone.eq`,
  `TauCeti.FiniteMultiCoupling.existsUnique_isMonotone`,
  `TauCeti.FiniteMultiCoupling.IsMonotone.sum_Iic_toReal_eq_inf'`: explicit quantile-overlap
  monotone coupling, uniqueness, and lower-orthant minimum formula.
- `TauCeti.FiniteMultiCoupling.IsMonotone.cost_le`,
  `TauCeti.FiniteMultiCoupling.monotone_cost_le`,
  `TauCeti.isSubmodular_iff_forall_monotone_cost_le`: submodular optimality of the monotone
  multi-marginal coupling and converse characterization of submodularity.
- `TauCeti.FiniteMultiCoupling.exists_finThree_monotone_strict_cost_lt`,
  `TauCeti.FiniteMultiCoupling.not_isSubmodular_and_exists_cost_lt_monotone_finTwo`: concrete
  three-marginal chain witness and two-marginal supermodular counterexample.

## References

* William Q. Erickson, *Expected value and a Cayley-Menger type formula for the generalized
  earth mover's distance*, arXiv:2406.07972 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

universe u v

/-! ### 1. Marginal prefix sums and quantile-interval cells -/

namespace PMF

section PrefixSums

variable {α : Type u} [Fintype α] [LinearOrder α]

/-- Strict cumulative mass `∑ b with b < a, (ν b).toReal` of a probability mass function `ν` on a
finite linear order strictly below `a`. -/
def prefixLtSum (ν : PMF α) (a : α) : ℝ :=
  ∑ b with b < a, (ν b).toReal

/-- Definitional expansion of `PMF.prefixLtSum`. -/
theorem prefixLtSum_def (ν : PMF α) (a : α) :
    ν.prefixLtSum a = ∑ b with b < a, (ν b).toReal := by
  rfl

/-- Weak cumulative mass `∑ b with b ≤ a, (ν b).toReal` of a probability mass function `ν` on a
finite linear order at or below `a`. -/
def prefixLeSum (ν : PMF α) (a : α) : ℝ :=
  ∑ b with b ≤ a, (ν b).toReal

/-- Definitional expansion of `PMF.prefixLeSum`. -/
theorem prefixLeSum_def (ν : PMF α) (a : α) :
    ν.prefixLeSum a = ∑ b with b ≤ a, (ν b).toReal := by
  rfl

/-- Strict cumulative prefix sums of a PMF are nonnegative. -/
theorem prefixLtSum_nonneg (ν : PMF α) (a : α) : 0 ≤ ν.prefixLtSum a :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Weak cumulative prefix sums of a PMF are nonnegative. -/
theorem prefixLeSum_nonneg (ν : PMF α) (a : α) : 0 ≤ ν.prefixLeSum a :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- The weak cumulative sum dominates the strict cumulative sum at the same point. -/
theorem prefixLtSum_le_prefixLeSum (ν : PMF α) (a : α) :
    ν.prefixLtSum a ≤ ν.prefixLeSum a := by
  rw [prefixLtSum_def, prefixLeSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  exact hb.le

/-- Every weak cumulative prefix sum of a PMF on a finite linear order is at most `1`. -/
theorem prefixLeSum_le_one (ν : PMF α) (a : α) : ν.prefixLeSum a ≤ 1 := by
  rw [prefixLeSum_def, ← ν.sum_toReal_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Every strict cumulative prefix sum of a PMF on a finite linear order is at most `1`. -/
theorem prefixLtSum_le_one (ν : PMF α) (a : α) : ν.prefixLtSum a ≤ 1 :=
  (ν.prefixLtSum_le_prefixLeSum a).trans (ν.prefixLeSum_le_one a)

/-- The jump `ν.prefixLeSum a - ν.prefixLtSum a` equals the point mass `(ν a).toReal`. -/
@[simp, grind =]
theorem prefixLeSum_sub_prefixLtSum (ν : PMF α) (a : α) :
    ν.prefixLeSum a - ν.prefixLtSum a = (ν a).toReal := by
  rw [prefixLeSum_def, prefixLtSum_def]
  have hfilt : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
    ext b
    simp [le_iff_eq_or_lt, eq_comm]
  have hnotmem : a ∉ Finset.univ.filter (· < a) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- Whenever `a < b`, the weak cumulative sum at `a` is at most the strict cumulative sum at `b`. -/
theorem prefixLeSum_le_prefixLtSum_of_lt {ν : PMF α} {a b : α} (hab : a < b) :
    ν.prefixLeSum a ≤ ν.prefixLtSum b := by
  rw [prefixLeSum_def, prefixLtSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact hc.trans_lt hab

/-- Weak cumulative prefix sums are monotone along `α`. -/
theorem prefixLeSum_mono (ν : PMF α) : Monotone ν.prefixLeSum := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (ν.prefixLeSum_le_prefixLtSum_of_lt hlt).trans (ν.prefixLtSum_le_prefixLeSum b)

/-- Distinct elements of `α` have disjoint half-open quantile intervals
`[ν.prefixLtSum a, ν.prefixLeSum a)`. -/
theorem disjoint_Ico_prefix_of_ne {ν : PMF α} {a b : α} (hab : a ≠ b) :
    Disjoint (Set.Ico (ν.prefixLtSum a) (ν.prefixLeSum a))
      (Set.Ico (ν.prefixLtSum b) (ν.prefixLeSum b)) := by
  rw [Set.disjoint_left]
  intro t ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · linarith [ha.2, hb.1, ν.prefixLeSum_le_prefixLtSum_of_lt hlt]
  · linarith [hb.2, ha.1, ν.prefixLeSum_le_prefixLtSum_of_lt hgt]

/-- The family of half-open quantile intervals `a ↦ [ν.prefixLtSum a, ν.prefixLeSum a)` is pairwise
disjoint. -/
theorem pairwise_disjoint_Ico_prefix (ν : PMF α) :
    Pairwise fun a b ↦
      Disjoint (Set.Ico (ν.prefixLtSum a) (ν.prefixLeSum a))
        (Set.Ico (ν.prefixLtSum b) (ν.prefixLeSum b)) :=
  fun _ _ hab ↦ disjoint_Ico_prefix_of_ne hab

/-- The half-open quantile intervals `[ν.prefixLtSum a, ν.prefixLeSum a)` partition `[0, 1)`. -/
@[simp]
theorem iUnion_Ico_prefix (ν : PMF α) :
    (⋃ a : α, Set.Ico (ν.prefixLtSum a) (ν.prefixLeSum a)) = Set.Ico (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨a, ha₁, ha₂⟩
    exact ⟨(ν.prefixLtSum_nonneg a).trans ha₁, ha₂.trans_le (ν.prefixLeSum_le_one a)⟩
  · rintro ⟨ht0, ht1⟩
    have hα : Nonempty α := ⟨ν.support_nonempty.some⟩
    let S : Finset α := Finset.univ.filter fun a ↦ t < ν.prefixLeSum a
    have hSne : S.Nonempty := by
      let amax : α := Finset.univ.max' Finset.univ_nonempty
      have hamax : ν.prefixLeSum amax = 1 := by
        rw [prefixLeSum_def]
        have hle : Finset.univ.filter (· ≤ amax) = Finset.univ := by
          ext b
          simp [amax, Finset.le_max']
        rw [hle, ν.sum_toReal_eq_one]
      refine ⟨amax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      linarith
    let a : α := S.min' hSne
    have haS : a ∈ S := Finset.min'_mem S hSne
    have hta : t < ν.prefixLeSum a := (Finset.mem_filter.mp haS).2
    refine ⟨a, ?_, hta⟩
    let L : Finset α := Finset.univ.filter (· < a)
    by_cases hL : L.Nonempty
    · let b : α := L.max' hL
      have hbL : b ∈ L := Finset.max'_mem L hL
      have hba : b < a := (Finset.mem_filter.mp hbL).2
      have hfilt : Finset.univ.filter (· < a) = Finset.univ.filter (· ≤ b) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hca ↦ Finset.le_max' L c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩),
          fun hcb ↦ hcb.trans_lt hba⟩
      have heq : ν.prefixLtSum a = ν.prefixLeSum b := by
        rw [prefixLtSum_def, prefixLeSum_def, hfilt]
      have hbnotS : b ∉ S := fun hbS ↦ not_le_of_gt hba (Finset.min'_le S b hbS)
      have hbt : ν.prefixLeSum b ≤ t := by
        simpa [S] using hbnotS
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have hz : ν.prefixLtSum a = 0 := by
        rw [prefixLtSum_def]
        change ∑ b ∈ L, (ν b).toReal = 0
        rw [hL, Finset.sum_empty]
      linarith

end PrefixSums

section QuantileCell

variable {ι : Type u} {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]

/-- The quantile-overlap cell inside `[0, 1)` associated to a multi-index `x : ∀ i, X i` and
marginals `μ : ∀ i, PMF (X i)`. Intersecting explicitly with `[0, 1)` ensures total mass `1` even
when the index type `ι` is empty. -/
def quantileCell (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) : Set ℝ :=
  Set.Ico (0 : ℝ) 1 ∩ ⋂ i : ι, Set.Ico ((μ i).prefixLtSum (x i)) ((μ i).prefixLeSum (x i))

/-- Definitional expansion of `PMF.quantileCell`. -/
theorem quantileCell_def (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    quantileCell μ x =
      Set.Ico (0 : ℝ) 1 ∩ ⋂ i : ι, Set.Ico ((μ i).prefixLtSum (x i)) ((μ i).prefixLeSum (x i)) := by
  rfl

/-- When `ι` is nonempty, `PMF.quantileCell μ x` is simply the intersection of the coordinate
quantile intervals. -/
theorem quantileCell_eq_iInter [Nonempty ι] (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    quantileCell μ x = ⋂ i : ι, Set.Ico ((μ i).prefixLtSum (x i)) ((μ i).prefixLeSum (x i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [quantileCell_def, Set.inter_eq_right]
  intro t ht
  have hi₀ := Set.mem_iInter.mp ht i₀
  exact ⟨((μ i₀).prefixLtSum_nonneg (x i₀)).trans hi₀.1,
    hi₀.2.trans_le ((μ i₀).prefixLeSum_le_one (x i₀))⟩

/-- Every quantile-overlap cell over a countable index type is measurable in `ℝ`. -/
theorem measurableSet_quantileCell [Countable ι] (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    MeasurableSet (quantileCell μ x) :=
  measurableSet_Ico.inter (MeasurableSet.iInter fun _ ↦ measurableSet_Ico)

/-- Distinct multi-indices have disjoint quantile-overlap cells. -/
theorem pairwise_disjoint_quantileCell (μ : ∀ i, PMF (X i)) :
    Pairwise fun x y ↦ Disjoint (quantileCell μ x) (quantileCell μ y) := by
  intro x y hxy
  have hex : ∃ i, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ((μ i).disjoint_Ico_prefix_of_ne hi).mono ?_ ?_
  · intro t ht
    exact Set.mem_iInter.mp ht.2 i
  · intro t ht
    exact Set.mem_iInter.mp ht.2 i

/-- The quantile-overlap cells `PMF.quantileCell μ x` over all `x : ∀ i, X i` cover `[0, 1)`. -/
@[simp]
theorem iUnion_quantileCell (μ : ∀ i, PMF (X i)) :
    (⋃ x : ∀ i, X i, quantileCell μ x) = Set.Ico (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_iUnion, quantileCell_def, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨_, ht, _⟩
    exact ht
  · intro ht
    have hall : ∀ i : ι, ∃ a : X i, t ∈ Set.Ico ((μ i).prefixLtSum a) ((μ i).prefixLeSum a) := by
      intro i
      have hmem : t ∈ ⋃ a : X i, Set.Ico ((μ i).prefixLtSum a) ((μ i).prefixLeSum a) := by
        rwa [iUnion_Ico_prefix]
      exact Set.mem_iUnion.mp hmem
    choose x hx using hall
    exact ⟨x, ht, hx⟩

private theorem volume_quantileCell_ne_top (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    volume (quantileCell μ x) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_left : quantileCell μ x ⊆ _))
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

attribute [local instance] Classical.decEq in
private theorem biUnion_filter_eval_quantileCell [Fintype ι] (μ : ∀ i, PMF (X i))
    (i : ι) (a : X i) :
    (⋃ x ∈ Finset.univ.filter (fun x : ∀ j, X j ↦ Function.eval i x = a), quantileCell μ x) =
      Set.Ico ((μ i).prefixLtSum a) ((μ i).prefixLeSum a) := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Function.eval]
  constructor
  · rintro ⟨x, rfl, ht⟩
    exact Set.mem_iInter.mp ht.2 i
  · intro hta
    have ht01 : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨((μ i).prefixLtSum_nonneg a).trans hta.1, hta.2.trans_le ((μ i).prefixLeSum_le_one a)⟩
    have hmem : t ∈ ⋃ x : ∀ j, X j, quantileCell μ x := by
      rwa [iUnion_quantileCell]
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hmem
    have hxi : x i = a := by
      by_contra hne
      exact Set.disjoint_left.mp ((μ i).disjoint_Ico_prefix_of_ne hne)
        (Set.mem_iInter.mp hx.2 i) hta
    exact ⟨x, hxi, hx⟩

end QuantileCell

end PMF

/-! ### 2. Monotone multi-marginal couplings, quantile plan, and uniqueness -/

namespace TauCeti
namespace FiniteMultiCoupling

section Preorder

variable {ι : Type u} {X : ι → Type v} [∀ i, Preorder (X i)] {μ : ∀ i, PMF (X i)}

/-- A finite multi-marginal coupling is **monotone** (comonotone) when its support is a chain in
the coordinatewise product preorder on `∀ i, X i`. -/
def IsMonotone (π : FiniteMultiCoupling μ) : Prop :=
  IsChain (· ≤ ·) {x : ∀ i, X i | π.val x ≠ 0}

/-- Definitional expansion of `TauCeti.FiniteMultiCoupling.IsMonotone`. -/
theorem isMonotone_def (π : FiniteMultiCoupling μ) :
    π.IsMonotone = IsChain (· ≤ ·) {x : ∀ i, X i | π.val x ≠ 0} := by
  rfl

/-- Chain-support characterization of `TauCeti.FiniteMultiCoupling.IsMonotone`. -/
@[simp, grind =]
theorem isMonotone_iff (π : FiniteMultiCoupling μ) :
    π.IsMonotone ↔ IsChain (· ≤ ·) {x : ∀ i, X i | π.val x ≠ 0} := by
  exact Iff.rfl

end Preorder

section LinearOrder

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]
  {μ : ∀ i, PMF (X i)}

attribute [local instance] Classical.decEq

private theorem sum_volume_quantileCell_eq_one (μ : ∀ i, PMF (X i)) :
    (∑ x : ∀ i, X i, volume (PMF.quantileCell μ x)) = 1 := by
  have hdisj : ((Finset.univ : Finset (∀ i, X i)) : Set (∀ i, X i)).PairwiseDisjoint
      (PMF.quantileCell μ) :=
    fun _ _ _ _ hne ↦ PMF.pairwise_disjoint_quantileCell μ hne
  rw [← measure_biUnion_finset hdisj (fun x _ ↦ PMF.measurableSet_quantileCell μ x)]
  simp [Real.volume_Ico]

/-- Explicit quantile-interval overlap multi-marginal coupling of `μ : ∀ i, PMF (X i)`, assigning
to each configuration `x : ∀ i, X i` the Lebesgue measure of `PMF.quantileCell μ x`. -/
def monotone (μ : ∀ i, PMF (X i)) : FiniteMultiCoupling μ := by
  refine ⟨PMF.ofFintype (fun x ↦ volume (PMF.quantileCell μ x))
    (sum_volume_quantileCell_eq_one μ), fun i ↦ ?_⟩
  ext a
  rw [PMF.map_ofFintype, PMF.ofFintype_apply]
  have hdisj :
      ((Finset.univ.filter (fun x : ∀ j, X j ↦ Function.eval i x = a) : Finset (∀ j, X j)) :
        Set (∀ j, X j)).PairwiseDisjoint (PMF.quantileCell μ) :=
    fun _ _ _ _ hne ↦ PMF.pairwise_disjoint_quantileCell μ hne
  rw [← measure_biUnion_finset hdisj (fun x _ ↦ PMF.measurableSet_quantileCell μ x),
    PMF.biUnion_filter_eval_quantileCell μ i a, Real.volume_Ico, PMF.prefixLeSum_sub_prefixLtSum,
    ENNReal.ofReal_toReal ((μ i).apply_ne_top a)]

/-- Evaluation of `TauCeti.FiniteMultiCoupling.monotone` in `ℝ≥0∞`. -/
theorem monotone_apply (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    (monotone μ).val x = volume (PMF.quantileCell μ x) := by
  simp [monotone]

/-- Real point-mass evaluation of `TauCeti.FiniteMultiCoupling.monotone`: the probability of `x`
is the real Lebesgue measure of its quantile-overlap cell. -/
@[simp, grind =]
theorem monotone_toReal_apply (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    ((monotone μ).val x).toReal = volume.real (PMF.quantileCell μ x) := by
  rw [monotone_apply, Measure.real]

/-- The quantile-overlap multi-marginal coupling `TauCeti.FiniteMultiCoupling.monotone μ` is
monotone. -/
theorem isMonotone_monotone (μ : ∀ i, PMF (X i)) : (monotone μ).IsMonotone := by
  rw [isMonotone_iff]
  intro x hx y hy _
  change (monotone μ).val x ≠ 0 at hx
  change (monotone μ).val y ≠ 0 at hy
  rw [monotone_apply] at hx hy
  obtain ⟨tx, htx⟩ := nonempty_of_measure_ne_zero hx
  obtain ⟨ty, hty⟩ := nonempty_of_measure_ne_zero hy
  rcases le_total tx ty with hle | hle
  · refine Or.inl fun i ↦ ?_
    by_contra hlt
    replace hlt : y i < x i := lt_of_not_ge hlt
    have hxi := Set.mem_iInter.mp htx.2 i
    have hyi := Set.mem_iInter.mp hty.2 i
    linarith [(μ i).prefixLeSum_le_prefixLtSum_of_lt hlt, hxi.1, hyi.2]
  · refine Or.inr fun i ↦ ?_
    by_contra hlt
    replace hlt : x i < y i := lt_of_not_ge hlt
    have hxi := Set.mem_iInter.mp htx.2 i
    have hyi := Set.mem_iInter.mp hty.2 i
    linarith [(μ i).prefixLeSum_le_prefixLtSum_of_lt hlt, hyi.1, hxi.2]

omit [∀ i, LinearOrder (X i)] in
private theorem sum_filter_eval_toReal (π : FiniteMultiCoupling μ) (i : ι) (a : X i) :
    (∑ z with z i = a, (π.val z).toReal) = ((μ i) a).toReal := by
  have h := congrArg (fun ν : PMF (X i) ↦ (ν a).toReal) (π.map_eval i)
  rw [PMF.map_apply, tsum_fintype] at h
  rw [← h, ENNReal.toReal_sum fun z _ ↦ by
    by_cases hz : a = z i <;> simp [hz, π.val.apply_ne_top z]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [Function.eval, apply_ite ENNReal.toReal, eq_comm]

private theorem sum_filter_eval_lt_toReal (π : FiniteMultiCoupling μ) (i : ι) (a : X i) :
    (∑ z with z i < a, (π.val z).toReal) = (μ i).prefixLtSum a := by
  rw [PMF.prefixLtSum_def]
  simp_rw [← sum_filter_eval_toReal π i]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.symm.trans hz₂)

private theorem sum_filter_eval_le_toReal (π : FiniteMultiCoupling μ) (i : ι) (a : X i) :
    (∑ z with z i ≤ a, (π.val z).toReal) = (μ i).prefixLeSum a := by
  rw [PMF.prefixLeSum_def]
  simp_rw [← sum_filter_eval_toReal π i]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    exact hne (hz₁.symm.trans hz₂)

/-- Every monotone multi-marginal coupling with marginals `μ` coincides with
`TauCeti.FiniteMultiCoupling.monotone μ`. -/
theorem IsMonotone.eq_monotone {π : FiniteMultiCoupling μ} (hπ : π.IsMonotone) :
    π = monotone μ := by
  classical
  have hle : ∀ x : ∀ i, X i, (π.val x).toReal ≤ ((monotone μ).val x).toReal := by
    intro x
    by_cases hx : π.val x = 0
    · simp [hx, measureReal_nonneg]
    let L : ℝ := ∑ z with z < x, (π.val z).toReal
    let R : ℝ := ∑ z with z ≤ x, (π.val z).toReal
    have hfilt : Finset.univ.filter (· ≤ x) = insert x (Finset.univ.filter (· < x)) := by
      ext z
      simp [le_iff_eq_or_lt, eq_comm]
    have hnotmem : x ∉ Finset.univ.filter (· < x) := by simp
    have hRL : R - L = (π.val x).toReal := by
      dsimp only [R, L]
      rw [hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hLR : L ≤ R := by linarith [ENNReal.toReal_nonneg (a := π.val x)]
    have hR1 : R ≤ 1 := by
      dsimp only [R]
      rw [← π.val.sum_toReal_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hsub : Set.Ico L R ⊆ PMF.quantileCell μ x := by
      intro t ht
      rw [PMF.quantileCell_def]
      refine ⟨⟨hL0.trans ht.1, ht.2.trans_le hR1⟩, Set.mem_iInter.mpr fun i ↦ ⟨?_, ?_⟩⟩
      · have hiL : (μ i).prefixLtSum (x i) ≤ L := by
          rw [← sum_filter_eval_lt_toReal π i (x i)]
          dsimp only [L]
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hzi : z i < x i
          · by_cases hz0 : π.val z = 0
            · simp [hzi, hz0]
            · have hzlt : z < x := by
                have hnotxz : ¬ x ≤ z := fun hxz ↦ not_le_of_gt hzi (hxz i)
                have hne : z ≠ x := fun hzx ↦ hnotxz hzx.symm.le
                rcases hπ hz0 hx hne with hzx | hxz
                · exact lt_of_le_of_ne hzx hne
                · exact (hnotxz hxz).elim
              simp [hzi, hzlt]
          · by_cases hzx : z < x <;> simp [hzi, hzx, ENNReal.toReal_nonneg]
        exact hiL.trans ht.1
      · have hRi : R ≤ (μ i).prefixLeSum (x i) := by
          rw [← sum_filter_eval_le_toReal π i (x i)]
          dsimp only [R]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_)
            fun _ _ _ ↦ ENNReal.toReal_nonneg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hz i
        exact ht.2.trans_le hRi
    have hvol : volume.real (Set.Ico L R) ≤ volume.real (PMF.quantileCell μ x) :=
      measureReal_mono hsub (PMF.volume_quantileCell_ne_top μ x)
    rw [monotone_toReal_apply]
    have hIco : volume.real (Set.Ico L R) = (π.val x).toReal := by
      rw [Measure.real, Real.volume_Ico, ← hRL, ENNReal.toReal_ofReal (by linarith)]
    rwa [← hIco]
  have hsum :
      ∑ x : ∀ i, X i, (((monotone μ).val x).toReal - (π.val x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
  have heq_real : ∀ x : ∀ i, X i, (π.val x).toReal = ((monotone μ).val x).toReal := by
    intro x
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sub_nonneg.mpr (hle z)).mp
      hsum x (Finset.mem_univ x)
    linarith
  ext x
  have h := congrArg ENNReal.ofReal (heq_real x)
  rwa [ENNReal.ofReal_toReal (π.val.apply_ne_top x),
    ENNReal.ofReal_toReal ((monotone μ).val.apply_ne_top x)] at h

/-- **Lower-orthant prefix formula**: for a nonempty index family, the cumulative mass of a
monotone multi-marginal coupling on `{z | z ≤ x}` equals the minimum of the coordinate marginal
prefix sums `(μ i).prefixLeSum (x i)`. -/
theorem IsMonotone.sum_Iic_toReal_eq_inf' [Nonempty ι] {π : FiniteMultiCoupling μ}
    (hπ : π.IsMonotone) (x : ∀ i, X i) :
    (∑ z with z ≤ x, (π.val z).toReal) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ (μ i).prefixLeSum (x i) := by
  rw [hπ.eq_monotone]
  let M : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (μ i).prefixLeSum (x i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM0 : 0 ≤ M :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (μ i).prefixLeSum_nonneg (x i)
  have hM1 : M ≤ 1 :=
    (Finset.inf'_le (fun i ↦ (μ i).prefixLeSum (x i)) (Finset.mem_univ i₀)).trans
      ((μ i₀).prefixLeSum_le_one (x i₀))
  have hbiUnion :
      (⋃ z ∈ Finset.univ.filter (· ≤ x), PMF.quantileCell μ z) = Set.Ico 0 M := by
    ext t
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
    constructor
    · rintro ⟨z, hzx, ht⟩
      refine ⟨ht.1.1, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_⟩
      exact (Set.mem_iInter.mp ht.2 i).2.trans_le ((μ i).prefixLeSum_mono (hzx i))
    · rintro ⟨ht0, htM⟩
      have ht01 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht0, htM.trans_le hM1⟩
      have hmem : t ∈ ⋃ z : ∀ i, X i, PMF.quantileCell μ z := by
        rwa [PMF.iUnion_quantileCell]
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hmem
      refine ⟨z, fun i ↦ ?_, hz⟩
      by_contra hlt
      replace hlt : x i < z i := lt_of_not_ge hlt
      have hti : t < (μ i).prefixLeSum (x i) :=
        htM.trans_le (Finset.inf'_le (fun j ↦ (μ j).prefixLeSum (x j)) (Finset.mem_univ i))
      have hzi : (μ i).prefixLtSum (z i) ≤ t := (Set.mem_iInter.mp hz.2 i).1
      linarith [(μ i).prefixLeSum_le_prefixLtSum_of_lt hlt]
  have hdisj :
      ((Finset.univ.filter (· ≤ x) : Finset (∀ i, X i)) : Set (∀ i, X i)).PairwiseDisjoint
        (PMF.quantileCell μ) :=
    fun _ _ _ _ hne ↦ PMF.pairwise_disjoint_quantileCell μ hne
  simp_rw [monotone_toReal_apply, Measure.real]
  rw [← ENNReal.toReal_sum fun z _ ↦ PMF.volume_quantileCell_ne_top μ z,
    ← measure_biUnion_finset hdisj (fun z _ ↦ PMF.measurableSet_quantileCell μ z),
    hbiUnion, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hM0]

end LinearOrder

section FiniteUniqueness

variable {ι : Type u} {X : ι → Type v} [Finite ι] [∀ i, Finite (X i)] [∀ i, LinearOrder (X i)]
  {μ : ∀ i, PMF (X i)}

/-- Any two monotone multi-marginal couplings on finite linear orders with the same marginals are
equal. -/
theorem IsMonotone.eq {π σ : FiniteMultiCoupling μ} (hπ : π.IsMonotone) (hσ : σ.IsMonotone) :
    π = σ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  exact hπ.eq_monotone.trans hσ.eq_monotone.symm

/-- Every finite family of PMFs on finite linear orders admits a unique monotone multi-marginal
coupling. -/
theorem existsUnique_isMonotone (μ : ∀ i, PMF (X i)) :
    ∃! π : FiniteMultiCoupling μ, π.IsMonotone := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  exact ⟨monotone μ, isMonotone_monotone μ, fun _ hπ ↦ hπ.eq_monotone⟩

end FiniteUniqueness

/-! ### 3. Bein--Brucker--Park--Pathak submodular optimality -/

section SubmodularOptimality

private def coordRank {α : Type v} [Fintype α] [LinearOrder α] (a : α) : ℝ :=
  ((Finset.univ.filter (· < a)).card : ℝ)

private theorem coordRank_strictMono {α : Type v} [Fintype α] [LinearOrder α] :
    StrictMono (coordRank (α := α)) := by
  intro a b hab
  unfold coordRank
  exact Nat.cast_lt.mpr <| Finset.card_lt_card <|
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc.trans hab,
      fun heq ↦ by
        have ha : a ∈ Finset.univ.filter (· < b) := by simp [hab]
        rw [← heq] at ha
        simp at ha⟩

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]

attribute [local instance] Classical.decEq

private structure IsMultiRealPlan (μ : ∀ i, PMF (X i)) (w : (∀ i, X i) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  sum_eq_one : ∑ x, w x = 1
  marginal : ∀ i a, (∑ x with x i = a, w x) = ((μ i) a).toReal

private def couplingOfIsMultiRealPlan {μ : ∀ i, PMF (X i)} {w : (∀ i, X i) → ℝ}
    (hw : IsMultiRealPlan μ w) : FiniteMultiCoupling μ := by
  refine ⟨PMF.ofFintype (fun x ↦ ENNReal.ofReal (w x)) ?_, fun i ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw.nonneg x, hw.sum_eq_one, ENNReal.ofReal_one]
  · ext a
    rw [PMF.map_ofFintype, PMF.ofFintype_apply]
    change (∑ x with x i = a, ENNReal.ofReal (w x)) = (μ i) a
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hw.nonneg x,
      hw.marginal i a, ENNReal.ofReal_toReal ((μ i).apply_ne_top a)]

private theorem totalRank_sup_add_inf (x y : ∀ i, X i) :
    (∑ i, coordRank ((x ⊔ y) i)) + (∑ i, coordRank ((x ⊓ y) i)) =
      (∑ i, coordRank (x i)) + ∑ i, coordRank (y i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (x i) (y i) with hxy | hyx
  · simp [Pi.sup_apply, Pi.inf_apply, hxy, add_comm]
  · simp [Pi.sup_apply, Pi.inf_apply, hyx]

private theorem totalRank_lt_sup_of_not_le {x y : ∀ i, X i} (hnot : ¬ y ≤ x) :
    (∑ i, coordRank (x i)) < ∑ i, coordRank ((x ⊔ y) i) := by
  have hex : ∃ i, x i < y i := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ coordRank_strictMono.monotone (le_sup_left (a := x i)))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact coordRank_strictMono (hi₀.trans_le (le_sup_right (a := x i₀)))

private def uncrossStep (w : (∀ i, X i) → ℝ) (x y : ∀ i, X i) (δ : ℝ) (z : ∀ i, X i) : ℝ :=
  w z + δ * ((if z = x ⊔ y then 1 else 0) + (if z = x ⊓ y then 1 else 0) -
    (if z = x then 1 else 0) - (if z = y then 1 else 0))

private theorem sum_mul_uncrossStep (f w : (∀ i, X i) → ℝ) (x y : ∀ i, X i) (δ : ℝ) :
    (∑ z, f z * uncrossStep w x y δ z) =
      (∑ z, f z * w z) + δ * (f (x ⊔ y) + f (x ⊓ y) - f x - f y) := by
  have hpoint : ∀ z,
      f z * uncrossStep w x y δ z =
        f z * w z + δ * (if z = x ⊔ y then f z else 0) +
          δ * (if z = x ⊓ y then f z else 0) -
          δ * (if z = x then f z else 0) -
          δ * (if z = y then f z else 0) := by
    intro z
    unfold uncrossStep
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Bein--Brucker--Park--Pathak submodular optimality**: any monotone finite multi-marginal
coupling minimizes `σ ↦ σ.cost c` for every submodular cost `c : (∀ i, X i) → ℝ`. -/
theorem IsMonotone.cost_le {μ : ∀ i, PMF (X i)} {π : FiniteMultiCoupling μ} (hπ : π.IsMonotone)
    {c : (∀ i, X i) → ℝ} (hc : IsSubmodular c) (σ : FiniteMultiCoupling μ) :
    π.cost c ≤ σ.cost c := by
  let K₀ : Set ((∀ i, X i) → ℝ) := {w | IsMultiRealPlan μ w}
  have hK₀_compact : IsCompact K₀ := by
    have heq : K₀ =
        {w | ∀ x, 0 ≤ w x} ∩
          ({w | ∑ x, w x = 1} ∩
            {w | ∀ i a, (∑ x with x i = a, w x) = ((μ i) a).toReal}) := by
      ext w
      exact ⟨fun hw ↦ ⟨hw.nonneg, hw.sum_eq_one, hw.marginal⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hnonneg : IsClosed {w : (∀ i, X i) → ℝ | ∀ x, 0 ≤ w x} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    have hsum : IsClosed {w : (∀ i, X i) → ℝ | ∑ x, w x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const
    have hmarg : IsClosed {w : (∀ i, X i) → ℝ |
        ∀ i a, (∑ x with x i = a, w x) = ((μ i) a).toReal} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun a ↦
        isClosed_eq (continuous_finsetSum _ fun x _ ↦ continuous_apply x) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (heq ▸ hnonneg.inter (hsum.inter hmarg)) ?_
    intro w hw x _
    exact ⟨hw.nonneg x,
      (Finset.single_le_sum (fun z _ ↦ hw.nonneg z) (Finset.mem_univ x)).trans hw.sum_eq_one.le⟩
  have hmem_plan : ∀ τ : FiniteMultiCoupling μ, (fun x ↦ (τ.val x).toReal) ∈ K₀ :=
    fun τ ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one τ.val, sum_filter_eval_toReal τ⟩
  let C : ((∀ i, X i) → ℝ) → ℝ := fun w ↦ ∑ x, c x * w x
  let S : (∀ i, X i) → ℝ := fun x ↦ ∑ i, coordRank (x i)
  let q : (∀ i, X i) → ℝ := fun x ↦ -(S x) ^ 2
  let J : ((∀ i, X i) → ℝ) → ℝ := fun w ↦ ∑ x, q x * w x
  have hC : Continuous C :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hJ : Continuous J :=
    continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
  obtain ⟨w₀, hw₀, hw₀_min⟩ :=
    hK₀_compact.exists_isMinOn ⟨_, hmem_plan (monotone μ)⟩ hC.continuousOn
  let K₁ : Set ((∀ i, X i) → ℝ) := K₀ ∩ {w | C w = C w₀}
  have hK₁_compact : IsCompact K₁ :=
    hK₀_compact.inter_right (isClosed_eq hC continuous_const)
  obtain ⟨w, hw, hw_min⟩ := hK₁_compact.exists_isMinOn ⟨w₀, hw₀, rfl⟩ hJ.continuousOn
  have hw_plan : IsMultiRealPlan μ w := hw.1
  have hw_C : C w = C w₀ := hw.2
  have hw_toReal : ∀ z, ((couplingOfIsMultiRealPlan hw_plan).val z).toReal = w z := by
    intro z
    simp [couplingOfIsMultiRealPlan, ENNReal.toReal_ofReal (hw_plan.nonneg z)]
  have hw_mon : (couplingOfIsMultiRealPlan hw_plan).IsMonotone := by
    rw [isMonotone_iff]
    intro x hx y hy _
    by_contra hinc
    push Not at hinc
    obtain ⟨hnxy, hnyx⟩ := hinc
    have hwx : 0 < w x := by
      have hne : w x ≠ 0 := by
        rw [← hw_toReal x]
        intro hz
        exact hx ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right
          ((couplingOfIsMultiRealPlan hw_plan).val.apply_ne_top x))
      exact lt_of_le_of_ne (hw_plan.nonneg x) (Ne.symm hne)
    have hwy : 0 < w y := by
      have hne : w y ≠ 0 := by
        rw [← hw_toReal y]
        intro hz
        exact hy ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right
          ((couplingOfIsMultiRealPlan hw_plan).val.apply_ne_top y))
      exact lt_of_le_of_ne (hw_plan.nonneg y) (Ne.symm hne)
    let δ : ℝ := min (w x) (w y)
    have hδ : 0 < δ := lt_min hwx hwy
    let w' : (∀ i, X i) → ℝ := uncrossStep w x y δ
    have hne_xy : x ≠ y := fun h ↦ hnxy h.le
    have hsup_ne_x : x ⊔ y ≠ x := fun h ↦ hnyx (le_sup_right.trans h.le)
    have hsup_ne_y : x ⊔ y ≠ y := fun h ↦ hnxy (le_sup_left.trans h.le)
    have hinf_ne_x : x ⊓ y ≠ x := fun h ↦ hnxy (h.symm.le.trans inf_le_right)
    have hinf_ne_y : x ⊓ y ≠ y := fun h ↦ hnyx (h.symm.le.trans inf_le_left)
    have hw'_nonneg : ∀ z, 0 ≤ w' z := by
      intro z
      dsimp only [w', uncrossStep]
      by_cases hzx : z = x
      · subst z
        simp [hne_xy, hsup_ne_x.symm, hinf_ne_x.symm, δ]
      · by_cases hzy : z = y
        · subst z
          simp [hne_xy.symm, hsup_ne_y.symm, hinf_ne_y.symm, δ]
        · have hpos :
              0 ≤ (if z = x ⊔ y then (1 : ℝ) else 0) + (if z = x ⊓ y then 1 else 0) := by
            split_ifs <;> norm_num
          simp only [hzx, hzy, ↓reduceIte, sub_zero]
          exact add_nonneg (hw_plan.nonneg z) (mul_nonneg hδ.le hpos)
    have hw'_sum : ∑ z, w' z = 1 := by
      have h1 := sum_mul_uncrossStep (fun _ ↦ (1 : ℝ)) w x y δ
      simp only [one_mul, hw_plan.sum_eq_one] at h1
      linarith
    have hw'_marg : ∀ i a, (∑ z with z i = a, w' z) = ((μ i) a).toReal := by
      intro i a
      let ind : (∀ j, X j) → ℝ := fun z ↦ if z i = a then 1 else 0
      have h1 := sum_mul_uncrossStep ind w x y δ
      have hbal : ind (x ⊔ y) + ind (x ⊓ y) - ind x - ind y = 0 := by
        dsimp only [ind]
        rcases le_total (x i) (y i) with hle | hle
        · simp [Pi.sup_apply, Pi.inf_apply, hle]
        · simp [Pi.sup_apply, Pi.inf_apply, hle]
      rw [hbal, mul_zero, add_zero] at h1
      simp only [ind, ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at h1
      exact h1.trans (hw_plan.marginal i a)
    have hw'_K₀ : w' ∈ K₀ := ⟨hw'_nonneg, hw'_sum, hw'_marg⟩
    have hw'_C : C w' = C w₀ := by
      have hCle : C w' ≤ C w := by
        dsimp only [C, w']
        rw [sum_mul_uncrossStep]
        have hsub : c (x ⊔ y) + c (x ⊓ y) - c x - c y ≤ 0 := by linarith [hc.apply x y]
        nlinarith [hδ.le]
      exact le_antisymm (hCle.trans_eq hw_C) (isMinOn_iff.mp hw₀_min w' hw'_K₀)
    have hw'_K₁ : w' ∈ K₁ := ⟨hw'_K₀, hw'_C⟩
    have hJmin : J w ≤ J w' := isMinOn_iff.mp hw_min w' hw'_K₁
    have hJstep :
        J w' = J w + δ * (-2 * (S (x ⊔ y) - S x) * (S (x ⊔ y) - S y)) := by
      dsimp only [J, w', q]
      rw [sum_mul_uncrossStep]
      have hmod : S (x ⊓ y) = S x + S y - S (x ⊔ y) := by
        dsimp only [S]
        linarith [totalRank_sup_add_inf x y]
      rw [hmod]
      ring
    have hdx : 0 < S (x ⊔ y) - S x := sub_pos.mpr (totalRank_lt_sup_of_not_le hnyx)
    have hdy : 0 < S (x ⊔ y) - S y := by
      dsimp only [S]
      have hlt := totalRank_lt_sup_of_not_le hnxy
      rw [sup_comm] at hlt
      exact sub_pos.mpr hlt
    have hprod : 0 < δ * ((S (x ⊔ y) - S x) * (S (x ⊔ y) - S y)) :=
      mul_pos hδ (mul_pos hdx hdy)
    linarith
  have heq : π = couplingOfIsMultiRealPlan hw_plan := hπ.eq hw_mon
  rw [heq, cost_def, cost_def]
  simp_rw [hw_toReal]
  exact hw_C.trans_le (isMinOn_iff.mp hw₀_min _ (hmem_plan σ))

/-- The quantile-overlap coupling `TauCeti.FiniteMultiCoupling.monotone μ` minimizes every
submodular cost across all finite multi-marginal couplings of `μ`. -/
theorem monotone_cost_le (μ : ∀ i, PMF (X i)) {c : (∀ i, X i) → ℝ} (hc : IsSubmodular c)
    (σ : FiniteMultiCoupling μ) :
    (monotone μ).cost c ≤ σ.cost c :=
  (isMonotone_monotone μ).cost_le hc σ

end SubmodularOptimality

end FiniteMultiCoupling

section SubmodularCharacterization

private def twoPointPMF {α : Type*} [Fintype α] [DecidableEq α] (x y : α) : PMF α :=
  PMF.ofFintype
    (fun z ↦ ENNReal.ofReal ((if z = x then (1 / 2 : ℝ) else 0) +
      (if z = y then (1 / 2 : ℝ) else 0)))
    (by
      have hnonneg : ∀ z : α,
          0 ≤ (if z = x then (1 / 2 : ℝ) else 0) + (if z = y then (1 / 2 : ℝ) else 0) := by
        intro z
        split_ifs <;> norm_num
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hnonneg z]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num)

private theorem twoPointPMF_toReal {α : Type*} [Fintype α] [DecidableEq α] (x y z : α) :
    (twoPointPMF x y z).toReal =
      (if z = x then (1 / 2 : ℝ) else 0) + (if z = y then (1 / 2 : ℝ) else 0) := by
  have hnonneg :
      0 ≤ (if z = x then (1 / 2 : ℝ) else 0) + (if z = y then (1 / 2 : ℝ) else 0) := by
    split_ifs <;> norm_num
  rw [twoPointPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnonneg]

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]

attribute [local instance] Classical.decEq

/-- **Submodular optimality characterization**: a cost `c : (∀ i, X i) → ℝ` on a finite product of
finite linear orders is submodular if and only if for every marginal tuple `μ : ∀ i, PMF (X i)` and
every coupling `σ : FiniteMultiCoupling μ`, the monotone coupling
`FiniteMultiCoupling.monotone μ` has cost at most `σ.cost c`. -/
theorem isSubmodular_iff_forall_monotone_cost_le {c : (∀ i, X i) → ℝ} :
    IsSubmodular c ↔
      ∀ (μ : ∀ i, PMF (X i)) (σ : FiniteMultiCoupling μ),
        (FiniteMultiCoupling.monotone μ).cost c ≤ σ.cost c := by
  constructor
  · exact fun hc μ σ ↦ FiniteMultiCoupling.monotone_cost_le μ hc σ
  · intro h
    rw [isSubmodular_def]
    intro x y
    let pxy : PMF (∀ i, X i) := twoPointPMF x y
    let μ : ∀ i, PMF (X i) := fun i ↦ pxy.map (Function.eval i)
    let σ : FiniteMultiCoupling μ := ⟨pxy, fun _ ↦ rfl⟩
    have hsum_pair : ∀ (u v : ∀ j, X j) (i : ι) (a : X i),
        (((twoPointPMF u v).map (Function.eval i)) a).toReal =
          (if u i = a then (1 / 2 : ℝ) else 0) + (if v i = a then (1 / 2 : ℝ) else 0) := by
      intro u v i a
      rw [twoPointPMF, PMF.map_ofFintype, PMF.ofFintype_apply]
      rw [ENNReal.toReal_sum fun z _ ↦ ENNReal.ofReal_ne_top]
      have hterm : ∀ z : ∀ j, X j,
          (ENNReal.ofReal ((if z = u then (1 / 2 : ℝ) else 0) +
            (if z = v then (1 / 2 : ℝ) else 0))).toReal =
            (if z = u then (1 / 2 : ℝ) else 0) + (if z = v then (1 / 2 : ℝ) else 0) := by
        intro z
        exact ENNReal.toReal_ofReal (by split_ifs <;> norm_num)
      simp_rw [hterm, Finset.sum_filter]
      have hsplit : ∀ z : ∀ j, X j,
          (if Function.eval i z = a then
            (if z = u then (1 / 2 : ℝ) else 0) + (if z = v then (1 / 2 : ℝ) else 0)
          else 0) =
            (if z = u then if u i = a then (1 / 2 : ℝ) else 0 else 0) +
              (if z = v then if v i = a then (1 / 2 : ℝ) else 0 else 0) := by
        intro z
        by_cases hzu : z = u <;> by_cases hzv : z = v
        · subst hzu; subst hzv
          simp only [↓reduceIte, Function.eval]
          split_ifs <;> ring
        · subst hzu; simp [hzv, Function.eval]
        · subst hzv; simp [hzu, Function.eval]
        · simp [hzu, hzv]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let τ : FiniteMultiCoupling μ := ⟨twoPointPMF (x ⊓ y) (x ⊔ y), fun i ↦ by
      ext a
      rw [← ENNReal.toReal_eq_toReal_iff'
        (((twoPointPMF _ _).map (Function.eval i)).apply_ne_top a)
        ((μ i).apply_ne_top a)]
      dsimp only [μ, pxy]
      rw [hsum_pair, hsum_pair]
      rcases le_total (x i) (y i) with hle | hle
      · simp [Pi.inf_apply, Pi.sup_apply, hle]
      · simp [Pi.inf_apply, Pi.sup_apply, hle, add_comm]⟩
    have hτ_mon : τ.IsMonotone := by
      rw [FiniteMultiCoupling.isMonotone_iff]
      intro z₁ hz₁ z₂ hz₂ _
      have hmem : ∀ z, τ.val z ≠ 0 → z = x ⊓ y ∨ z = x ⊔ y := by
        intro z hz
        by_contra hnot
        push Not at hnot
        have h0 : (τ.val z).toReal = 0 := by
          dsimp only [τ]
          rw [twoPointPMF_toReal]
          simp [hnot.1, hnot.2]
        exact hz ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (τ.val.apply_ne_top z))
      rcases hmem z₁ hz₁ with rfl | rfl <;> rcases hmem z₂ hz₂ with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl inf_le_sup
      · exact Or.inr inf_le_sup
      · exact Or.inl le_rfl
    have hcost_eq : ∀ u v : ∀ j, X j,
        ∑ z, c z * (twoPointPMF u v z).toReal = (1 / 2 : ℝ) * (c u + c v) := by
      intro u v
      simp_rw [twoPointPMF_toReal, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hineq := h μ σ
    rw [← hτ_mon.eq_monotone, FiniteMultiCoupling.cost_def, FiniteMultiCoupling.cost_def] at hineq
    dsimp only [τ, σ, pxy] at hineq
    rw [hcost_eq, hcost_eq] at hineq
    linarith

end SubmodularCharacterization

/-! ### 4. Concrete witnesses and sharpness counterexample -/

namespace FiniteMultiCoupling

private def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun a : Fin 2 ↦ if a = 0 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private theorem bernoulliPMF_toReal_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 0).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

private theorem bernoulliPMF_toReal_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 1).toReal = 1 - p := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [bernoulliPMF, h10, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private theorem sum_finThree_finTwo (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ x : Fin 3 → Fin 2, f x) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
        f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun ⟨a, b, d⟩ ↦ ![a, b, d]
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨a, b, d⟩ ↦ by simp
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem isSubmodular_neg_sq_sum_finThree :
    IsSubmodular (fun x : Fin 3 → Fin 2 ↦ -(((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) : ℝ) ^ 2)) := by
  let S : (Fin 3 → Fin 2) → ℝ := fun x ↦ ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) : ℝ)
  rw [isSubmodular_def]
  intro x y
  have hcoord : ∀ i : Fin 3,
      (((x i ⊔ y i : Fin 2) : ℕ) : ℝ) + (((x i ⊓ y i : Fin 2) : ℕ) : ℝ) =
        ((x i : ℕ) : ℝ) + ((y i : ℕ) : ℝ) ∧
      (((x i : ℕ) : ℝ) ≤ (((x i ⊔ y i : Fin 2) : ℕ) : ℝ) ∧
        ((y i : ℕ) : ℝ) ≤ (((x i ⊔ y i : Fin 2) : ℕ) : ℝ)) := by
    intro i
    rcases le_total (x i) (y i) with hle | hle
    · simp [hle, add_comm]
    · simp [hle]
  have hmod : S (x ⊔ y) + S (x ⊓ y) = S x + S y := by
    dsimp only [S, Pi.sup_apply, Pi.inf_apply]
    linarith [(hcoord 0).1, (hcoord 1).1, (hcoord 2).1]
  have hxle : S x ≤ S (x ⊔ y) := by
    dsimp only [S, Pi.sup_apply]
    linarith [(hcoord 0).2.1, (hcoord 1).2.1, (hcoord 2).2.1]
  have hyle : S y ≤ S (x ⊔ y) := by
    dsimp only [S, Pi.sup_apply]
    linarith [(hcoord 0).2.2, (hcoord 1).2.2, (hcoord 2).2.2]
  change -(S (x ⊔ y)) ^ 2 + -(S (x ⊓ y)) ^ 2 ≤ -(S x) ^ 2 + -(S y) ^ 2
  have hid : -(S (x ⊔ y)) ^ 2 + -(S (x ⊓ y)) ^ 2 - (-(S x) ^ 2 + -(S y) ^ 2) =
      -2 * (S (x ⊔ y) - S x) * (S (x ⊔ y) - S y) := by
    have hinf : S (x ⊓ y) = S x + S y - S (x ⊔ y) := by linarith
    rw [hinf]
    ring
  nlinarith

/-- Concrete three-marginal (`ι = Fin 3`, `X _ = Fin 2`) witness: for distinct Bernoulli marginals
with zero-probabilities `1/4`, `1/2`, and `3/4` and the strictly submodular negative squared-sum
cost `c x = -((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) : ℝ) ^ 2`, `monotone μ` assigns weight `1/4` to
each of the four maximal-chain states `![0, 0, 0]`, `![1, 0, 0]`, `![1, 1, 0]`, `![1, 1, 1]` and
strictly beats the independent coupling `(monotone μ).cost c < (independent μ).cost c`. -/
theorem exists_finThree_monotone_strict_cost_lt :
    ∃ (μ : Fin 3 → PMF (Fin 2)) (c : (Fin 3 → Fin 2) → ℝ),
      IsSubmodular c ∧
      (monotone μ).IsMonotone ∧
      ((monotone μ).val ![0, 0, 0]).toReal = 1 / 4 ∧
      ((monotone μ).val ![1, 0, 0]).toReal = 1 / 4 ∧
      ((monotone μ).val ![1, 1, 0]).toReal = 1 / 4 ∧
      ((monotone μ).val ![1, 1, 1]).toReal = 1 / 4 ∧
      (∀ σ : FiniteMultiCoupling μ, (monotone μ).cost c ≤ σ.cost c) ∧
      (monotone μ).cost c < (independent μ).cost c := by
  let μ : Fin 3 → PMF (Fin 2) :=
    ![bernoulliPMF (1 / 4) (by norm_num) (by norm_num),
      bernoulliPMF (1 / 2) (by norm_num) (by norm_num),
      bernoulliPMF (3 / 4) (by norm_num) (by norm_num)]
  let S : (Fin 3 → Fin 2) → ℝ := fun x ↦ ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) : ℝ)
  let c : (Fin 3 → Fin 2) → ℝ := fun x ↦ -(S x) ^ 2
  have hc : IsSubmodular c := isSubmodular_neg_sq_sum_finThree
  let x₀ : Fin 3 → Fin 2 := ![0, 0, 0]
  let x₁ : Fin 3 → Fin 2 := ![1, 0, 0]
  let x₂ : Fin 3 → Fin 2 := ![1, 1, 0]
  let x₃ : Fin 3 → Fin 2 := ![1, 1, 1]
  let wChain : (Fin 3 → Fin 2) → ℝ := fun x ↦
    (if x = x₀ then (1 / 4 : ℝ) else 0) + (if x = x₁ then (1 / 4 : ℝ) else 0) +
      (if x = x₂ then (1 / 4 : ℝ) else 0) + (if x = x₃ then (1 / 4 : ℝ) else 0)
  have hwChain_nonneg : ∀ x, 0 ≤ wChain x := fun _ ↦ by dsimp only [wChain]; split_ifs <;> norm_num
  have heval_w : ∀ a0 a1 a2 : Fin 2,
      wChain ![a0, a1, a2] =
        (if a0 = 0 ∧ a1 = 0 ∧ a2 = 0 then (1 / 4 : ℝ) else 0) +
        (if a0 = 1 ∧ a1 = 0 ∧ a2 = 0 then (1 / 4 : ℝ) else 0) +
        (if a0 = 1 ∧ a1 = 1 ∧ a2 = 0 then (1 / 4 : ℝ) else 0) +
        (if a0 = 1 ∧ a1 = 1 ∧ a2 = 1 then (1 / 4 : ℝ) else 0) := by
    intro a0 a1 a2
    have hvec : ∀ b0 b1 b2 : Fin 2,
        (![a0, a1, a2] = ![b0, b1, b2]) ↔ (a0 = b0 ∧ a1 = b1 ∧ a2 = b2) :=
      fun b0 b1 b2 ↦ ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
        by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
    simp only [wChain, x₀, x₁, x₂, x₃, hvec]
  let chainPMF : PMF (Fin 3 → Fin 2) :=
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (wChain x))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hwChain_nonneg x]
        simp only [wChain, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num)
  let πc : FiniteMultiCoupling μ := ⟨chainPMF, fun i ↦ by
    ext a
    rw [← ENNReal.toReal_eq_toReal_iff' ((chainPMF.map (Function.eval i)).apply_ne_top a)
      ((μ i).apply_ne_top a), PMF.map_ofFintype, PMF.ofFintype_apply,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.ofReal_ne_top]
    simp_rw [ENNReal.toReal_ofReal (hwChain_nonneg _), Finset.sum_filter, sum_finThree_finTwo]
    fin_cases i <;> fin_cases a <;>
      norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, heval_w, μ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons,
        bernoulliPMF_toReal_zero, bernoulliPMF_toReal_one, Function.eval]⟩
  have hπc_mon : πc.IsMonotone := by
    rw [isMonotone_iff]
    intro x hx y hy _
    have hsupp : ∀ z : Fin 3 → Fin 2, πc.val z ≠ 0 → z = x₀ ∨ z = x₁ ∨ z = x₂ ∨ z = x₃ := by
      intro z hz
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2, h3⟩
      exact hz (by simp [πc, chainPMF, wChain, h0, h1, h2, h3])
    have h01 : x₀ ≤ x₁ := fun i ↦ by fin_cases i <;> decide
    have h12 : x₁ ≤ x₂ := fun i ↦ by fin_cases i <;> decide
    have h23 : x₂ ≤ x₃ := fun i ↦ by fin_cases i <;> decide
    rcases hsupp x hx with rfl | rfl | rfl | rfl <;>
      rcases hsupp y hy with rfl | rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl h01
    · exact Or.inl (h01.trans h12)
    · exact Or.inl ((h01.trans h12).trans h23)
    · exact Or.inr h01
    · exact Or.inl le_rfl
    · exact Or.inl h12
    · exact Or.inl (h12.trans h23)
    · exact Or.inr (h01.trans h12)
    · exact Or.inr h12
    · exact Or.inl le_rfl
    · exact Or.inl h23
    · exact Or.inr ((h01.trans h12).trans h23)
    · exact Or.inr (h12.trans h23)
    · exact Or.inr h23
    · exact Or.inl le_rfl
  have hval : ∀ x : Fin 3 → Fin 2, ((monotone μ).val x).toReal = wChain x := by
    intro x
    rw [hπc_mon.eq_monotone.symm]
    dsimp only [πc, chainPMF]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hwChain_nonneg x)]
  refine ⟨μ, c, hc, isMonotone_monotone μ, ?_, ?_, ?_, ?_, fun σ ↦ ?_, ?_⟩
  · rw [hval, heval_w]; norm_num
  · rw [hval, heval_w]; norm_num
  · rw [hval, heval_w]; norm_num
  · rw [hval, heval_w]; norm_num
  · convert monotone_cost_le μ hc σ
  · have hcost_mon : (monotone μ).cost c = -7 / 2 := by
      rw [cost_def]
      simp_rw [hval, wChain, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c, S, x₀, x₁, x₂, x₃,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      norm_num
    have hcost_ind : (independent μ).cost c = -23 / 8 := by
      rw [cost_def]
      have hind : ∀ x : Fin 3 → Fin 2,
          ((independent μ).val x).toReal =
            ((μ 0) (x 0)).toReal * ((μ 1) (x 1)).toReal * ((μ 2) (x 2)).toReal := by
        intro x
        rw [independent_apply, Fin.prod_univ_three, ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp_rw [hind]
      rw [sum_finThree_finTwo]
      simp only [μ, c, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, bernoulliPMF_toReal_zero, bernoulliPMF_toReal_one]
      norm_num
    linarith

/-- Supermodular counterexample on `Fin 2 → Fin 2`: the product cost
`c x = ((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ)` is not submodular, and there exist marginals
`μ : Fin 2 → PMF (Fin 2)` and a coupling `σ : FiniteMultiCoupling μ` with
`σ.cost c < (monotone μ).cost c`. -/
theorem not_isSubmodular_and_exists_cost_lt_monotone_finTwo :
    let c : (Fin 2 → Fin 2) → ℝ := fun x ↦ ((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ)
    ¬ IsSubmodular c ∧
      ∃ (μ : Fin 2 → PMF (Fin 2)) (σ : FiniteMultiCoupling μ),
        σ.cost c < (monotone μ).cost c := by
  dsimp only
  set c : (Fin 2 → Fin 2) → ℝ := fun x ↦ ((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ)
  have hnot : ¬ IsSubmodular c := by
    rw [isSubmodular_def]
    intro hsub
    have h01 := hsub ![1, 0] ![0, 1]
    have hsup : (![1, 0] ⊔ ![0, 1] : Fin 2 → Fin 2) = ![1, 1] := by
      ext i; fin_cases i <;> decide
    have hinf : (![1, 0] ⊓ ![0, 1] : Fin 2 → Fin 2) = ![0, 0] := by
      ext i; fin_cases i <;> decide
    rw [hsup, hinf] at h01
    norm_num [c] at h01
  refine ⟨hnot, ?_⟩
  by_contra hall
  push Not at hall
  refine hnot ((TauCeti.isSubmodular_iff_forall_monotone_cost_le (c := c)).mpr fun μ σ ↦ ?_)
  convert hall μ σ

end FiniteMultiCoupling

end TauCeti
