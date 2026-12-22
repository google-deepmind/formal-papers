module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Data.Finsupp.Interval

/-!
# Borders, Border Closures, and Border Indices of Monomial Order Ideals

Following Kehrein and Kreuzer (2005), *Characterizations of border bases*, J. Pure Appl. Algebra
196, pp. 251--270, this module develops the combinatorial theory of monomial order ideals
`O : LowerSet (σ →₀ ℕ)`, their first and iterated borders `O.border` and `O.iteratedBorder k`,
their border closures `O.closedBorder` and `O.iteratedClosedBorder k`, and the border index
`O.borderIndex t` of a monomial exponent `t : σ →₀ ℕ`.

## Main declarations

* `Finsupp.supportedOn`, `Finsupp.degreeSlice`, `Finsupp.degreeSublevel`: exponent sets supported
  on a variable subset `S : Set σ`, homogeneous degree slices, and strict degree sublevels.
* `LowerSet.zero_mem_iff_nonempty`, `LowerSet.nonempty_mem_and_le`, `LowerSet.finite_mem_and_le`:
  basic nonemptiness and finiteness properties of monomial order ideals `O : LowerSet (σ →₀ ℕ)`.
* `LowerSet.border`, `LowerSet.closedBorder`: the first border
  `∂O = (degreeSlice univ 1 + O) \ O` and closed border `∂̄O = (degreeSlice univ 1 + O) ∪ O`.
* `LowerSet.iteratedClosedBorder`, `LowerSet.iteratedBorder`: the `k`-th border closure and `k`-th
  border, with `iteratedBorder_eq_sdiff`, `pairwiseDisjoint_iteratedBorder`,
  `coe_iteratedClosedBorder_eq_biUnion`, `iUnion_iteratedBorder_eq_univ`, and
  `notMem_iff_exists_border_le`.
* `LowerSet.borderIndex`: the border index `ind_O(t) = sInf {k | t ∈ O.iteratedClosedBorder k}`,
  characterized via minimal degree decompositions (`isLeast_degree_decomp_borderIndex`),
  subadditivity (`borderIndex_add_le`), single-variable step recursion
  (`isLeast_step_borderIndex`), and the maximal order-ideal divisor degree formula
  (`borderIndex_eq_degree_sub_sSup`).
* `LowerSet.borderIndex_strict_subadd_witness`, `LowerSet.borderIndex_bot_vs_nonempty_witness`,
  `LowerSet.iteratedBorder_two_witness`: concrete non-vacuity and sharpness witnesses on
  `Fin 2 →₀ ℕ`.

## References

* Jan Snellman, *Generating functions for borders*, arXiv:0710.5415 (2007) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finsupp

section SupportedOn

variable {σ : Type*}

/-- The set of monomial exponents in `σ →₀ ℕ` whose support is contained in `S : Set σ`. -/
def supportedOn (S : Set σ) : Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | ∀ i : σ, i ∉ S → α i = 0}

/-- Definitional unfolding of `Finsupp.supportedOn`. -/
theorem supportedOn_def (S : Set σ) :
    supportedOn S = {α : σ →₀ ℕ | ∀ i : σ, i ∉ S → α i = 0} := (rfl)

/-- Membership criterion for `Finsupp.supportedOn`. -/
theorem mem_supportedOn_iff {S : Set σ} {α : σ →₀ ℕ} :
    α ∈ supportedOn S ↔ ∀ i : σ, i ∉ S → α i = 0 := Iff.rfl

/-- Every exponent in `σ →₀ ℕ` is supported on `Set.univ`. -/
@[simp]
theorem supportedOn_univ : supportedOn (Set.univ : Set σ) = Set.univ := by
  ext α; simp [mem_supportedOn_iff]

/-- Only the zero exponent is supported on `∅`. -/
@[simp]
theorem supportedOn_empty : supportedOn (∅ : Set σ) = {0} := by
  ext α; simp [mem_supportedOn_iff, Finsupp.ext_iff]

/-- The zero exponent is supported on every variable subset `S`. -/
theorem zero_mem_supportedOn (S : Set σ) : (0 : σ →₀ ℕ) ∈ supportedOn S := fun _ _ ↦ rfl

/-- Exponents supported on `S` are closed under addition. -/
theorem add_mem_supportedOn {S : Set σ} {α β : σ →₀ ℕ}
    (hα : α ∈ supportedOn S) (hβ : β ∈ supportedOn S) : α + β ∈ supportedOn S :=
  fun i hi ↦ by simp [hα i hi, hβ i hi]

/-- Monotonicity of `Finsupp.supportedOn` with respect to set inclusion. -/
theorem supportedOn_mono {S T : Set σ} (hST : S ⊆ T) : supportedOn S ⊆ supportedOn T :=
  fun _ hα i hi ↦ hα i fun hS ↦ hi (hST hS)

/-- `Finsupp.supportedOn S` is downward closed under the pointwise order. -/
theorem mem_supportedOn_of_le {S : Set σ} {α β : σ →₀ ℕ}
    (hβ : β ∈ supportedOn S) (hαβ : α ≤ β) : α ∈ supportedOn S :=
  fun i hi ↦ Nat.eq_zero_of_le_zero ((hαβ i).trans_eq (hβ i hi))

/-- Equivalence between `α ∈ supportedOn S` and `↑α.support ⊆ S`. -/
theorem mem_supportedOn_iff_support_subset {S : Set σ} {α : σ →₀ ℕ} :
    α ∈ supportedOn S ↔ (α.support : Set σ) ⊆ S := by
  simp only [mem_supportedOn_iff, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]
  exact forall_congr' fun _ ↦ not_imp_comm

end SupportedOn

section DegreeSlice

variable {σ : Type*}

/-- The set of monomial exponents supported on `S : Set σ` of total degree `a : ℕ`. -/
def degreeSlice (S : Set σ) (a : ℕ) : Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | α ∈ supportedOn S ∧ α.degree = a}

/-- Definitional unfolding of `Finsupp.degreeSlice`. -/
theorem degreeSlice_def (S : Set σ) (a : ℕ) :
    degreeSlice S a = {α : σ →₀ ℕ | α ∈ supportedOn S ∧ α.degree = a} := (rfl)

/-- Membership criterion for `Finsupp.degreeSlice`. -/
@[simp, grind =]
theorem mem_degreeSlice_iff {S : Set σ} {a : ℕ} {α : σ →₀ ℕ} :
    α ∈ degreeSlice S a ↔ α ∈ supportedOn S ∧ α.degree = a := Iff.rfl

/-- The degree-`0` slice on any variable set `S` is `{0}`. -/
@[simp]
theorem degreeSlice_zero (S : Set σ) : degreeSlice S 0 = {0} := by
  ext α
  simp only [mem_degreeSlice_iff, Finsupp.degree_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ zero_mem_supportedOn S, h⟩⟩

/-- Exponents of total degree `1` in `σ →₀ ℕ` are precisely the unit vectors
`Finsupp.single i 1`. -/
theorem mem_degreeSlice_univ_one_iff {α : σ →₀ ℕ} :
    α ∈ degreeSlice Set.univ 1 ↔ ∃ i : σ, α = Finsupp.single i 1 := by
  simp only [mem_degreeSlice_iff, supportedOn_univ, Set.mem_univ, true_and]
  have hr : Set.range (fun i : σ ↦ Finsupp.single i 1) = {d : σ →₀ ℕ | d.degree = 1} :=
    Finsupp.range_single_one
  rw [← Set.mem_ofPred_eq (p := fun d : σ →₀ ℕ ↦ d.degree = 1), ← hr, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Every unit exponent `Finsupp.single i 1` belongs to `degreeSlice Set.univ 1`. -/
theorem single_mem_degreeSlice_univ_one (i : σ) :
    Finsupp.single i 1 ∈ degreeSlice Set.univ 1 :=
  mem_degreeSlice_univ_one_iff.mpr ⟨i, rfl⟩

/-- Adding exponents from degree slices of degrees `a` and `b` yields an element of degree
`a + b`. -/
theorem add_mem_degreeSlice {S : Set σ} {a b : ℕ} {α β : σ →₀ ℕ}
    (hα : α ∈ degreeSlice S a) (hβ : β ∈ degreeSlice S b) :
    α + β ∈ degreeSlice S (a + b) :=
  ⟨add_mem_supportedOn hα.1 hβ.1, by simp [hα.2, hβ.2]⟩

end DegreeSlice

section DegreeSublevel

variable {σ : Type*}

/-- The set of monomial exponents supported on `S : Set σ` of total degree strictly less than
`a : ℕ`. -/
def degreeSublevel (S : Set σ) (a : ℕ) : Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | α ∈ supportedOn S ∧ α.degree < a}

/-- Definitional unfolding of `Finsupp.degreeSublevel`. -/
theorem degreeSublevel_def (S : Set σ) (a : ℕ) :
    degreeSublevel S a = {α : σ →₀ ℕ | α ∈ supportedOn S ∧ α.degree < a} := (rfl)

/-- Membership criterion for `Finsupp.degreeSublevel`. -/
@[simp, grind =]
theorem mem_degreeSublevel_iff {S : Set σ} {a : ℕ} {α : σ →₀ ℕ} :
    α ∈ degreeSublevel S a ↔ α ∈ supportedOn S ∧ α.degree < a := Iff.rfl

/-- The strict degree sublevel at `a = 0` is empty. -/
@[simp]
theorem degreeSublevel_zero (S : Set σ) : degreeSublevel S 0 = ∅ := by ext α; simp

/-- The strict degree sublevel at `a = 1` is `{0}`. -/
@[simp]
theorem degreeSublevel_one (S : Set σ) : degreeSublevel S 1 = {0} := by
  ext α
  simp only [mem_degreeSublevel_iff, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ zero_mem_supportedOn S, h⟩⟩

/-- Successor decomposition of `Finsupp.degreeSublevel` into the previous sublevel and slice. -/
theorem degreeSublevel_succ (S : Set σ) (a : ℕ) :
    degreeSublevel S (a + 1) = degreeSublevel S a ∪ degreeSlice S a := by
  ext α; simp [Nat.lt_succ_iff_lt_or_eq, and_or_left]

/-- Monotonicity of `Finsupp.degreeSublevel` in both the support set and the degree bound. -/
theorem degreeSublevel_mono {S T : Set σ} {a b : ℕ} (hST : S ⊆ T) (hab : a ≤ b) :
    degreeSublevel S a ⊆ degreeSublevel T b :=
  fun _ hα ↦ ⟨supportedOn_mono hST hα.1, hα.2.trans_le hab⟩

end DegreeSublevel

end Finsupp

namespace LowerSet

section MonomialOrderIdealBasics

variable {σ : Type*}

/-- A monomial order ideal `O : LowerSet (σ →₀ ℕ)` is nonempty iff it contains `0`. -/
theorem zero_mem_iff_nonempty (O : LowerSet (σ →₀ ℕ)) :
    (0 : σ →₀ ℕ) ∈ O ↔ (O : Set (σ →₀ ℕ)).Nonempty :=
  ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, hα⟩ ↦ O.lower zero_le hα⟩

/-- For a nonempty order ideal `O`, the set of ideal elements `γ ≤ α` is nonempty. -/
theorem nonempty_mem_and_le {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    (α : σ →₀ ℕ) : {γ : σ →₀ ℕ | γ ∈ O ∧ γ ≤ α}.Nonempty :=
  ⟨0, (zero_mem_iff_nonempty O).mpr hO, zero_le⟩

/-- For any order ideal `O` and exponent `α`, the set of ideal elements `γ ≤ α` is finite. -/
theorem finite_mem_and_le (O : LowerSet (σ →₀ ℕ)) (α : σ →₀ ℕ) :
    {γ : σ →₀ ℕ | γ ∈ O ∧ γ ≤ α}.Finite := by
  classical
  exact (Finset.finite_toSet (Finset.Iic α)).subset fun _ hγ ↦
    Finset.mem_coe.mpr (Finset.mem_Iic.mpr hγ.2)

end MonomialOrderIdealBasics

section Border

variable {σ : Type*}

/-- The **border** `∂O` of a monomial order ideal `O : LowerSet (σ →₀ ℕ)`, consisting of all
monomial multiples `single i 1 + β` (`β ∈ O`) that lie outside `O`. -/
noncomputable def border (O : LowerSet (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  (Finsupp.degreeSlice Set.univ 1 + (O : Set (σ →₀ ℕ))) \ (O : Set (σ →₀ ℕ))

/-- Definitional formula for `LowerSet.border`. -/
theorem border_def (O : LowerSet (σ →₀ ℕ)) :
    O.border = (Finsupp.degreeSlice Set.univ 1 + (O : Set (σ →₀ ℕ))) \ (O : Set (σ →₀ ℕ)) :=
  (rfl)

/-- Membership characterization for `LowerSet.border`. -/
theorem mem_border_iff {O : LowerSet (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ O.border ↔ (∃ (i : σ) (β : σ →₀ ℕ), β ∈ O ∧ Finsupp.single i 1 + β = α) ∧ α ∉ O := by
  rw [border_def, Set.mem_sdiff, Set.mem_add]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨x, hx, β, hβ, rfl⟩
    obtain ⟨i, rfl⟩ := Finsupp.mem_degreeSlice_univ_one_iff.mp hx
    exact ⟨i, β, hβ, rfl⟩
  · rintro ⟨i, β, hβ, rfl⟩
    exact ⟨Finsupp.single i 1, Finsupp.single_mem_degreeSlice_univ_one i, β, hβ, rfl⟩

/-- The border of the empty order ideal `⊥` is empty. -/
@[simp]
theorem border_bot : (⊥ : LowerSet (σ →₀ ℕ)).border = ∅ := by
  ext α; simp [mem_border_iff]

/-- The border `O.border` is disjoint from the order ideal `O`. -/
theorem disjoint_border_coe (O : LowerSet (σ →₀ ℕ)) : Disjoint O.border (O : Set (σ →₀ ℕ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_border_iff.mp h1).2 h2

private lemma isLowerSet_closedBorder (O : LowerSet (σ →₀ ℕ)) :
    IsLowerSet ((Finsupp.degreeSlice Set.univ 1 + (O : Set (σ →₀ ℕ))) ∪ (O : Set (σ →₀ ℕ))) := by
  classical
  rintro β α hαβ (⟨x, hx, γ, hγ, rfl⟩ | hβ)
  · obtain ⟨i, rfl⟩ := Finsupp.mem_degreeSlice_univ_one_iff.mp hx
    by_cases hi : α i = 0
    · refine Or.inr (O.lower (fun j ↦ ?_) hγ)
      rcases eq_or_ne j i with rfl | hji
      · rw [hi]; exact Nat.zero_le _
      · simpa [Finsupp.single_eq_of_ne hji] using hαβ j
    · have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
      refine Or.inl ⟨Finsupp.single i 1, Finsupp.single_mem_degreeSlice_univ_one i,
        α - Finsupp.single i 1, O.lower ?_ hγ, add_tsub_cancel_of_le hle⟩
      refine le_of_add_le_add_left (a := Finsupp.single i 1) ?_
      rwa [add_tsub_cancel_of_le hle]
  · exact Or.inr (O.lower hαβ hβ)

/-- The **closed border** `O ∪ ∂O` of a monomial order ideal `O : LowerSet (σ →₀ ℕ)`, bundled as
a `LowerSet (σ →₀ ℕ)`. -/
noncomputable def closedBorder (O : LowerSet (σ →₀ ℕ)) : LowerSet (σ →₀ ℕ) :=
  ⟨(Finsupp.degreeSlice Set.univ 1 + (O : Set (σ →₀ ℕ))) ∪ (O : Set (σ →₀ ℕ)),
    isLowerSet_closedBorder O⟩

/-- Definitional carrier formula for `LowerSet.closedBorder`. -/
theorem closedBorder_def (O : LowerSet (σ →₀ ℕ)) :
    (O.closedBorder : Set (σ →₀ ℕ)) =
      (Finsupp.degreeSlice Set.univ 1 + (O : Set (σ →₀ ℕ))) ∪ (O : Set (σ →₀ ℕ)) := (rfl)

/-- The carrier of `O.closedBorder` is `O.border ∪ O`. -/
theorem coe_closedBorder (O : LowerSet (σ →₀ ℕ)) :
    (O.closedBorder : Set (σ →₀ ℕ)) = O.border ∪ (O : Set (σ →₀ ℕ)) := by
  rw [closedBorder_def, border_def, Set.sdiff_union_self]

/-- The closed border of the empty order ideal `⊥` is `⊥`. -/
@[simp]
theorem closedBorder_bot : closedBorder (⊥ : LowerSet (σ →₀ ℕ)) = ⊥ :=
  SetLike.coe_injective (by simp [closedBorder_def])

/-- Membership characterization for `LowerSet.closedBorder`. -/
theorem mem_closedBorder_iff {O : LowerSet (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ O.closedBorder ↔ α ∈ O ∨ ∃ (i : σ) (β : σ →₀ ℕ), β ∈ O ∧ Finsupp.single i 1 + β = α := by
  rw [← SetLike.mem_coe, coe_closedBorder, Set.mem_union, mem_border_iff, SetLike.mem_coe]
  by_cases h : α ∈ O <;> simp [h]

/-- Every monomial order ideal is contained in its closed border. -/
theorem le_closedBorder (O : LowerSet (σ →₀ ℕ)) : O ≤ O.closedBorder :=
  fun _ hα ↦ mem_closedBorder_iff.mpr (Or.inl hα)

/-- Taking the closed border is monotone on `LowerSet (σ →₀ ℕ)`. -/
theorem closedBorder_mono : Monotone (closedBorder : LowerSet (σ →₀ ℕ) → LowerSet (σ →₀ ℕ)) := by
  intro O₁ O₂ hO α hα
  rcases mem_closedBorder_iff.mp hα with h | ⟨i, β, hβ, rfl⟩
  · exact mem_closedBorder_iff.mpr (Or.inl (hO h))
  · exact mem_closedBorder_iff.mpr (Or.inr ⟨i, β, hO hβ, rfl⟩)

/-- Expressing `O.border` as the set difference `(O.closedBorder : Set _) \ (O : Set _)`. -/
theorem border_eq_sdiff_closedBorder (O : LowerSet (σ →₀ ℕ)) :
    O.border = (O.closedBorder : Set (σ →₀ ℕ)) \ (O : Set (σ →₀ ℕ)) := by
  rw [coe_closedBorder, Set.union_sdiff_right, (disjoint_border_coe O).sdiff_eq_left]

end Border

section IteratedBorder

variable {σ : Type*}

/-- The `k`-th **iterated closed border** of `O : LowerSet (σ →₀ ℕ)`, defined inductively by
`O.iteratedClosedBorder 0 = O` and
`O.iteratedClosedBorder (k + 1) = (O.iteratedClosedBorder k).closedBorder`. -/
noncomputable def iteratedClosedBorder (O : LowerSet (σ →₀ ℕ)) : ℕ → LowerSet (σ →₀ ℕ)
  | 0 => O
  | k + 1 => (O.iteratedClosedBorder k).closedBorder

/-- The `0`-th iterated closed border is `O`. -/
@[simp]
theorem iteratedClosedBorder_zero (O : LowerSet (σ →₀ ℕ)) : O.iteratedClosedBorder 0 = O := (rfl)

/-- Successor step for `LowerSet.iteratedClosedBorder`. -/
@[simp]
theorem iteratedClosedBorder_succ (O : LowerSet (σ →₀ ℕ)) (k : ℕ) :
    O.iteratedClosedBorder (k + 1) = (O.iteratedClosedBorder k).closedBorder := (rfl)

/-- Every iterated closed border of `⊥` is `⊥`. -/
@[simp]
theorem iteratedClosedBorder_bot (k : ℕ) :
    (⊥ : LowerSet (σ →₀ ℕ)).iteratedClosedBorder k = ⊥ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- The sequence `k ↦ O.iteratedClosedBorder k` is monotone. -/
theorem iteratedClosedBorder_mono (O : LowerSet (σ →₀ ℕ)) : Monotone O.iteratedClosedBorder :=
  monotone_nat_of_le_succ fun k ↦ le_closedBorder (O.iteratedClosedBorder k)

/-- The `k`-th **iterated border** `∂^k O` of `O : LowerSet (σ →₀ ℕ)`, with `∂^0 O = O` and
`∂^(k + 1) O = ∂(iteratedClosedBorder O k)`. -/
noncomputable def iteratedBorder (O : LowerSet (σ →₀ ℕ)) : ℕ → Set (σ →₀ ℕ)
  | 0 => (O : Set (σ →₀ ℕ))
  | k + 1 => (O.iteratedClosedBorder k).border

/-- The `0`-th iterated border is the underlying set of `O`. -/
@[simp]
theorem iteratedBorder_zero (O : LowerSet (σ →₀ ℕ)) :
    O.iteratedBorder 0 = (O : Set (σ →₀ ℕ)) := (rfl)

/-- Successor step for `LowerSet.iteratedBorder`. -/
@[simp]
theorem iteratedBorder_succ (O : LowerSet (σ →₀ ℕ)) (k : ℕ) :
    O.iteratedBorder (k + 1) = (O.iteratedClosedBorder k).border := (rfl)

/-- Every iterated border of `⊥` is empty. -/
@[simp]
theorem iteratedBorder_bot (k : ℕ) : (⊥ : LowerSet (σ →₀ ℕ)).iteratedBorder k = ∅ := by
  cases k <;> simp

private lemma degreeSlice_univ_one_add_degreeSublevel_union (k : ℕ) :
    (Finsupp.degreeSlice (Set.univ : Set σ) 1 + Finsupp.degreeSublevel Set.univ (k + 1)) ∪
        Finsupp.degreeSublevel Set.univ (k + 1) =
      Finsupp.degreeSublevel Set.univ (k + 2) := by
  ext α
  constructor
  · rintro (⟨x, hx, y, hy, rfl⟩ | h)
    · obtain ⟨i, rfl⟩ := Finsupp.mem_degreeSlice_univ_one_iff.mp hx
      simp only [Finsupp.mem_degreeSublevel_iff, Finsupp.supportedOn_univ, Set.mem_univ,
        true_and] at hy ⊢
      rw [map_add, Finsupp.degree_single]; omega
    · simp only [Finsupp.mem_degreeSublevel_iff, Finsupp.supportedOn_univ, Set.mem_univ,
        true_and] at h ⊢
      omega
  · intro h
    simp only [Finsupp.mem_degreeSublevel_iff, Finsupp.supportedOn_univ, Set.mem_univ,
      true_and] at h
    by_cases hlt : α.degree < k + 1
    · exact Or.inr ⟨by rw [Finsupp.supportedOn_univ]; trivial, hlt⟩
    · have hpos : 0 < α.degree := by omega
      have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hle : Finsupp.single i 1 ≤ α :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      have hdeg : (Finsupp.single i 1).degree + (α - Finsupp.single i 1).degree = α.degree := by
        rw [← map_add, add_tsub_cancel_of_le hle]
      rw [Finsupp.degree_single] at hdeg
      refine Or.inl ⟨Finsupp.single i 1, Finsupp.single_mem_degreeSlice_univ_one i,
        α - Finsupp.single i 1, ?_, add_tsub_cancel_of_le hle⟩
      simp only [Finsupp.mem_degreeSublevel_iff, Finsupp.supportedOn_univ, Set.mem_univ, true_and]
      omega

/-- Explicit Minkowski-sum formula for `O.iteratedClosedBorder k`: it equals
`Finsupp.degreeSublevel Set.univ (k + 1) + (O : Set (σ →₀ ℕ))`. -/
theorem coe_iteratedClosedBorder (O : LowerSet (σ →₀ ℕ)) (k : ℕ) :
    (O.iteratedClosedBorder k : Set (σ →₀ ℕ)) =
      Finsupp.degreeSublevel Set.univ (k + 1) + (O : Set (σ →₀ ℕ)) := by
  induction k with
  | zero =>
      rw [iteratedClosedBorder_zero, Finsupp.degreeSublevel_one, Set.singleton_add]
      ext α; simp
  | succ k ih =>
      rw [iteratedClosedBorder_succ, closedBorder_def, ih, ← add_assoc, ← Set.union_add,
        degreeSlice_univ_one_add_degreeSublevel_union]

/-- Characterization of the `k`-th iterated border (`1 ≤ k`) as the Minkowski-sum difference
`(degreeSlice univ k + O) \ (degreeSublevel univ k + O)`. -/
theorem iteratedBorder_eq_sdiff {k : ℕ} (hk : 1 ≤ k) (O : LowerSet (σ →₀ ℕ)) :
    O.iteratedBorder k =
      (Finsupp.degreeSlice Set.univ k + (O : Set (σ →₀ ℕ))) \
        (Finsupp.degreeSublevel Set.univ k + (O : Set (σ →₀ ℕ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedBorder_succ, border_eq_sdiff_closedBorder, ← iteratedClosedBorder_succ,
    coe_iteratedClosedBorder, coe_iteratedClosedBorder, Finsupp.degreeSublevel_succ,
    Set.union_add, Set.union_sdiff_left]

/-- The iterated borders `O.iteratedBorder k` (`k : ℕ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_iteratedBorder (O : LowerSet (σ →₀ ℕ)) :
    (Set.univ : Set ℕ).PairwiseDisjoint O.iteratedBorder := by
  have hsub : ∀ m : ℕ, O.iteratedBorder m ⊆ (O.iteratedClosedBorder m : Set (σ →₀ ℕ)) := by
    intro m
    cases m with
    | zero => exact Set.Subset.rfl
    | succ m =>
        intro α hα
        rw [iteratedClosedBorder_succ, coe_closedBorder]
        exact Or.inl hα
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (O.iteratedBorder i) (O.iteratedBorder j) := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hij))
    have hle : O.iteratedBorder i ⊆ (O.iteratedClosedBorder m : Set (σ →₀ ℕ)) :=
      (hsub i).trans (O.iteratedClosedBorder_mono (Nat.lt_succ_iff.mp hij))
    exact Disjoint.mono_left hle (disjoint_border_coe (O.iteratedClosedBorder m)).symm
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- The `k`-th iterated closed border is the union of the iterated borders up to level `k`. -/
theorem coe_iteratedClosedBorder_eq_biUnion (O : LowerSet (σ →₀ ℕ)) (k : ℕ) :
    (O.iteratedClosedBorder k : Set (σ →₀ ℕ)) = ⋃ j ≤ k, O.iteratedBorder j := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Set.biUnion_le_succ, ← ih, iteratedClosedBorder_succ, coe_closedBorder,
        iteratedBorder_succ, Set.union_comm]

private lemma mem_iteratedClosedBorder_degree {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    t ∈ O.iteratedClosedBorder t.degree := by
  rw [← SetLike.mem_coe, coe_iteratedClosedBorder, Set.mem_add]
  exact ⟨t, ⟨by rw [Finsupp.supportedOn_univ]; trivial, Nat.lt_succ_self _⟩,
    0, (zero_mem_iff_nonempty O).mpr hO, add_zero t⟩

/-- For a nonempty monomial order ideal `O`, the iterated borders partition all of `σ →₀ ℕ`. -/
theorem iUnion_iteratedBorder_eq_univ {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) : ⋃ k : ℕ, O.iteratedBorder k = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro t
  have ht := mem_iteratedClosedBorder_degree hO t
  rw [← SetLike.mem_coe, coe_iteratedClosedBorder_eq_biUnion] at ht
  obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp ht
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- An exponent outside a nonempty order ideal `O` is divisible by at least one border term
`b ∈ O.border`, and conversely. -/
theorem notMem_iff_exists_border_le {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) {t : σ →₀ ℕ} :
    t ∉ O ↔ ∃ b ∈ O.border, b ≤ t := by
  constructor
  · suffices h : ∀ n : ℕ, ∀ t : σ →₀ ℕ, t.degree = n → t ∉ O → ∃ b ∈ O.border, b ≤ t from
      fun ht ↦ h t.degree t rfl ht
    intro n
    induction n with
    | zero =>
        intro t ht hnot
        rw [Finsupp.degree_eq_zero_iff] at ht
        exact absurd (ht ▸ (zero_mem_iff_nonempty O).mpr hO) hnot
    | succ n ih =>
        intro t hdeg hnot
        have hne : t ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hle : Finsupp.single i 1 ≤ t :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        set s : σ →₀ ℕ := t - Finsupp.single i 1
        have hsdeg : s.degree = n := by
          have hadd : (Finsupp.single i 1).degree + s.degree = t.degree := by
            rw [← map_add, add_tsub_cancel_of_le hle]
          rw [Finsupp.degree_single, hdeg] at hadd; omega
        by_cases hs : s ∈ O
        · exact ⟨t, mem_border_iff.mpr ⟨⟨i, s, hs, add_tsub_cancel_of_le hle⟩, hnot⟩, le_rfl⟩
        · obtain ⟨b, hb, hbs⟩ := ih s hsdeg hs
          exact ⟨b, hb, hbs.trans tsub_le_self⟩
  · rintro ⟨b, hb, hbt⟩ ht
    exact (mem_border_iff.mp hb).2 (O.lower hbt ht)

end IteratedBorder

section BorderIndex

variable {σ : Type*}

/-- The **border index** `ind_O(t)` of a monomial exponent `t : σ →₀ ℕ` with respect to an
order ideal `O : LowerSet (σ →₀ ℕ)`, defined as the least `k : ℕ` such that
`t ∈ O.iteratedClosedBorder k` (defaulting to `0` when `O = ⊥`). -/
noncomputable def borderIndex (O : LowerSet (σ →₀ ℕ)) (t : σ →₀ ℕ) : ℕ :=
  sInf {k : ℕ | t ∈ O.iteratedClosedBorder k}

/-- Definitional formula for `LowerSet.borderIndex`. -/
theorem borderIndex_def (O : LowerSet (σ →₀ ℕ)) (t : σ →₀ ℕ) :
    O.borderIndex t = sInf {k : ℕ | t ∈ O.iteratedClosedBorder k} := (rfl)

/-- For the empty order ideal `⊥`, `borderIndex` takes the default value `0` everywhere. -/
@[simp]
theorem borderIndex_bot (t : σ →₀ ℕ) : (⊥ : LowerSet (σ →₀ ℕ)).borderIndex t = 0 := by
  simp [borderIndex_def]

/-- For a nonempty order ideal `O`, `O.borderIndex t` is the least `k` such that
`t ∈ O.iteratedClosedBorder k`. -/
theorem isLeast_borderIndex {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    (t : σ →₀ ℕ) : IsLeast {k : ℕ | t ∈ O.iteratedClosedBorder k} (O.borderIndex t) :=
  ⟨Nat.sInf_mem ⟨t.degree, mem_iteratedClosedBorder_degree hO t⟩, fun _ hk ↦ Nat.sInf_le hk⟩

/-- For a nonempty order ideal `O`, `O.borderIndex t ≤ t.degree`. -/
theorem borderIndex_le_degree {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    (t : σ →₀ ℕ) : O.borderIndex t ≤ t.degree :=
  (isLeast_borderIndex hO t).2 (mem_iteratedClosedBorder_degree hO t)

/-- Every element `t ∈ O` has border index `0`. -/
theorem borderIndex_of_mem {O : LowerSet (σ →₀ ℕ)} {t : σ →₀ ℕ} (ht : t ∈ O) :
    O.borderIndex t = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ht)

/-- For a nonempty order ideal `O`, `O.borderIndex t = 0 ↔ t ∈ O`. -/
theorem borderIndex_eq_zero_iff {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    {t : σ →₀ ℕ} : O.borderIndex t = 0 ↔ t ∈ O := by
  have hne : {k : ℕ | t ∈ O.iteratedClosedBorder k}.Nonempty :=
    ⟨t.degree, mem_iteratedClosedBorder_degree hO t⟩
  rw [borderIndex_def, Nat.sInf_eq_zero]
  simp [hne.ne_empty]

/-- For any order ideal `O`, `O.borderIndex t = k + 1 ↔ t ∈ O.iteratedBorder (k + 1)`. -/
theorem borderIndex_eq_succ_iff {O : LowerSet (σ →₀ ℕ)} {t : σ →₀ ℕ} {k : ℕ} :
    O.borderIndex t = k + 1 ↔ t ∈ O.iteratedBorder (k + 1) := by
  rw [borderIndex_def, Nat.sInf_upward_closed_eq_succ_iff
    (fun k₁ k₂ hle hk₁ ↦ O.iteratedClosedBorder_mono hle hk₁)]
  simp [iteratedBorder_succ, border_eq_sdiff_closedBorder]

/-- For any order ideal `O`, `O.borderIndex t = 1 ↔ t ∈ O.border`. -/
theorem borderIndex_eq_one_iff {O : LowerSet (σ →₀ ℕ)} {t : σ →₀ ℕ} :
    O.borderIndex t = 1 ↔ t ∈ O.border := by
  simpa using borderIndex_eq_succ_iff (O := O) (t := t) (k := 0)

/-- `O.borderIndex` is monotone with respect to the divisibility order on `σ →₀ ℕ`. -/
theorem borderIndex_mono {O : LowerSet (σ →₀ ℕ)} : Monotone O.borderIndex := by
  intro α β hαβ
  rcases Set.eq_empty_or_nonempty (O : Set (σ →₀ ℕ)) with hbot | hO
  · have hObot : O = ⊥ := SetLike.coe_injective hbot
    simp [hObot]
  · exact (isLeast_borderIndex hO α).2
      ((O.iteratedClosedBorder (O.borderIndex β)).lower hαβ (isLeast_borderIndex hO β).1)

/-- `O.borderIndex t` is the least `k` for which `t` admits a decomposition `t = t₁ + t₂`
with `t₁ ∈ O` and `t₂.degree = k`. -/
theorem isLeast_degree_decomp_borderIndex {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    IsLeast {k : ℕ | ∃ t₁ ∈ O, ∃ t₂ ∈ Finsupp.degreeSlice Set.univ k, t₁ + t₂ = t}
      (O.borderIndex t) := by
  have hleast := isLeast_borderIndex hO t
  constructor
  · have ht : t ∈ O.iteratedClosedBorder (O.borderIndex t) := hleast.1
    rw [← SetLike.mem_coe, coe_iteratedClosedBorder, Set.mem_add] at ht
    obtain ⟨t₂, ht₂, t₁, ht₁, ht_eq⟩ := ht
    simp only [Finsupp.mem_degreeSublevel_iff, Finsupp.supportedOn_univ, Set.mem_univ,
      true_and] at ht₂
    have heq : t₂.degree = O.borderIndex t := by
      refine le_antisymm (Nat.lt_succ_iff.mp ht₂) (hleast.2 ?_)
      change t ∈ O.iteratedClosedBorder t₂.degree
      rw [← SetLike.mem_coe, coe_iteratedClosedBorder, Set.mem_add]
      exact ⟨t₂, ⟨by rw [Finsupp.supportedOn_univ]; trivial, Nat.lt_succ_self _⟩,
        t₁, ht₁, ht_eq⟩
    refine ⟨t₁, ht₁, t₂, ?_, (add_comm t₁ t₂).trans ht_eq⟩
    exact ⟨by rw [Finsupp.supportedOn_univ]; trivial, heq⟩
  · rintro m ⟨t₁, ht₁, t₂, ht₂, hsum⟩
    refine hleast.2 ?_
    change t ∈ O.iteratedClosedBorder m
    rw [← SetLike.mem_coe, coe_iteratedClosedBorder, Set.mem_add]
    simp only [Finsupp.mem_degreeSlice_iff, Finsupp.supportedOn_univ,
      Set.mem_univ, true_and] at ht₂
    refine ⟨t₂, ⟨by rw [Finsupp.supportedOn_univ]; trivial, Nat.lt_succ_of_le ht₂.le⟩,
      t₁, ht₁, (add_comm t₂ t₁).trans hsum⟩

/-- Subadditivity bound for the border index:
`O.borderIndex (t + t') ≤ t.degree + O.borderIndex t'`. -/
theorem borderIndex_add_le {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    (t t' : σ →₀ ℕ) : O.borderIndex (t + t') ≤ t.degree + O.borderIndex t' := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := (isLeast_degree_decomp_borderIndex hO t').1
  refine (isLeast_degree_decomp_borderIndex hO (t + t')).2 ⟨t₁, ht₁, t + t₂, ?_, ?_⟩
  · simp only [Finsupp.mem_degreeSlice_iff, Finsupp.supportedOn_univ,
      Set.mem_univ, true_and] at ht₂ ⊢
    rw [map_add, ht₂]
  · rw [← hsum, add_left_comm]

/-- Single-variable recursive characterization of `O.borderIndex t` for `t ∉ O`:
`O.borderIndex t` is the minimum of `1 + O.borderIndex (t - Finsupp.single i 1)` over all
variables `i` dividing `t`. -/
theorem isLeast_step_borderIndex {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty)
    {t : σ →₀ ℕ} (ht : t ∉ O) :
    IsLeast
      {k : ℕ | ∃ i : σ, Finsupp.single i 1 ≤ t ∧ k = 1 + O.borderIndex (t - Finsupp.single i 1)}
      (O.borderIndex t) := by
  have hpos : O.borderIndex t ≠ 0 := mt (borderIndex_eq_zero_iff hO).mp ht
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hleast := isLeast_borderIndex hO t
  have hmem : t ∈ O.iteratedClosedBorder (m + 1) := by simpa [hm] using hleast.1
  have hnot : t ∉ O.iteratedClosedBorder m := fun hc ↦ by
    have := hleast.2 hc; omega
  rw [iteratedClosedBorder_succ, mem_closedBorder_iff] at hmem
  rcases hmem with hmem | ⟨i, β, hβ, heq⟩
  · exact absurd hmem hnot
  · have hle : Finsupp.single i 1 ≤ t := heq ▸ le_self_add
    have hsub : t - Finsupp.single i 1 = β := by
      rw [← heq, add_comm, add_tsub_cancel_right]
    have hbi : O.borderIndex β = m := by
      refine le_antisymm ((isLeast_borderIndex hO β).2 hβ) ?_
      by_contra! hlt
      have hmem' : t ∈ O.iteratedClosedBorder (O.borderIndex β + 1) := by
        rw [iteratedClosedBorder_succ, mem_closedBorder_iff]
        exact Or.inr ⟨i, β, (isLeast_borderIndex hO β).1, heq⟩
      have hle' : O.borderIndex t ≤ O.borderIndex β + 1 := hleast.2 hmem'
      omega
    constructor
    · refine ⟨i, hle, ?_⟩
      rw [hsub, hbi, hm, add_comm 1 m]
    · rintro k ⟨j, hj, rfl⟩
      have hstep : t ∈ O.iteratedClosedBorder (O.borderIndex (t - Finsupp.single j 1) + 1) := by
        rw [iteratedClosedBorder_succ, mem_closedBorder_iff]
        exact Or.inr ⟨j, t - Finsupp.single j 1, (isLeast_borderIndex hO _).1,
          add_tsub_cancel_of_le hj⟩
      rw [add_comm 1 _]
      exact hleast.2 hstep

/-- Closed-form degree formula for the border index:
`O.borderIndex t = t.degree - sSup (Finsupp.degree '' {γ : σ →₀ ℕ | γ ∈ O ∧ γ ≤ t})`. -/
theorem borderIndex_eq_degree_sub_sSup {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    O.borderIndex t = t.degree - sSup (Finsupp.degree '' {γ : σ →₀ ℕ | γ ∈ O ∧ γ ≤ t}) := by
  set S : Set ℕ := Finsupp.degree '' {γ : σ →₀ ℕ | γ ∈ O ∧ γ ≤ t}
  have hS_ne : S.Nonempty := (nonempty_mem_and_le hO t).image Finsupp.degree
  have hS_bdd : BddAbove S := ((finite_mem_and_le O t).image Finsupp.degree).bddAbove
  obtain ⟨γ, ⟨hγO, hγle⟩, _⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine le_antisymm ?_ ?_
  · have hγ_deg_le : γ.degree ≤ t.degree := Finsupp.degree_mono hγle
    have hsub_deg : (t - γ).degree = t.degree - sSup S := by
      have hadd : γ.degree + (t - γ).degree = t.degree := by
        rw [← map_add, add_tsub_cancel_of_le hγle]
      omega
    refine (isLeast_degree_decomp_borderIndex hO t).2
      ⟨γ, hγO, t - γ, ?_, add_tsub_cancel_of_le hγle⟩
    exact ⟨by rw [Finsupp.supportedOn_univ]; trivial, hsub_deg⟩
  · obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := (isLeast_degree_decomp_borderIndex hO t).1
    simp only [Finsupp.mem_degreeSlice_iff, Finsupp.supportedOn_univ,
      Set.mem_univ, true_and] at ht₂
    have ht₁_le : t₁ ≤ t := hsum ▸ le_self_add
    have ht₁_sup : t₁.degree ≤ sSup S := le_csSup hS_bdd ⟨t₁, ⟨ht₁, ht₁_le⟩, rfl⟩
    have hdeg_sum : t₁.degree + t₂.degree = t.degree := by rw [← map_add, hsum]
    omega

end BorderIndex

section FinTwoWitnesses

private lemma mem_Iic_single_zero_iff {α : Fin 2 →₀ ℕ} :
    α ∈ LowerSet.Iic (Finsupp.single (0 : Fin 2) 1) ↔ α 0 ≤ 1 ∧ α 1 = 0 := by
  rw [LowerSet.mem_Iic_iff, Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa using h 0, Nat.eq_zero_of_le_zero (by simpa using h 1)⟩
  · rintro ⟨h0, h1⟩ i
    match i with
    | ⟨0, _⟩ => simpa using h0
    | ⟨1, _⟩ => simp [h1]

/-- Sharpness witness on `Fin 2 →₀ ℕ`: for `O = LowerSet.Iic (Finsupp.single 0 1)`, the
subadditivity inequality `borderIndex_add_le` is strict at `(single 0 1, single 1 1)`,
with `O.borderIndex (single 0 1 + single 1 1) = 1 < 2`. -/
theorem borderIndex_strict_subadd_witness :
    (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 ∧
      (Finsupp.single (0 : Fin 2) 1).degree +
        (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex (Finsupp.single 1 1) = 2 ∧
      (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex
          (Finsupp.single 0 1 + Finsupp.single 1 1) <
        (Finsupp.single (0 : Fin 2) 1).degree +
          (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex (Finsupp.single 1 1) := by
  set O : LowerSet (Fin 2 →₀ ℕ) := LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)
  have h1 : O.borderIndex (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
    rw [borderIndex_eq_one_iff, mem_border_iff]
    refine ⟨⟨1, Finsupp.single 0 1, LowerSet.mem_Iic_iff.mpr le_rfl, add_comm _ _⟩, ?_⟩
    rw [mem_Iic_single_zero_iff]; simp
  have h2 : O.borderIndex (Finsupp.single 1 1) = 1 := by
    rw [borderIndex_eq_one_iff, mem_border_iff]
    refine ⟨⟨1, 0, LowerSet.mem_Iic_iff.mpr zero_le, add_zero _⟩, ?_⟩
    rw [mem_Iic_single_zero_iff]; simp
  have hdeg : (Finsupp.single (0 : Fin 2) 1).degree = 1 := Finsupp.degree_single 0 1
  refine ⟨h1, by rw [hdeg, h2], by rw [h1, hdeg, h2]; decide⟩

/-- Non-vacuity and nonemptiness-hypothesis witness on `Fin 2 →₀ ℕ`: for `O = ⊥`,
`borderIndex (single 1 1) = 0` even though `single 1 1 ∉ ⊥`, strictly separating `⊥` from
nonempty order ideals such as `LowerSet.Iic (Finsupp.single 0 1)`. -/
theorem borderIndex_bot_vs_nonempty_witness :
    (⊥ : LowerSet (Fin 2 →₀ ℕ)).borderIndex (Finsupp.single 1 1) = 0 ∧
      Finsupp.single (1 : Fin 2) 1 ∉ (⊥ : LowerSet (Fin 2 →₀ ℕ)) ∧
      (⊥ : LowerSet (Fin 2 →₀ ℕ)).borderIndex (Finsupp.single 1 1) <
        (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex (Finsupp.single 1 1) := by
  have hne :
      (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex (Finsupp.single 1 1) = 1 := by
    have h := borderIndex_strict_subadd_witness.2.1
    rw [Finsupp.degree_single] at h; omega
  refine ⟨borderIndex_bot _, LowerSet.notMem_bot, by rw [borderIndex_bot, hne]; decide⟩

/-- Higher iterated-border witness on `Fin 2 →₀ ℕ`: `Finsupp.single 0 3` belongs to the second
iterated border of `LowerSet.Iic (Finsupp.single 0 1)` and has border index `2`. -/
theorem iteratedBorder_two_witness :
    Finsupp.single (0 : Fin 2) 3 ∈
        (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).iteratedBorder 2 ∧
      (LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)).borderIndex (Finsupp.single 0 3) = 2 := by
  set O : LowerSet (Fin 2 →₀ ℕ) := LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)
  have hnot1 : Finsupp.single (0 : Fin 2) 3 ∉ O.iteratedClosedBorder 1 := by
    rw [iteratedClosedBorder_succ, mem_closedBorder_iff, iteratedClosedBorder_zero]
    rintro (h | ⟨i, β, hβ, heq⟩)
    · rw [mem_Iic_single_zero_iff] at h; simp at h
    · rw [mem_Iic_single_zero_iff] at hβ
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
      by_cases hi : i = 0
      · subst hi; simp only [Finsupp.single_eq_same] at h0; omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hi)] at h0; omega
  have hmem2 : Finsupp.single (0 : Fin 2) 3 ∈ O.iteratedClosedBorder 2 := by
    rw [iteratedClosedBorder_succ, mem_closedBorder_iff]
    refine Or.inr ⟨0, Finsupp.single 0 2, ?_, (Finsupp.single_add 0 1 2).symm⟩
    rw [iteratedClosedBorder_succ, mem_closedBorder_iff, iteratedClosedBorder_zero]
    exact Or.inr ⟨0, Finsupp.single 0 1, LowerSet.mem_Iic_iff.mpr le_rfl,
      (Finsupp.single_add 0 1 1).symm⟩
  have hmem_ib : Finsupp.single (0 : Fin 2) 3 ∈ O.iteratedBorder 2 := by
    rw [iteratedBorder_succ, border_eq_sdiff_closedBorder]
    exact ⟨hmem2, hnot1⟩
  exact ⟨hmem_ib, borderIndex_eq_succ_iff.mpr hmem_ib⟩

end FinTwoWitnesses

end LowerSet

end
