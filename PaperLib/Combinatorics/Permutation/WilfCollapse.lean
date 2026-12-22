module

public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import PaperLib.Combinatorics.PermutationPattern.SkewSum
public import PaperLib.Order.WellQuasiOrder.ForbiddenBasis
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Permutation Classes, Sum-Closure, Relative Wilf-Equivalence, and Wilf Collapse

Foundational theory of hereditary permutation classes on `PatternPerm`, pattern avoidance and
canonical antichain bases, direct-sum and skew-sum closure, unique sum-irreducible component
factorizations, relative Wilf-equivalence and Wilf-collapse asymptotics within a permutation class,
skew-merged permutations, and the open Wilf-collapse questions of Albert, Jelínek, and Opler for
`321`-avoiding and skew-merged permutations.

## Main declarations

- **Permutation classes, bases, and growth**: `PatternPerm.IsPermClass`,
  `PatternPerm.avoidsClass`, `PatternPerm.basis`, `PatternPerm.instWellFoundedLT`,
  `PatternPerm.eq_avoidsClass_basis`, `PatternPerm.basis_avoidsClass_of_isAntichain`,
  `PatternPerm.classSlice`, `PatternPerm.growthFn`, `PatternPerm.IsRankEquinumerous`.
- **Sum-closure and unique sum-component decomposition**: `PatternPerm.IsSumClosed`,
  `PatternPerm.IsSkewClosed`, `PatternPerm.directSumList`, `PatternPerm.sumComponents`,
  `PatternPerm.directSumList_sumComponents`, `PatternPerm.sumComponents_directSum`,
  `PatternPerm.sumComponents_injective`, `PatternPerm.isSumClosed_iff_basis_isSumIrreducible`,
  `PatternPerm.isSkewClosed_iff_basis_isSkewIrreducible`, `PatternPerm.sumClosure`.
- **Relative Wilf-equivalence and Wilf collapse**: `PatternPerm.IsWilfEquivIn`,
  `PatternPerm.isWilfEquivIn_univ_iff`, `PatternPerm.size_eq_of_isWilfEquivIn`,
  `PatternPerm.isWilfEquivIn_of_orderIso`, `PatternPerm.wilfSetoid`,
  `PatternPerm.wilfClassCount`, `PatternPerm.HasWilfCollapse`,
  `PatternPerm.HasExpWilfCollapse`, `PatternPerm.HasExpWilfCollapse.hasWilfCollapse`,
  `PatternPerm.not_hasWilfCollapse_of_finite`, `PatternPerm.not_hasWilfCollapse_avoids_perm21`.
- **Skew-merged permutations and open Wilf-collapse conjectures**: `PatternPerm.IsSkewMerged`,
  `PatternPerm.skewMergedClass`, `PatternPerm.isPermClass_skewMergedClass`,
  `PatternPerm.Av321WilfCollapseConjecture`, `PatternPerm.SkewMergedWilfCollapseConjecture`.

## References

* Michael Albert, Vít Jelínek, Michal Opler, *Wilf collapse in permutation classes*,
  arXiv:1909.13348 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics

namespace PatternPerm

/-! ### 1. Permutation classes, bases, and rank-equinumerosity -/

section ClassesAndGrowth

/-- Strict pattern containment `<` on `PatternPerm` is well-founded, via `PatternPerm.size`. -/
instance instWellFoundedLT : WellFoundedLT PatternPerm :=
  ⟨(Subrelation.wf (r := InvImage (· < ·) PatternPerm.size)
    (fun h ↦ PatternPerm.size_lt_of_lt h) (InvImage.wf _ Nat.lt_wfRel.wf)).apply⟩

/-- A collection `C` of finite permutations is a *permutation class* when it is downward-closed
under pattern containment (`IsLowerSet C`). -/
def IsPermClass (C : Set PatternPerm) : Prop := IsLowerSet C

theorem isPermClass_def (C : Set PatternPerm) : IsPermClass C ↔ IsLowerSet C := by rfl

@[simp, grind =] theorem isPermClass_iff {C : Set PatternPerm} :
    IsPermClass C ↔ ∀ ⦃σ π : PatternPerm⦄, σ ≤ π → π ∈ C → σ ∈ C :=
  ⟨fun h _ _ hle hπ ↦ h hle hπ, fun h _ _ hle hπ ↦ h hle hπ⟩

/-- The permutation class `Av(X)` of all permutations avoiding every pattern in `X`. -/
def avoidsClass (X : Set PatternPerm) : Set PatternPerm :=
  {π : PatternPerm | ∀ σ ∈ X, π.Avoids σ}

theorem avoidsClass_def (X : Set PatternPerm) :
    avoidsClass X = {π : PatternPerm | ∀ σ ∈ X, π.Avoids σ} := by rfl

@[simp, grind =] theorem mem_avoidsClass_iff {X : Set PatternPerm} {π : PatternPerm} :
    π ∈ avoidsClass X ↔ ∀ σ ∈ X, ¬ σ ≤ π := by
  simp [avoidsClass_def]

/-- For every set `X` of patterns, `avoidsClass X` is a permutation class. -/
theorem isPermClass_avoidsClass (X : Set PatternPerm) : IsPermClass (avoidsClass X) :=
  fun _ _ hle hπ σ hσ hστ ↦ (mem_avoidsClass_iff.mp hπ σ hσ) (hστ.trans hle)

/-- The canonical *basis* of a permutation class `C`: the `≤`-minimal permutations outside `C`. -/
def basis (C : Set PatternPerm) : Set PatternPerm := Order.minimalObstructions C

theorem basis_def (C : Set PatternPerm) : basis C = Order.minimalObstructions C := by rfl

@[simp, grind =] theorem mem_basis_iff {C : Set PatternPerm} {π : PatternPerm} :
    π ∈ basis C ↔ π ∉ C ∧ ∀ ⦃σ : PatternPerm⦄, σ < π → σ ∈ C := by rfl

/-- For every permutation class `C`, `basis C` is a forbidden basis for `C`. -/
theorem isForbiddenBasis_basis {C : Set PatternPerm} (hC : IsPermClass C) :
    Order.IsForbiddenBasis C (basis C) :=
  Order.isForbiddenBasis_minimalObstructions hC

/-- Every permutation class equals the avoidance class of its canonical basis. -/
theorem eq_avoidsClass_basis {C : Set PatternPerm} (hC : IsPermClass C) :
    C = avoidsClass (basis C) := by
  ext π
  exact (isForbiddenBasis_basis hC).mem_iff.trans mem_avoidsClass_iff.symm

/-- The canonical basis of any set `C` of permutations is an antichain. -/
theorem isAntichain_basis (C : Set PatternPerm) : IsAntichain (· ≤ ·) (basis C) :=
  Order.isAntichain_minimalObstructions C

/-- If `X` is an antichain under pattern containment, then `X` is the basis of `avoidsClass X`. -/
theorem basis_avoidsClass_of_isAntichain {X : Set PatternPerm} (hX : IsAntichain (· ≤ ·) X) :
    basis (avoidsClass X) = X := by
  have hfb : Order.IsForbiddenBasis (avoidsClass X) X :=
    Order.isForbiddenBasis_iff_forall_mem_iff.mpr fun _ ↦ mem_avoidsClass_iff
  exact (hfb.eq_minimalObstructions_of_isAntichain hX).symm

/-- The finite slice `C_n` of permutations in `C` of size `n`. -/
noncomputable def classSlice (C : Set PatternPerm) (n : ℕ) : Finset PatternPerm :=
  @Finset.filter PatternPerm (· ∈ C) (Classical.decPred _) (permsOfSize n)

theorem classSlice_def (C : Set PatternPerm) (n : ℕ) :
    classSlice C n =
      @Finset.filter PatternPerm (· ∈ C) (Classical.decPred _) (permsOfSize n) := by rfl

@[simp, grind =] theorem mem_classSlice_iff {C : Set PatternPerm} {n : ℕ} {π : PatternPerm} :
    π ∈ classSlice C n ↔ π.size = n ∧ π ∈ C := by
  simp [classSlice_def]

@[simp, grind =] theorem classSlice_zero (C : Set PatternPerm) : classSlice C 0 = ∅ := by
  ext π; simp [Nat.ne_of_gt π.size_pos]

/-- The growth function `n ↦ |C_n|` counting permutations of size `n` in `C`. -/
noncomputable def growthFn (C : Set PatternPerm) (n : ℕ) : ℕ := (classSlice C n).card

theorem growthFn_def (C : Set PatternPerm) (n : ℕ) :
    growthFn C n = (classSlice C n).card := by rfl

@[simp, grind =] theorem growthFn_zero (C : Set PatternPerm) : growthFn C 0 = 0 := by
  simp [growthFn_def]

/-- In any infinite permutation class `C`, `growthFn C n > 0` for every positive integer `n`. -/
theorem growthFn_pos_of_infinite {C : Set PatternPerm} (hC : IsPermClass C) (hinf : C.Infinite)
    {n : ℕ} (hn : 0 < n) : 0 < growthFn C n := by
  have hfin : (⋃ k ∈ Finset.range n, (permsOfSize k : Set PatternPerm)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ ↦ Finset.finite_toSet _
  obtain ⟨π, hπC, hπnot⟩ := (hinf.sdiff hfin).nonempty
  have hsz : n ≤ π.size := by
    by_contra hlt
    exact hπnot (Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt))
      (mem_permsOfSize.mpr rfl))
  let S : Finset (Fin π.size) :=
    (Finset.range n).attach.map ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le
        (Finset.mem_range.mp i.property) hsz⟩,
      fun i j h ↦ Subtype.ext (Fin.mk.inj h)⟩
  have hScard : S.card = n := by simp [S]
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hn)
  rw [growthFn_def]
  refine Finset.card_pos.mpr ⟨π.subperm S hSne, mem_classSlice_iff.mpr ⟨?_, ?_⟩⟩
  · rw [size_subperm, hScard]
  · exact hC (π.subperm_le S hSne) hπC

/-- Two collections of permutations are *rank-equinumerous* when they have identical growth
functions on all positive sizes (equivalently on all `n : ℕ`). -/
def IsRankEquinumerous (C₁ C₂ : Set PatternPerm) : Prop :=
  ∀ n : ℕ, 0 < n → growthFn C₁ n = growthFn C₂ n

theorem isRankEquinumerous_def (C₁ C₂ : Set PatternPerm) :
    IsRankEquinumerous C₁ C₂ ↔ ∀ n : ℕ, 0 < n → growthFn C₁ n = growthFn C₂ n := by rfl

@[simp, grind =] theorem isRankEquinumerous_iff {C₁ C₂ : Set PatternPerm} :
    IsRankEquinumerous C₁ C₂ ↔ ∀ n : ℕ, growthFn C₁ n = growthFn C₂ n := by
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn

end ClassesAndGrowth

/-! ### 2. Sum-closure, skew-closure, and unique sum-irreducible decomposition -/

section SumDecompositionAndClosure

/-- A collection `C` of permutations is *sum-closed* if `α ∈ C` and `β ∈ C` imply `α ⊕ β ∈ C`. -/
def IsSumClosed (C : Set PatternPerm) : Prop :=
  ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.directSum β ∈ C

theorem isSumClosed_def (C : Set PatternPerm) :
    IsSumClosed C ↔ ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.directSum β ∈ C := by rfl

@[simp, grind =] theorem isSumClosed_iff {C : Set PatternPerm} :
    IsSumClosed C ↔ ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.directSum β ∈ C := by rfl

/-- A collection `C` of permutations is *skew-closed* if `α ∈ C` and `β ∈ C` imply `α ⊖ β ∈ C`. -/
def IsSkewClosed (C : Set PatternPerm) : Prop :=
  ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.skewSum β ∈ C

theorem isSkewClosed_def (C : Set PatternPerm) :
    IsSkewClosed C ↔ ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.skewSum β ∈ C := by rfl

@[simp, grind =] theorem isSkewClosed_iff {C : Set PatternPerm} :
    IsSkewClosed C ↔ ∀ ⦃α β : PatternPerm⦄, α ∈ C → β ∈ C → α.skewSum β ∈ C := by rfl

/-- Direct sum `a₁ ⊕ a₂ ⊕ ⋯ ⊕ a_k` of a nonempty list `a :: l` of permutations. -/
def directSumList (a : PatternPerm) : List PatternPerm → PatternPerm
  | [] => a
  | b :: l => a.directSum (directSumList b l)

@[simp, grind =] theorem directSumList_nil (a : PatternPerm) :
    directSumList a [] = a := by rfl

@[simp, grind =] theorem directSumList_cons (a b : PatternPerm) (l : List PatternPerm) :
    directSumList a (b :: l) = a.directSum (directSumList b l) := by rfl

/-- Direct sum across a split nonempty list factors as `directSum` of the two halves. -/
theorem directSumList_append (a : PatternPerm) (l₁ : List PatternPerm) (b : PatternPerm)
    (l₂ : List PatternPerm) :
    directSumList a (l₁ ++ b :: l₂) =
      (directSumList a l₁).directSum (directSumList b l₂) := by
  induction l₁ generalizing a with
  | nil => rw [List.nil_append, directSumList_nil, directSumList_cons]
  | cons c l₁ ih =>
    rw [List.cons_append, directSumList_cons, ih, directSumList_cons, directSum_assoc]

@[simp, grind =] theorem size_directSumList (a : PatternPerm) (l : List PatternPerm) :
    (directSumList a l).size = a.size + (l.map PatternPerm.size).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih]

/-- Every member of `a :: l` is contained as a pattern in `directSumList a l`. -/
theorem le_directSumList_of_mem {x a : PatternPerm} {l : List PatternPerm}
    (hx : x ∈ a :: l) : x ≤ directSumList a l := by
  induction l generalizing a with
  | nil =>
    rcases List.mem_singleton.mp hx with rfl
    rw [directSumList_nil]
  | cons b l ih =>
    rw [directSumList_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_directSum_left x (directSumList b l)
    · exact (ih hmem).trans (le_directSum_right a (directSumList b l))

private lemma size_snd_sumFirstSplit_lt (π : PatternPerm) (hπ : π.IsSumReducible) :
    (sumFirstSplitEquiv ⟨π, hπ⟩).val.2.size < π.size := by
  have heq := congrArg PatternPerm.size (directSum_sumFirstSplitEquiv ⟨π, hπ⟩)
  have hpos := (sumFirstSplitEquiv ⟨π, hπ⟩).val.1.size_pos
  simp only [size_directSum] at heq
  omega

/-- The unique nonempty list of sum-irreducible components `α₁, ..., α_k` of `π` satisfying
`π = α₁ ⊕ ⋯ ⊕ α_k`. -/
def sumComponents (π : PatternPerm) : List PatternPerm :=
  if h : π.IsSumReducible then
    (sumFirstSplitEquiv ⟨π, h⟩).val.1 :: sumComponents (sumFirstSplitEquiv ⟨π, h⟩).val.2
  else
    [π]
termination_by π.size
decreasing_by exact size_snd_sumFirstSplit_lt π h

/-- The sum-component list of any permutation is nonempty. -/
theorem sumComponents_ne_nil (π : PatternPerm) : π.sumComponents ≠ [] := by
  rw [sumComponents.eq_def]; split_ifs <;> simp

/-- Every permutation in `π.sumComponents` is sum-irreducible. -/
theorem isSumIrreducible_of_mem_sumComponents {π α : PatternPerm}
    (hα : α ∈ π.sumComponents) : α.IsSumIrreducible := by
  induction π using WellFounded.induction (InvImage.wf PatternPerm.size Nat.lt_wfRel.wf) with
  | h π ih =>
    rw [sumComponents.eq_def] at hα
    split_ifs at hα with hred
    · rcases List.mem_cons.mp hα with rfl | htail
      · exact (sumFirstSplitEquiv ⟨π, hred⟩).property
      · exact ih _ (size_snd_sumFirstSplit_lt π hred) htail
    · rcases List.mem_singleton.mp hα with rfl
      exact hred

/-- Folding `directSumList` across `π.sumComponents` recovers `π`. -/
theorem directSumList_sumComponents (π : PatternPerm) :
    directSumList (π.sumComponents.head (sumComponents_ne_nil π)) π.sumComponents.tail = π := by
  induction π using WellFounded.induction (InvImage.wf PatternPerm.size Nat.lt_wfRel.wf) with
  | h π ih =>
    have hcomp := sumComponents.eq_def π
    by_cases hred : π.IsSumReducible
    · have hsc : π.sumComponents =
          (sumFirstSplitEquiv ⟨π, hred⟩).val.1 ::
            sumComponents (sumFirstSplitEquiv ⟨π, hred⟩).val.2 := by
        rw [hcomp, dite_eq_left hred]
      have hhd : π.sumComponents.head (sumComponents_ne_nil π) =
          (sumFirstSplitEquiv ⟨π, hred⟩).val.1 := by simp [hsc]
      have htl : π.sumComponents.tail =
          sumComponents (sumFirstSplitEquiv ⟨π, hred⟩).val.2 := by simp [hsc]
      rw [hhd, htl]
      let rem := (sumFirstSplitEquiv ⟨π, hred⟩).val.2
      rw [← List.cons_head_tail (sumComponents_ne_nil rem), directSumList_cons,
        ih rem (size_snd_sumFirstSplit_lt π hred)]
      exact directSum_sumFirstSplitEquiv ⟨π, hred⟩
    · have hsc : π.sumComponents = [π] := by rw [hcomp, dite_eq_right hred]
      have hhd : π.sumComponents.head (sumComponents_ne_nil π) = π := by simp [hsc]
      have htl : π.sumComponents.tail = [] := by simp [hsc]
      rw [hhd, htl, directSumList_nil]

/-- Every sum-irreducible component of `π` is contained in `π` as a pattern. -/
theorem mem_sumComponents_le {π α : PatternPerm} (hα : α ∈ π.sumComponents) : α ≤ π := by
  have hmem : α ∈ π.sumComponents.head (sumComponents_ne_nil π) :: π.sumComponents.tail := by
    rwa [List.cons_head_tail]
  exact (le_directSumList_of_mem hmem).trans_eq (directSumList_sumComponents π)

/-- The sum of sizes of `π.sumComponents` equals `π.size`. -/
@[simp, grind =] theorem size_sum_sumComponents (π : PatternPerm) :
    (π.sumComponents.map PatternPerm.size).sum = π.size := by
  have h := congrArg PatternPerm.size (directSumList_sumComponents π)
  rw [size_directSumList] at h
  conv_lhs => rw [← List.cons_head_tail (sumComponents_ne_nil π), List.map_cons, List.sum_cons]
  exact h

/-- For a sum-irreducible permutation `π`, `π.sumComponents = [π]`. -/
@[simp, grind =] theorem sumComponents_of_isSumIrreducible {π : PatternPerm}
    (hπ : π.IsSumIrreducible) : π.sumComponents = [π] := by
  rw [sumComponents.eq_def, dite_eq_right hπ]

/-- Sum-components distribute over `directSum` as list concatenation. -/
@[simp, grind =] theorem sumComponents_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).sumComponents = σ.sumComponents ++ τ.sumComponents := by
  induction σ using WellFounded.induction (InvImage.wf PatternPerm.size Nat.lt_wfRel.wf) with
  | h σ ih =>
    by_cases hred : σ.IsSumReducible
    · have hστ : (sumFirstSplitEquiv ⟨σ, hred⟩).val.1.directSum
          (sumFirstSplitEquiv ⟨σ, hred⟩).val.2 = σ := directSum_sumFirstSplitEquiv ⟨σ, hred⟩
      conv_lhs => rw [← hστ, directSum_assoc, sumComponents.eq_def]
      rw [dite_eq_left (isSumReducible_directSum _ _),
        sumFirstSplitEquiv_directSum (sumFirstSplitEquiv ⟨σ, hred⟩).property]
      dsimp only
      rw [ih _ (size_snd_sumFirstSplit_lt σ hred)]
      conv_rhs => rw [sumComponents.eq_def, dite_eq_left hred, List.cons_append]
    · have hirr : σ.IsSumIrreducible := hred
      rw [sumComponents_of_isSumIrreducible hirr, List.singleton_append]
      conv_lhs => rw [sumComponents.eq_def]
      rw [dite_eq_left (isSumReducible_directSum σ τ), sumFirstSplitEquiv_directSum hirr]

/-- Evaluating `sumComponents` on `directSumList a l` of sum-irreducible components recovers
`a :: l`. -/
theorem sumComponents_directSumList {a : PatternPerm} {l : List PatternPerm}
    (ha : a.IsSumIrreducible) (hl : ∀ b ∈ l, b.IsSumIrreducible) :
    (directSumList a l).sumComponents = a :: l := by
  induction l generalizing a with
  | nil => rw [directSumList_nil]; exact sumComponents_of_isSumIrreducible ha
  | cons b l ih =>
    rw [directSumList_cons, sumComponents_directSum, sumComponents_of_isSumIrreducible ha,
      ih (hl b List.mem_cons_self) (fun c hc ↦ hl c (List.mem_cons_of_mem b hc)),
      List.singleton_append]

/-- The map `PatternPerm.sumComponents` is injective. -/
theorem sumComponents_injective : Function.Injective sumComponents := fun σ τ h ↦ by
  have hσ := directSumList_sumComponents σ
  have hτ := directSumList_sumComponents τ
  have hhd : σ.sumComponents.head (sumComponents_ne_nil σ) =
      τ.sumComponents.head (sumComponents_ne_nil τ) := by simp [h]
  have htl : σ.sumComponents.tail = τ.sumComponents.tail := congrArg List.tail h
  rw [← hσ, ← hτ, hhd, htl]

private lemma directSum_cut_of_embedding {β σ τ : PatternPerm}
    (f : PatternEmbedding β (σ.directSum τ))
    (hL : ∃ i : Fin β.size, (f i).val < σ.size)
    (hR : ∃ j : Fin β.size, σ.size ≤ (f j).val) : β.IsSumReducible := by
  let S : Finset (Fin β.size) := Finset.univ.filter fun i ↦ (f i).val < σ.size
  obtain ⟨i₀, hi₀⟩ := hL
  obtain ⟨j₀, hj₀⟩ := hR
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let m := S.max' hSne
  have hm_lt : (f m).val < σ.size := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hm_lt_j : m < j₀ := by
    by_contra hge
    have hle := f.toOrderEmbedding.monotone (not_lt.mp hge)
    have : (f j₀).val ≤ (f m).val := hle
    omega
  refine ⟨m.val + 1, Nat.succ_pos _, lt_of_le_of_lt (Nat.succ_le_of_lt hm_lt_j) j₀.isLt,
    fun i j hi hj ↦ ?_⟩
  have hfi : (f i).val < σ.size :=
    lt_of_le_of_lt (f.toOrderEmbedding.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hi))) hm_lt
  have hfj : σ.size ≤ (f j).val := by
    by_contra hlt
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
    have : j.val ≤ m.val := S.le_max' j hjS
    omega
  refine (f.perm_apply_lt_iff i j).mp ?_
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left hfi,
    dite_eq_right (not_lt.mpr hfj)]
  have := (σ.perm ⟨(f i).val, hfi⟩).isLt
  omega

/-- If a sum-irreducible permutation `β` embeds in `σ ⊕ τ`, then `β ≤ σ` or `β ≤ τ`. -/
theorem le_of_le_directSum_of_isSumIrreducible {β σ τ : PatternPerm}
    (hβ : β.IsSumIrreducible) (hle : β ≤ σ.directSum τ) : β ≤ σ ∨ β ≤ τ := by
  obtain ⟨f⟩ := hle
  by_cases hL : ∃ i : Fin β.size, (f i).val < σ.size
  · by_cases hR : ∃ j : Fin β.size, σ.size ≤ (f j).val
    · exact (hβ (directSum_cut_of_embedding f hL hR)).elim
    · push Not at hR
      refine Or.inl ⟨⟨OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hR i⟩)
        (fun _ _ h ↦ f.strictMono h), fun i j ↦ ?_⟩⟩
      change σ.perm ⟨(f i).val, hR i⟩ < σ.perm ⟨(f j).val, hR j⟩ ↔ β.perm i < β.perm j
      refine (Iff.of_eq ?_).trans (f.perm_apply_lt_iff i j)
      rw [Fin.lt_def, Fin.lt_def, val_perm_directSum, val_perm_directSum,
        dite_eq_left (hR i), dite_eq_left (hR j)]
  · push Not at hL
    have hlt_sub : ∀ i : Fin β.size, (f i).val - σ.size < τ.size := fun i ↦ by
      have h1 : (f i).val < σ.size + τ.size := (f i).isLt
      have h2 := hL i
      omega
    refine Or.inr ⟨⟨OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(f i).val - σ.size, hlt_sub i⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (by
        have : (f a).val < (f b).val := f.strictMono hab
        have := hL a; dsimp; omega)), fun i j ↦ ?_⟩⟩
    change τ.perm ⟨(f i).val - σ.size, hlt_sub i⟩ <
      τ.perm ⟨(f j).val - σ.size, hlt_sub j⟩ ↔ β.perm i < β.perm j
    refine (Nat.add_lt_add_iff_left (k := σ.size)).symm.trans
      ((Iff.of_eq ?_).trans (f.perm_apply_lt_iff i j))
    rw [Fin.lt_def, val_perm_directSum, val_perm_directSum,
      dite_eq_right (not_lt.mpr (hL i)), dite_eq_right (not_lt.mpr (hL j))]

/-- A permutation class is sum-closed if and only if every element of its basis is
sum-irreducible. -/
theorem isSumClosed_iff_basis_isSumIrreducible {C : Set PatternPerm} (hC : IsPermClass C) :
    IsSumClosed C ↔ ∀ β ∈ basis C, β.IsSumIrreducible := by
  constructor
  · intro hsum β hβ hred
    obtain ⟨σ, τ, rfl⟩ := (isSumReducible_iff_exists_directSum β).mp hred
    have hβ' := mem_basis_iff.mp hβ
    exact hβ'.1 (hsum (hβ'.2 (lt_iff_le_and_size_lt.mpr ⟨le_directSum_left σ τ,
        by simp [τ.size_pos]⟩))
      (hβ'.2 (lt_iff_le_and_size_lt.mpr ⟨le_directSum_right σ τ, by simp [σ.size_pos]⟩)))
  · intro hbas σ τ hσ hτ
    rw [eq_avoidsClass_basis hC] at hσ hτ ⊢
    refine mem_avoidsClass_iff.mpr fun β hβ hle ↦ ?_
    rcases le_of_le_directSum_of_isSumIrreducible (hbas β hβ) hle with h1 | h2
    · exact mem_avoidsClass_iff.mp hσ β hβ h1
    · exact mem_avoidsClass_iff.mp hτ β hβ h2

/-- A permutation class is skew-closed if and only if every element of its basis is
skew-irreducible. -/
theorem isSkewClosed_iff_basis_isSkewIrreducible {C : Set PatternPerm} (hC : IsPermClass C) :
    IsSkewClosed C ↔ ∀ β ∈ basis C, β.IsSkewIrreducible := by
  have hcomp : IsPermClass (complementOrderIso ⁻¹' C) :=
    fun _ _ hle hπ ↦ hC (complementOrderIso.monotone hle) hπ
  have hsum_eq : IsSkewClosed C ↔ IsSumClosed (complementOrderIso ⁻¹' C) := by
    constructor
    · intro hskew α β hα hβ
      change (α.directSum β).complement ∈ C
      rw [complement_directSum]
      exact hskew hα hβ
    · intro hsum α β hα hβ
      rw [skewSum_eq_complement_directSum]
      exact hsum (show α.complement.complement ∈ C by simpa using hα)
        (show β.complement.complement ∈ C by simpa using hβ)
  rw [hsum_eq, isSumClosed_iff_basis_isSumIrreducible hcomp]
  constructor
  · intro h β hβ
    have hmem : β.complement ∈ basis (complementOrderIso ⁻¹' C) := by
      rw [basis_def, ← complementOrderIso.preimage_minimalObstructions]
      change β.complement.complement ∈ Order.minimalObstructions C
      rw [complement_complement, ← basis_def]
      exact hβ
    have hirr : β.complement.IsSumIrreducible := h β.complement hmem
    rwa [← isSkewIrreducible_complement_iff, complement_complement] at hirr
  · intro h α hα
    rw [basis_def, ← complementOrderIso.preimage_minimalObstructions] at hα
    have hirr : α.complement.IsSkewIrreducible := h α.complement hα
    rwa [isSkewIrreducible_complement_iff] at hirr

/-- The *sum-closure* of a set `X` of permutations: all permutations whose sum-irreducible
components each embed in some element of `X`. -/
def sumClosure (X : Set PatternPerm) : Set PatternPerm :=
  {π : PatternPerm | ∀ α ∈ π.sumComponents, ∃ τ ∈ X, α ≤ τ}

theorem sumClosure_def (X : Set PatternPerm) :
    sumClosure X = {π : PatternPerm | ∀ α ∈ π.sumComponents, ∃ τ ∈ X, α ≤ τ} := by rfl

@[simp, grind =] theorem mem_sumClosure_iff {X : Set PatternPerm} {π : PatternPerm} :
    π ∈ sumClosure X ↔ ∀ α ∈ π.sumComponents, ∃ τ ∈ X, α ≤ τ := by rfl

private lemma exists_le_of_le_directSumList {α : PatternPerm} (hα : α.IsSumIrreducible) :
    ∀ (hd : PatternPerm) (tl : List PatternPerm),
      α ≤ directSumList hd tl → ∃ β ∈ hd :: tl, α ≤ β
  | hd, [], hle => by
      rw [directSumList_nil] at hle
      exact ⟨hd, List.mem_cons_self, hle⟩
  | hd, b :: tl, hle => by
      rw [directSumList_cons] at hle
      rcases le_of_le_directSum_of_isSumIrreducible hα hle with h1 | h2
      · exact ⟨hd, List.mem_cons_self, h1⟩
      · obtain ⟨β, hβ, hαβ⟩ := exists_le_of_le_directSumList hα b tl h2
        exact ⟨β, List.mem_cons_of_mem hd hβ, hαβ⟩

private lemma mem_sumComponents_exists_le_of_le {σ π : PatternPerm} (hle : σ ≤ π)
    {α : PatternPerm} (hα : α ∈ σ.sumComponents) :
    ∃ β ∈ π.sumComponents, α ≤ β := by
  have hα_irr : α.IsSumIrreducible := isSumIrreducible_of_mem_sumComponents hα
  have hα_π : α ≤ π := (mem_sumComponents_le hα).trans hle
  rw [← directSumList_sumComponents π] at hα_π
  obtain ⟨β, hβ, hαβ⟩ := exists_le_of_le_directSumList hα_irr
    (π.sumComponents.head (sumComponents_ne_nil π)) π.sumComponents.tail hα_π
  rw [List.cons_head_tail] at hβ
  exact ⟨β, hβ, hαβ⟩

/-- The sum-closure of any set `X` is a permutation class. -/
theorem isPermClass_sumClosure (X : Set PatternPerm) : IsPermClass (sumClosure X) := by
  intro σ π hle hπ
  refine mem_sumClosure_iff.mpr fun α hα ↦ ?_
  obtain ⟨β, hβ, hαβ⟩ := mem_sumComponents_exists_le_of_le hle hα
  obtain ⟨τ, hτ, hβτ⟩ := mem_sumClosure_iff.mp hπ β hβ
  exact ⟨τ, hτ, hαβ.trans hβτ⟩

/-- The sum-closure of any set `X` is sum-closed. -/
theorem isSumClosed_sumClosure (X : Set PatternPerm) : IsSumClosed (sumClosure X) := by
  intro σ τ hσ hτ
  refine mem_sumClosure_iff.mpr fun α hα ↦ ?_
  rw [sumComponents_directSum, List.mem_append] at hα
  exact hα.elim (mem_sumClosure_iff.mp hσ α) (mem_sumClosure_iff.mp hτ α)

/-- Every set `X` is contained in its sum-closure. -/
theorem subset_sumClosure (X : Set PatternPerm) : X ⊆ sumClosure X :=
  fun π hπ ↦ mem_sumClosure_iff.mpr fun _ hα ↦ ⟨π, hπ, mem_sumComponents_le hα⟩

private lemma directSumList_mem_of_isSumClosed {C : Set PatternPerm} (hsum : IsSumClosed C) :
    ∀ (hd : PatternPerm) (tl : List PatternPerm),
      (∀ α ∈ hd :: tl, α ∈ C) → directSumList hd tl ∈ C
  | hd, [], hcons => by
      rw [directSumList_nil]
      exact hcons hd List.mem_cons_self
  | hd, b :: tl, hcons => by
      rw [directSumList_cons]
      exact hsum (hcons hd List.mem_cons_self)
        (directSumList_mem_of_isSumClosed hsum b tl
          (fun c hc ↦ hcons c (List.mem_cons_of_mem hd hc)))

/-- `sumClosure X` is the smallest sum-closed permutation class containing `X`. -/
theorem sumClosure_minimal {X C : Set PatternPerm} (hC : IsPermClass C)
    (hsum : IsSumClosed C) (hXC : X ⊆ C) : sumClosure X ⊆ C := by
  intro π hπ
  have hall : ∀ α ∈ π.sumComponents, α ∈ C := fun α hα ↦ by
    obtain ⟨τ, hτX, hατ⟩ := mem_sumClosure_iff.mp hπ α hα
    exact hC hατ (hXC hτX)
  rw [← directSumList_sumComponents π]
  refine directSumList_mem_of_isSumClosed hsum _ _ ?_
  rwa [List.cons_head_tail]

end SumDecompositionAndClosure

/-! ### 3. Relative Wilf-equivalence and Wilf collapse -/

section WilfCollapse

/-- Two permutations `α` and `β` are *Wilf-equivalent in `C`* (`α ≡_C β`) when the subclasses
`C ∩ Av({α})` and `C ∩ Av({β})` are rank-equinumerous. -/
def IsWilfEquivIn (C : Set PatternPerm) (α β : PatternPerm) : Prop :=
  IsRankEquinumerous (C ∩ avoidsClass {α}) (C ∩ avoidsClass {β})

theorem isWilfEquivIn_def (C : Set PatternPerm) (α β : PatternPerm) :
    IsWilfEquivIn C α β ↔
      IsRankEquinumerous (C ∩ avoidsClass {α}) (C ∩ avoidsClass {β}) := by rfl

@[simp, grind =] theorem isWilfEquivIn_iff {C : Set PatternPerm} {α β : PatternPerm} :
    IsWilfEquivIn C α β ↔
      ∀ n : ℕ, growthFn (C ∩ avoidsClass {α}) n = growthFn (C ∩ avoidsClass {β}) n :=
  isRankEquinumerous_iff

@[refl] theorem IsWilfEquivIn.refl (C : Set PatternPerm) (α : PatternPerm) :
    IsWilfEquivIn C α α := fun _ _ ↦ rfl

@[symm] theorem IsWilfEquivIn.symm {C : Set PatternPerm} {α β : PatternPerm}
    (h : IsWilfEquivIn C α β) : IsWilfEquivIn C β α := fun n hn ↦ (h n hn).symm

@[trans] theorem IsWilfEquivIn.trans {C : Set PatternPerm} {α β γ : PatternPerm}
    (h₁ : IsWilfEquivIn C α β) (h₂ : IsWilfEquivIn C β γ) : IsWilfEquivIn C α γ :=
  fun n hn ↦ (h₁ n hn).trans (h₂ n hn)

/-- In the class `Set.univ` of all permutations, `IsWilfEquivIn Set.univ` agrees with
`PatternPerm.IsWilfEquivalent`. -/
theorem isWilfEquivIn_univ_iff (α β : PatternPerm) :
    IsWilfEquivIn Set.univ α β ↔ IsWilfEquivalent α β := by
  rw [isWilfEquivIn_iff, isWilfEquivalent_def]
  have hcard : ∀ (σ : PatternPerm) (n : ℕ) (hn : 0 < n),
      growthFn (Set.univ ∩ avoidsClass {σ}) n =
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ)).card := by
    intro σ n hn
    rw [growthFn_def]
    refine Finset.card_bij (fun π hπ ↦ sizeEquiv n hn ⟨π, (mem_classSlice_iff.mp hπ).1⟩)
      (fun π hπ ↦ ?_) (fun π₁ h₁ π₂ h₂ heq ↦ ?_) (fun ω hω ↦ ?_)
    · obtain ⟨hsz, _, hav⟩ := mem_classSlice_iff.mp hπ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_le_ofPerm hn]
      have hof : ofPerm hn (sizeEquiv n hn ⟨π, hsz⟩) = π :=
        congrArg Subtype.val ((sizeEquiv n hn).symm_apply_apply ⟨π, hsz⟩)
      rw [hof]
      exact mem_avoidsClass_iff.mp hav σ rfl
    · exact congrArg Subtype.val ((sizeEquiv n hn).injective heq)
    · refine ⟨ofPerm hn ω, mem_classSlice_iff.mpr ⟨rfl, Set.mem_univ _,
        mem_avoidsClass_iff.mpr fun τ hτ hle ↦ ?_⟩, sizeEquiv_ofPerm hn ω⟩
      subst hτ
      have hav := (Finset.mem_filter.mp hω).2
      rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_le_ofPerm hn] at hav
      exact hav hle
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [← hcard α n hn, ← hcard β n hn]; exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [hcard α n hn, hcard β n hn]; exact h n

/-- Any two permutations `α, β ∈ C` that are Wilf-equivalent in `C` have equal size. -/
theorem size_eq_of_isWilfEquivIn {C : Set PatternPerm} {α β : PatternPerm}
    (hα : α ∈ C) (hβ : β ∈ C) (hw : IsWilfEquivIn C α β) : α.size = β.size := by
  have hle : ∀ {x y : PatternPerm}, x ∈ C → IsWilfEquivIn C x y → x.size ≤ y.size →
      x.size = y.size := fun {x y} hx hxy hsz ↦ by
    by_contra hne
    have hlt : x.size < y.size := lt_of_le_of_ne hsz hne
    have hx_mem : x ∈ classSlice C x.size := mem_classSlice_iff.mpr ⟨rfl, hx⟩
    have herase : classSlice (C ∩ avoidsClass {x}) x.size = (classSlice C x.size).erase x := by
      ext π
      simp only [mem_classSlice_iff, Set.mem_inter_iff, mem_avoidsClass_iff,
        Set.mem_singleton_iff, forall_eq, Finset.mem_erase]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun heq ↦ h3 (heq ▸ le_rfl), h1, h2⟩,
        fun ⟨hne', h1, h2⟩ ↦
          ⟨h1, h2, fun hle' ↦ hne' (eq_of_le_of_size_le hle' (h1 ▸ le_rfl)).symm⟩⟩
    have hy_all : classSlice (C ∩ avoidsClass {y}) x.size = classSlice C x.size := by
      ext π
      simp only [mem_classSlice_iff, Set.mem_inter_iff, mem_avoidsClass_iff,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hle' ↦ not_le_of_gt hlt (h1 ▸ size_le_of_le hle')⟩⟩
    have hge := isWilfEquivIn_iff.mp hxy x.size
    rw [growthFn_def, growthFn_def, herase, hy_all, Finset.card_erase_of_mem hx_mem] at hge
    have hpos : 0 < (classSlice C x.size).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    omega
  rcases le_total α.size β.size with h | h
  · exact hle hα hw h
  · exact (hle hβ hw.symm h).symm

/-- Every order automorphism of `PatternPerm` preserves permutation size. -/
theorem size_orderIso_apply (φ : PatternPerm ≃o PatternPerm) (π : PatternPerm) :
    (φ π).size = π.size := by
  have hle : ∀ (ψ : PatternPerm ≃o PatternPerm) (σ : PatternPerm), σ.size ≤ (ψ σ).size := by
    intro ψ σ
    induction hsz : σ.size generalizing σ with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (ψ σ).size_pos
      · have h1lt : 1 < σ.size := by omega
        let S : Finset (Fin σ.size) := Finset.univ.erase ⟨0, σ.size_pos⟩
        have hScard : S.card = n := by simp [S, hsz]
        have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hn)
        let τ := σ.subperm S hSne
        have hτsz : τ.size = n := by rw [size_subperm, hScard]
        have hlt : ψ τ < ψ σ :=
          ψ.lt_iff_lt.mpr (lt_iff_le_and_size_lt.mpr ⟨σ.subperm_le S hSne, by omega⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih τ hτsz) (size_lt_of_lt hlt))
  exact le_antisymm (by simpa using hle φ.symm (φ π)) (hle φ π)

/-- If a collection `C` of permutations is invariant under an order automorphism `φ` of
`PatternPerm`, then `α` and `φ α` are Wilf-equivalent in `C` for every `α : PatternPerm`. -/
theorem isWilfEquivIn_of_orderIso {C : Set PatternPerm} (φ : PatternPerm ≃o PatternPerm)
    (hC : ∀ π, φ π ∈ C ↔ π ∈ C) (α : PatternPerm) : IsWilfEquivIn C α (φ α) := by
  rw [isWilfEquivIn_iff]
  intro n
  rw [growthFn_def, growthFn_def]
  refine Finset.card_bij (fun π _ ↦ φ π) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ φ.injective h) (fun σ hσ ↦ ?_)
  · obtain ⟨hsz, hπC, hav⟩ := mem_classSlice_iff.mp hπ
    refine mem_classSlice_iff.mpr ⟨(size_orderIso_apply φ π).trans hsz, (hC π).mpr hπC, ?_⟩
    refine mem_avoidsClass_iff.mpr fun τ hτ ↦ ?_
    rw [Set.mem_singleton_iff] at hτ
    subst τ
    rw [φ.le_iff_le]
    exact mem_avoidsClass_iff.mp hav α rfl
  · obtain ⟨hsz, hσC, hav⟩ := mem_classSlice_iff.mp hσ
    refine ⟨φ.symm σ, mem_classSlice_iff.mpr ⟨?_, ?_, ?_⟩, φ.apply_symm_apply σ⟩
    · rw [size_orderIso_apply φ.symm σ, hsz]
    · exact (hC (φ.symm σ)).mp (by simpa using hσC)
    · refine mem_avoidsClass_iff.mpr fun τ hτ hle ↦ ?_
      rw [Set.mem_singleton_iff] at hτ
      subst τ
      exact mem_avoidsClass_iff.mp hav (φ α) rfl (by simpa using φ.monotone hle)

/-- Setoid of relative Wilf-equivalence `IsWilfEquivIn C` restricted to `classSlice C n`. -/
def wilfSetoid (C : Set PatternPerm) (n : ℕ) : Setoid (classSlice C n) where
  r x y := IsWilfEquivIn C x.val y.val
  iseqv := ⟨fun x ↦ IsWilfEquivIn.refl C x.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =] theorem wilfSetoid_rel_iff {C : Set PatternPerm} {n : ℕ}
    {x y : classSlice C n} : (wilfSetoid C n).r x y ↔ IsWilfEquivIn C x.val y.val := by rfl

/-- Number `w_n` of relative Wilf-equivalence classes formed by the permutations of size `n`
in `C`. -/
noncomputable def wilfClassCount (C : Set PatternPerm) (n : ℕ) : ℕ :=
  @Fintype.card (Quotient (wilfSetoid C n))
    (@Quotient.fintype _ _ (wilfSetoid C n) (Classical.decRel _))

theorem wilfClassCount_def (C : Set PatternPerm) (n : ℕ) :
    wilfClassCount C n =
      @Fintype.card (Quotient (wilfSetoid C n))
        (@Quotient.fintype _ _ (wilfSetoid C n) (Classical.decRel _)) := by rfl

/-- The number of Wilf classes at size `n` never exceeds `growthFn C n`. -/
theorem wilfClassCount_le_growthFn (C : Set PatternPerm) (n : ℕ) :
    wilfClassCount C n ≤ growthFn C n := by
  let fq : Fintype (Quotient (wilfSetoid C n)) :=
    @Quotient.fintype _ _ (wilfSetoid C n) (Classical.decRel _)
  rw [wilfClassCount_def]
  calc
    @Fintype.card (Quotient (wilfSetoid C n)) fq ≤ Fintype.card (classSlice C n) :=
      @Fintype.card_le_of_surjective _ _ _ fq (Quotient.mk (wilfSetoid C n))
        Quotient.mk_surjective
    _ = growthFn C n := by rw [Fintype.card_coe, growthFn_def]

/-- At size `n`, `0 < wilfClassCount C n` if and only if `0 < growthFn C n`. -/
@[simp, grind =] theorem wilfClassCount_pos_iff {C : Set PatternPerm} {n : ℕ} :
    0 < wilfClassCount C n ↔ 0 < growthFn C n := by
  classical
  rw [wilfClassCount_def, growthFn_def]
  let fq : Fintype (Quotient (wilfSetoid C n)) := Quotient.fintype (wilfSetoid C n)
  rw [@Fintype.card_pos_iff _ fq, Finset.card_pos]
  exact ⟨fun ⟨q⟩ ↦ Quotient.inductionOn q fun x ↦ ⟨x.val, x.property⟩,
    fun ⟨π, hπ⟩ ↦ ⟨Quotient.mk _ ⟨π, hπ⟩⟩⟩

/-- A class `C` exhibits a *Wilf collapse* when `C_n` is eventually nonempty (`c_n > 0` for large
`n`, ruling out degenerate `0 = o(0)` on finite classes) and `w_n = o(c_n)` as `n → ∞`. -/
def HasWilfCollapse (C : Set PatternPerm) : Prop :=
  (∀ᶠ n in atTop, 0 < growthFn C n) ∧
    (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop] (fun n : ℕ ↦ (growthFn C n : ℝ))

theorem hasWilfCollapse_def (C : Set PatternPerm) :
    HasWilfCollapse C ↔
      (∀ᶠ n in atTop, 0 < growthFn C n) ∧
        (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop] (fun n : ℕ ↦ (growthFn C n : ℝ)) := by
  rfl

@[simp, grind =] theorem hasWilfCollapse_iff {C : Set PatternPerm} :
    HasWilfCollapse C ↔
      (∀ᶠ n in atTop, 0 < growthFn C n) ∧
        (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop] (fun n : ℕ ↦ (growthFn C n : ℝ)) := by
  rfl

/-- A class `C` exhibits an *exponential Wilf collapse* when `C_n` is eventually nonempty and
there exists `r ∈ (0, 1)` such that `w_n = o(r^n c_n)` as `n → ∞`. -/
def HasExpWilfCollapse (C : Set PatternPerm) : Prop :=
  (∀ᶠ n in atTop, 0 < growthFn C n) ∧
    ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ r ^ n * (growthFn C n : ℝ))

theorem hasExpWilfCollapse_def (C : Set PatternPerm) :
    HasExpWilfCollapse C ↔
      (∀ᶠ n in atTop, 0 < growthFn C n) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop]
            (fun n : ℕ ↦ r ^ n * (growthFn C n : ℝ)) := by rfl

@[simp, grind =] theorem hasExpWilfCollapse_iff {C : Set PatternPerm} :
    HasExpWilfCollapse C ↔
      (∀ᶠ n in atTop, 0 < growthFn C n) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop]
            (fun n : ℕ ↦ r ^ n * (growthFn C n : ℝ)) := by rfl

/-- Allowing `0 ≤ r < 1` in `HasExpWilfCollapse` is equivalent to `r ∈ (0, 1)`. -/
theorem hasExpWilfCollapse_iff_nonneg {C : Set PatternPerm} :
    HasExpWilfCollapse C ↔
      (∀ᶠ n in atTop, 0 < growthFn C n) ∧
        ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
          (fun n : ℕ ↦ (wilfClassCount C n : ℝ)) =o[atTop]
            (fun n : ℕ ↦ r ^ n * (growthFn C n : ℝ)) := by
  rw [hasExpWilfCollapse_iff]
  refine and_congr_right fun hpos ↦
    ⟨fun ⟨r, hr, ho⟩ ↦ ⟨r, hr.1.le, hr.2, ho⟩, fun ⟨r, hr0, hr1, ho⟩ ↦ ?_⟩
  rcases hr0.eq_or_lt with rfl | hr_pos
  · exfalso
    have hev := (ho.def one_pos).and (hpos.and (eventually_gt_atTop 0))
    obtain ⟨n, hn_le, hc_pos, hn_pos⟩ := hev.exists
    have hw_pos : (0 : ℝ) < (wilfClassCount C n : ℝ) :=
      Nat.cast_pos.mpr (wilfClassCount_pos_iff.mpr hc_pos)
    have hnorm : ‖(wilfClassCount C n : ℝ)‖ = (wilfClassCount C n : ℝ) :=
      Real.norm_of_nonneg (Nat.cast_nonneg _)
    rw [hnorm, zero_pow hn_pos.ne', zero_mul, norm_zero, mul_zero] at hn_le
    linarith
  · exact ⟨r, ⟨hr_pos, hr1⟩, ho⟩

/-- Every class with an exponential Wilf collapse exhibits a Wilf collapse. -/
theorem HasExpWilfCollapse.hasWilfCollapse {C : Set PatternPerm} (h : HasExpWilfCollapse C) :
    HasWilfCollapse C := by
  obtain ⟨hpos, r, ⟨hr0, hr1⟩, ho⟩ := hasExpWilfCollapse_iff.mp h
  refine hasWilfCollapse_iff.mpr ⟨hpos, ho.trans_isBigO (IsBigO.of_bound 1 ?_)⟩
  filter_upwards with n
  have h1 : ‖r ^ n * (growthFn C n : ℝ)‖ = r ^ n * (growthFn C n : ℝ) :=
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le n) (Nat.cast_nonneg _))
  have h2 : ‖(growthFn C n : ℝ)‖ = (growthFn C n : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  rw [h1, h2, one_mul]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ hr0.le hr1.le)

/-- Any class exhibiting a Wilf collapse necessarily has an unbounded growth function. -/
theorem not_bddAbove_growthFn_of_hasWilfCollapse {C : Set PatternPerm} (h : HasWilfCollapse C) :
    ¬ BddAbove (Set.range (growthFn C)) := by
  rintro ⟨M, hM⟩
  have h' := hasWilfCollapse_iff.mp h
  have hε : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  obtain ⟨n, hpos, hle⟩ := (h'.1.and (h'.2.def hε)).exists
  have hw1 : (1 : ℝ) ≤ (wilfClassCount C n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (wilfClassCount_pos_iff.mpr hpos)
  have hcM : (growthFn C n : ℝ) ≤ M := by exact_mod_cast hM ⟨n, rfl⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
  have hposM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hmul : (1 : ℝ) * ((M : ℝ) + 1) ≤ (growthFn C n : ℝ) :=
    calc
      (1 : ℝ) * ((M : ℝ) + 1) ≤ (wilfClassCount C n : ℝ) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hw1 hposM.le
      _ ≤ (1 / ((M : ℝ) + 1) * (growthFn C n : ℝ)) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hle hposM.le
      _ = (growthFn C n : ℝ) := by field_simp
  linarith

/-- No finite collection of permutations exhibits a Wilf collapse. -/
theorem not_hasWilfCollapse_of_finite {C : Set PatternPerm} (hfin : C.Finite) :
    ¬ HasWilfCollapse C := by
  intro hw
  apply not_bddAbove_growthFn_of_hasWilfCollapse hw
  refine ⟨hfin.toFinset.card, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [growthFn_def]
  exact Finset.card_le_card fun π hπ ↦ hfin.mem_toFinset.mpr (mem_classSlice_iff.mp hπ).2

/-- The class `Av({21})` of increasing permutations does not exhibit a Wilf collapse. -/
theorem not_hasWilfCollapse_avoids_perm21 : ¬ HasWilfCollapse (avoidsClass {perm21}) := by
  intro hw
  apply not_bddAbove_growthFn_of_hasWilfCollapse hw
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [growthFn_def]
    have hsub : classSlice (avoidsClass {perm21}) n ⊆ {increasingPerm n hn} := by
      intro π hπ
      obtain ⟨hsz, hav⟩ := mem_classSlice_iff.mp hπ
      have hnp21 : ¬ perm21 ≤ π := mem_avoidsClass_iff.mp hav perm21 rfl
      have hdes0 : π.des = 0 := by
        by_contra hne
        exact hnp21 ((des_pos_iff_perm21_le π).mp (Nat.pos_of_ne_zero hne))
      rw [Finset.mem_singleton, (des_eq_zero_iff_eq_increasingPerm π).mp hdes0]
      subst hsz; rfl
    exact Finset.card_le_one.mpr fun a ha b hb ↦
      (Finset.mem_singleton.mp (hsub ha)).trans (Finset.mem_singleton.mp (hsub hb)).symm

end WilfCollapse

/-! ### 4. Skew-merged permutations and open Wilf-collapse conjectures -/

section SkewMergedAndConjectures

/-- A permutation `π` is *skew-merged* when its positions partition into a strictly increasing
subsequence and a strictly decreasing subsequence. -/
def IsSkewMerged (π : PatternPerm) : Prop :=
  ∃ S : Finset (Fin π.size),
    (∀ ⦃i j : Fin π.size⦄, i ∈ S → j ∈ S → i < j → π.perm i < π.perm j) ∧
    (∀ ⦃i j : Fin π.size⦄, i ∉ S → j ∉ S → i < j → π.perm j < π.perm i)

theorem isSkewMerged_def (π : PatternPerm) :
    π.IsSkewMerged ↔
      ∃ S : Finset (Fin π.size),
        (∀ ⦃i j : Fin π.size⦄, i ∈ S → j ∈ S → i < j → π.perm i < π.perm j) ∧
        (∀ ⦃i j : Fin π.size⦄, i ∉ S → j ∉ S → i < j → π.perm j < π.perm i) := by rfl

@[simp, grind =] theorem isSkewMerged_iff (π : PatternPerm) :
    π.IsSkewMerged ↔
      ∃ S : Finset (Fin π.size),
        (∀ ⦃i j : Fin π.size⦄, i ∈ S → j ∈ S → i < j → π.perm i < π.perm j) ∧
        (∀ ⦃i j : Fin π.size⦄, i ∉ S → j ∉ S → i < j → π.perm j < π.perm i) := by rfl

/-- Computable decidability of `PatternPerm.IsSkewMerged`. -/
instance instDecidableIsSkewMerged (π : PatternPerm) : Decidable π.IsSkewMerged :=
  decidable_of_iff (∃ S : Finset (Fin π.size),
    (∀ i j : Fin π.size, i ∈ S → j ∈ S → i < j → π.perm i < π.perm j) ∧
    (∀ i j : Fin π.size, i ∉ S → j ∉ S → i < j → π.perm j < π.perm i))
    (isSkewMerged_iff π).symm

/-- Being skew-merged is inherited downward under pattern containment. -/
theorem IsSkewMerged.anti {σ π : PatternPerm} (hπ : π.IsSkewMerged) (hle : σ ≤ π) :
    σ.IsSkewMerged := by
  obtain ⟨f⟩ := hle
  obtain ⟨S, hinc, hdec⟩ := (isSkewMerged_iff π).mp hπ
  refine (isSkewMerged_iff σ).mpr ⟨Finset.univ.filter (fun i : Fin σ.size ↦ f i ∈ S),
    fun i j hi hj hij ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · exact (f.perm_apply_lt_iff i j).mp
      (hinc (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 (f.strictMono hij))
  · have hfi : f i ∉ S := fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    have hfj : f j ∉ S := fun hm ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact (f.perm_apply_lt_iff j i).mp (hdec hfi hfj (f.strictMono hij))

/-- The permutation class of all skew-merged permutations. -/
def skewMergedClass : Set PatternPerm := {π : PatternPerm | π.IsSkewMerged}

theorem skewMergedClass_def : skewMergedClass = {π : PatternPerm | π.IsSkewMerged} := by rfl

@[simp, grind =] theorem mem_skewMergedClass_iff {π : PatternPerm} :
    π ∈ skewMergedClass ↔ π.IsSkewMerged := by rfl

/-- The skew-merged permutations form a permutation class. -/
theorem isPermClass_skewMergedClass : IsPermClass skewMergedClass :=
  fun _ _ hle hπ ↦ (mem_skewMergedClass_iff.mp hπ).anti hle

/-- Open question of Albert, Jelínek, and Opler (2019), Question 5.1 (first part):
whether the permutation class `Av({321})` of `321`-avoiding permutations exhibits a Wilf
collapse. -/
def Av321WilfCollapseConjecture : Prop :=
  HasWilfCollapse (avoidsClass {perm321})

theorem av321WilfCollapseConjecture_def :
    Av321WilfCollapseConjecture ↔ HasWilfCollapse (avoidsClass {perm321}) := by rfl

/-- Open question of Albert, Jelínek, and Opler (2019), Question 5.1 (second part):
whether the permutation class of skew-merged permutations exhibits a Wilf collapse. -/
def SkewMergedWilfCollapseConjecture : Prop :=
  HasWilfCollapse skewMergedClass

theorem skewMergedWilfCollapseConjecture_def :
    SkewMergedWilfCollapseConjecture ↔ HasWilfCollapse skewMergedClass := by rfl

/-- Conditional consequence: under `Av321WilfCollapseConjecture`, `avoidsClass {perm321}` has an
unbounded growth function and `wilfClassCount` is `o(growthFn)`. -/
theorem hasWilfCollapse_avoids_perm321_of_conjecture (h : Av321WilfCollapseConjecture) :
    HasWilfCollapse (avoidsClass {perm321}) ∧
      ¬ BddAbove (Set.range (growthFn (avoidsClass {perm321}))) := by
  have h' := av321WilfCollapseConjecture_def.mp h
  exact ⟨h', not_bddAbove_growthFn_of_hasWilfCollapse h'⟩

/-- Conditional consequence: under `SkewMergedWilfCollapseConjecture`, `skewMergedClass` has an
unbounded growth function and `wilfClassCount` is `o(growthFn)`. -/
theorem hasWilfCollapse_skewMergedClass_of_conjecture (h : SkewMergedWilfCollapseConjecture) :
    HasWilfCollapse skewMergedClass ∧
      ¬ BddAbove (Set.range (growthFn skewMergedClass)) := by
  have h' := skewMergedWilfCollapseConjecture_def.mp h
  exact ⟨h', not_bddAbove_growthFn_of_hasWilfCollapse h'⟩

/-- Concrete non-vacuity and separation witnesses for `IsWilfEquivIn`, `sumComponents`, and
`IsSkewMerged`. -/
theorem wilfCollapse_witnesses :
    IsWilfEquivIn Set.univ perm1243 perm2143 ∧
      (perm21.directSum perm1).sumComponents = [perm21, perm1] ∧
      perm321.IsSkewMerged ∧ perm123.IsSkewMerged ∧
      ¬ perm3412.IsSkewMerged ∧ ¬ perm2143.IsSkewMerged := by
  refine ⟨(isWilfEquivIn_univ_iff perm1243 perm2143).mpr isWilfEquivalent_perm1243_perm2143, ?_,
    by decide, by decide, by decide, by decide⟩
  rw [sumComponents_directSum, sumComponents_of_isSumIrreducible (by decide),
    sumComponents_of_isSumIrreducible isSumIrreducible_perm1, List.singleton_append]

end SkewMergedAndConjectures

end PatternPerm
