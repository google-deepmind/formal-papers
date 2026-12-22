module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Discrete Fair Division: Additive Valuations, EF1, Maximin Share, and Invariance

Foundational discrete fair division of indivisible items over arbitrary agent index types `ι`
and item types `α`: additive, nonnegative, binary, bi-valued, and tri-valued set valuations;
allocations, envy, EF1-envy, and EF1 (Lipton–Markakis–Mossel–Saberi 2004); bundle minima,
maximin share (Budish 2011), $\alpha$-MMS, exact MMS, attainment, and existence for identical
valuations and two agents; constant-shift and nonnegative-scaling invariance over
uniform-cardinality bundles; and finite separation and sharpness witnesses.

## Main declarations

- `GameTheory.IsAdditiveOn`, `GameTheory.IsNonnegOn`, `GameTheory.IsBinaryValuationOn`,
  `GameTheory.IsBiValuedValuationOn`, `GameTheory.IsTriValuedValuationOn`: valuation predicates
  and additive calculus.
- `GameTheory.IsAllocationOn`, `GameTheory.EnviesOn`, `GameTheory.EF1EnviesOn`,
  `GameTheory.IsEF1On`: allocations, envy, `isEF1On_iff_not_ef1EnviesOn`, `IsEF1On.of_not_enviesOn`.
- `GameTheory.bundleMin`, `GameTheory.maximinShare`, `GameTheory.IsAlphaMMS`, `GameTheory.IsMMS`:
  maximin share threshold, `exists_mem_maximinShare_eq`, `exists_isMMS_of_identical`, and
  `exists_isMMS_fin2_of_isAdditiveOn`.
- `GameTheory.shiftedVal`, `GameTheory.isEF1On_of_shift_const`,
  `GameTheory.maximinShare_shift_const`, `GameTheory.isMMS_of_shift_const`,
  `GameTheory.maximinShare_smul`, `GameTheory.isMMS_of_nonneg_scale`: invariance theorems.
- Concrete witness theorems on `Fin 2`, `Fin 3`, `Fin 4`, and `Fin 5`.

## References

* Hannaneh Akrami, Siyue Liu, Roshan Raj, László A. Végh, *Matroids are Equitable*,
  arXiv:2507.12100 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Function

namespace GameTheory

private def twoVec {β : Type*} (x₀ x₁ : β) : Fin 2 → β :=
  fun i ↦ if i.val = 0 then x₀ else x₁

private lemma twoVec_zero {β : Type*} (x₀ x₁ : β) : twoVec x₀ x₁ 0 = x₀ := rfl

private lemma twoVec_one {β : Type*} (x₀ x₁ : β) : twoVec x₀ x₁ 1 = x₁ := rfl

private lemma twoVec_mk0 {β : Type*} (x₀ x₁ : β) (h) : twoVec x₀ x₁ ⟨0, h⟩ = x₀ := rfl

private lemma twoVec_mk1 {β : Type*} (x₀ x₁ : β) (h) : twoVec x₀ x₁ ⟨1, h⟩ = x₁ := rfl

private def threeVec {β : Type*} (x₀ x₁ x₂ : β) : Fin 3 → β :=
  fun i ↦ if i.val = 0 then x₀ else if i.val = 1 then x₁ else x₂

private lemma threeVec_zero {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 0 = x₀ := rfl

private lemma threeVec_one {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 1 = x₁ := rfl

private lemma threeVec_two {β : Type*} (x₀ x₁ x₂ : β) : threeVec x₀ x₁ x₂ 2 = x₂ := rfl

private lemma threeVec_mk0 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨0, h⟩ = x₀ := rfl

private lemma threeVec_mk1 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨1, h⟩ = x₁ := rfl

private lemma threeVec_mk2 {β : Type*} (x₀ x₁ x₂ : β) (h) :
    threeVec x₀ x₁ x₂ ⟨2, h⟩ = x₂ := rfl

/-! ### Valuation predicates and additive calculus -/

section Valuations

variable {α : Type*}

/-- A set function `v : Set α → ℝ` is additive on ground set `E` if every finite subset
`S ⊆ E` has value equal to the sum of its singleton values. -/
def IsAdditiveOn (E : Set α) (v : Set α → ℝ) : Prop :=
  ∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g}

/-- Definitional equality for `IsAdditiveOn`. -/
theorem isAdditiveOn_def (E : Set α) (v : Set α → ℝ) :
    IsAdditiveOn E v =
      (∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g}) := (rfl)

/-- Characterization of `IsAdditiveOn`. -/
theorem isAdditiveOn_iff {E : Set α} {v : Set α → ℝ} :
    IsAdditiveOn E v ↔ ∀ ⦃S⦄, S ⊆ E → ∀ (hS : S.Finite), v S = ∑ g ∈ hS.toFinset, v {g} :=
  Iff.rfl

/-- An additive valuation on `E` assigns value `0` to the empty bundle. -/
theorem IsAdditiveOn.empty {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) : v ∅ = 0 := by
  have h := hv (Set.empty_subset E) Set.finite_empty
  simpa using h

/-- For any finite set `S : Finset α` contained in `E`, an additive valuation `v` on `E`
satisfies `v S = ∑ g ∈ S, v {g}`. -/
theorem IsAdditiveOn.sum_eq_finset {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Finset α} (hSE : (S : Set α) ⊆ E) :
    v (S : Set α) = ∑ g ∈ S, v {g} := by
  rw [hv hSE S.finite_toSet, Finset.finite_toSet_toFinset]

/-- Additivity on disjoint finite subsets `S, T ⊆ E`. -/
theorem IsAdditiveOn.union {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S T : Set α} (hSE : S ⊆ E) (hTE : T ⊆ E) (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) :
    v (S ∪ T) = v S + v T := by
  classical
  have hST : (S ∪ T).Finite := hS.union hT
  have hdisjF : Disjoint hS.toFinset hT.toFinset := by
    refine Finset.disjoint_left.mpr fun g hgS hgT ↦ ?_
    exact Set.disjoint_left.mp hdisj (hS.mem_toFinset.mp hgS) (hT.mem_toFinset.mp hgT)
  rw [hv (Set.union_subset hSE hTE) hST, hv hSE hS, hv hTE hT,
    Set.Finite.toFinset_union hS hT hST, Finset.sum_union hdisjF]

/-- Removing a good `g ∈ S` from a finite subset `S ⊆ E` subtracts its singleton value. -/
theorem IsAdditiveOn.sdiff_singleton {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) {g : α} (hg : g ∈ S) :
    v (S \ {g}) = v S - v {g} := by
  have hdisj : Disjoint (S \ {g}) {g} := Set.disjoint_sdiff_left
  have hunion : (S \ {g}) ∪ {g} = S :=
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hg)
  have hadd := hv.union (Set.sdiff_subset.trans hSE) (Set.singleton_subset_iff.mpr (hSE hg))
    hS.sdiff (Set.finite_singleton g) hdisj
  rw [hunion] at hadd
  linarith

/-- Inserting a fresh good `g ∈ E \ S` into a finite subset `S ⊆ E` adds its singleton value. -/
theorem IsAdditiveOn.insert_of_notMem {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) {g : α} (hgE : g ∈ E) (hgS : g ∉ S) :
    v (insert g S) = v {g} + v S := by
  have hdisj : Disjoint ({g} : Set α) S := Set.disjoint_singleton_left.mpr hgS
  rw [← Set.singleton_union]
  exact hv.union (Set.singleton_subset_iff.mpr hgE) hSE (Set.finite_singleton g) hS hdisj

/-- An additive valuation on `E` sums over any finite pairwise-disjoint family of finite subsets
of `E`. -/
theorem IsAdditiveOn.sum_partition {ι : Type*} [Fintype ι] {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) {A : ι → Set α} (hAE : ∀ i, A i ⊆ E)
    (hAfin : ∀ i, (A i).Finite) (hdisj : Pairwise (Disjoint on A)) :
    v (⋃ i, A i) = ∑ i, v (A i) := by
  classical
  have hU : (⋃ i, A i).Finite := Set.finite_iUnion hAfin
  have htoFin : hU.toFinset = Finset.univ.biUnion fun i ↦ (hAfin i).toFinset := by
    ext g
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
  have hdisjF : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i ↦ (hAfin i).toFinset :=
    by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun g hgi hgj ↦ ?_
    exact Set.disjoint_left.mp (hdisj hij)
      ((hAfin i).mem_toFinset.mp hgi) ((hAfin j).mem_toFinset.mp hgj)
  rw [hv (Set.iUnion_subset hAE) hU, htoFin, Finset.sum_biUnion hdisjF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (hv (hAE i) (hAfin i)).symm

/-- Restricting an additive valuation to a subset `F ⊆ E` preserves additivity. -/
theorem IsAdditiveOn.mono {E F : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (hFE : F ⊆ E) :
    IsAdditiveOn F v :=
  fun _ hSF hS ↦ hv (hSF.trans hFE) hS

/-- Scaling an additive valuation by a scalar `s : ℝ` preserves additivity on `E`. -/
theorem IsAdditiveOn.smul {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (s : ℝ) :
    IsAdditiveOn E (fun S ↦ s * v S) := by
  intro S hSE hS
  dsimp only
  rw [hv hSE hS, Finset.mul_sum]

/-- The pointwise sum of two additive valuations on `E` is additive on `E`. -/
theorem IsAdditiveOn.add {E : Set α} {v₁ v₂ : Set α → ℝ}
    (hv₁ : IsAdditiveOn E v₁) (hv₂ : IsAdditiveOn E v₂) :
    IsAdditiveOn E (fun S ↦ v₁ S + v₂ S) := by
  intro S hSE hS
  dsimp only
  rw [hv₁ hSE hS, hv₂ hSE hS, Finset.sum_add_distrib]

/-- The pointwise difference of two additive valuations on `E` is additive on `E`. -/
theorem IsAdditiveOn.sub {E : Set α} {v₁ v₂ : Set α → ℝ}
    (hv₁ : IsAdditiveOn E v₁) (hv₂ : IsAdditiveOn E v₂) :
    IsAdditiveOn E (fun S ↦ v₁ S - v₂ S) := by
  intro S hSE hS
  dsimp only
  rw [hv₁ hSE hS, hv₂ hSE hS, Finset.sum_sub_distrib]

/-- A valuation `v` is nonnegative on `E` if every item in `E` has nonnegative singleton value. -/
def IsNonnegOn (E : Set α) (v : Set α → ℝ) : Prop :=
  ∀ g ∈ E, 0 ≤ v {g}

/-- Definitional equality for `IsNonnegOn`. -/
theorem isNonnegOn_def (E : Set α) (v : Set α → ℝ) :
    IsNonnegOn E v = (∀ g ∈ E, 0 ≤ v {g}) := (rfl)

/-- Logical characterization of `IsNonnegOn`. -/
theorem isNonnegOn_iff {E : Set α} {v : Set α → ℝ} :
    IsNonnegOn E v ↔ ∀ g ∈ E, 0 ≤ v {g} :=
  Iff.rfl

/-- An additive valuation with nonnegative singletons on `E` is nonnegative on finite subsets of
`E`. -/
theorem IsAdditiveOn.nonneg_of_isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) (hnn : IsNonnegOn E v) {S : Set α}
    (hSE : S ⊆ E) (hS : S.Finite) :
    0 ≤ v S := by
  rw [hv hSE hS]
  exact Finset.sum_nonneg fun g hg ↦ hnn g (hSE (hS.mem_toFinset.mp hg))

/-- An additive valuation with nonnegative singletons on `E` is monotone on finite subsets of
`E`. -/
theorem IsAdditiveOn.mono_of_isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) (hnn : IsNonnegOn E v) {S T : Set α}
    (hST : S ⊆ T) (hTE : T ⊆ E) (hT : T.Finite) :
    v S ≤ v T := by
  have hS : S.Finite := hT.subset hST
  have hrem_fin : (T \ S).Finite := hT.subset Set.sdiff_subset
  have hdiff : S ∪ (T \ S) = T := Set.union_sdiff_cancel hST
  have hdisj : Disjoint S (T \ S) := disjoint_sdiff_self_right
  have hunion := hv.union (hST.trans hTE) (Set.sdiff_subset.trans hTE) hS hrem_fin hdisj
  rw [hdiff] at hunion
  have hrem := hv.nonneg_of_isNonnegOn hnn (Set.sdiff_subset.trans hTE) hrem_fin
  linarith

/-- A valuation `v` is binary on `E` if it is additive on `E` and assigns value `0` or `1` to
each item in `E`. -/
def IsBinaryValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1

/-- Definitional equality for `IsBinaryValuationOn`. -/
theorem isBinaryValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsBinaryValuationOn E v = (IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1) := (rfl)

/-- Logical characterization of `IsBinaryValuationOn`. -/
theorem isBinaryValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsBinaryValuationOn E v ↔ IsAdditiveOn E v ∧ ∀ g ∈ E, v {g} = 0 ∨ v {g} = 1 :=
  Iff.rfl

/-- A binary valuation on `E` is additive on `E`. -/
theorem IsBinaryValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- A valuation `v` is bi-valued on `E` if it is additive on `E` and all singleton values on `E`
lie in some two-element set `{a, b}`. -/
def IsBiValuedValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b

/-- Definitional equality for `IsBiValuedValuationOn`. -/
theorem isBiValuedValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsBiValuedValuationOn E v =
      (IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b) := (rfl)

/-- Logical characterization of `IsBiValuedValuationOn`. -/
theorem isBiValuedValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsBiValuedValuationOn E v ↔
      IsAdditiveOn E v ∧ ∃ a b : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b :=
  Iff.rfl

/-- A bi-valued valuation on `E` is additive on `E`. -/
theorem IsBiValuedValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- A valuation `v` is tri-valued on `E` if it is additive on `E` and all singleton values on `E`
lie in some three-element set `{a, b, c}`. -/
def IsTriValuedValuationOn (E : Set α) (v : Set α → ℝ) : Prop :=
  IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c

/-- Definitional equality for `IsTriValuedValuationOn`. -/
theorem isTriValuedValuationOn_def (E : Set α) (v : Set α → ℝ) :
    IsTriValuedValuationOn E v =
      (IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c) := (rfl)

/-- Logical characterization of `IsTriValuedValuationOn`. -/
theorem isTriValuedValuationOn_iff {E : Set α} {v : Set α → ℝ} :
    IsTriValuedValuationOn E v ↔
      IsAdditiveOn E v ∧ ∃ a b c : ℝ, ∀ g ∈ E, v {g} = a ∨ v {g} = b ∨ v {g} = c :=
  Iff.rfl

/-- A tri-valued valuation on `E` is additive on `E`. -/
theorem IsTriValuedValuationOn.isAdditiveOn {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) : IsAdditiveOn E v :=
  hv.1

/-- Every binary valuation on `E` is bi-valued on `E`. -/
theorem IsBinaryValuationOn.isBiValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsBiValuedValuationOn E v :=
  ⟨hv.1, 0, 1, hv.2⟩

/-- Every bi-valued valuation on `E` is tri-valued on `E`. -/
theorem IsBiValuedValuationOn.isTriValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) : IsTriValuedValuationOn E v := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨hadd, a, b, b, fun g hg ↦ ?_⟩
  rcases hab g hg with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Every binary valuation on `E` is tri-valued on `E`. -/
theorem IsBinaryValuationOn.isTriValuedValuationOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsTriValuedValuationOn E v :=
  hv.isBiValuedValuationOn.isTriValuedValuationOn

/-- Every binary valuation on `E` is nonnegative on `E`. -/
theorem IsBinaryValuationOn.isNonnegOn {E : Set α} {v : Set α → ℝ}
    (hv : IsBinaryValuationOn E v) : IsNonnegOn E v := by
  intro g hg
  rcases hv.2 g hg with h | h <;> simp [h]

end Valuations

/-! ### Allocations and envy-freeness up to one good (EF1) -/

section AllocationsAndEF1

variable {ι α : Type*}

/-- A bundle family `A : ι → Set α` is an allocation of `E` if each bundle is a subset of `E`,
the bundles cover `E`, and distinct agents receive disjoint bundles. -/
def IsAllocationOn (E : Set α) (A : ι → Set α) : Prop :=
  (∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A)

/-- Definitional equality for `IsAllocationOn`. -/
theorem isAllocationOn_def (E : Set α) (A : ι → Set α) :
    IsAllocationOn E A = ((∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A)) := (rfl)

/-- Logical characterization of `IsAllocationOn`. -/
theorem isAllocationOn_iff {E : Set α} {A : ι → Set α} :
    IsAllocationOn E A ↔ (∀ i, A i ⊆ E) ∧ (⋃ i, A i) = E ∧ Pairwise (Disjoint on A) :=
  Iff.rfl

/-- Every bundle of an allocation of `E` is contained in `E`. -/
theorem IsAllocationOn.subset {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A) (i : ι) :
    A i ⊆ E :=
  hA.1 i

/-- The bundles of an allocation of `E` union to `E`. -/
theorem IsAllocationOn.iUnion_eq {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A) :
    (⋃ i, A i) = E :=
  hA.2.1

/-- The bundles of an allocation of `E` are pairwise disjoint. -/
theorem IsAllocationOn.pairwise_disjoint {E : Set α} {A : ι → Set α}
    (hA : IsAllocationOn E A) : Pairwise (Disjoint on A) :=
  hA.2.2

/-- Bundles assigned to distinct agents in an allocation are disjoint. -/
theorem IsAllocationOn.disjoint {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A)
    {i j : ι} (hij : i ≠ j) : Disjoint (A i) (A j) :=
  hA.2.2 hij

/-- When `E` is finite, every bundle in an allocation of `E` is finite. -/
theorem IsAllocationOn.finite {E : Set α} {A : ι → Set α} (hA : IsAllocationOn E A)
    (hE : E.Finite) (i : ι) : (A i).Finite :=
  hE.subset (hA.subset i)

/-- If `E` is finite and `ι` is finite, the set of allocations of `E` is finite. -/
theorem isAllocationOn_finite [Finite ι] {E : Set α} (hE : E.Finite) :
    {A : ι → Set α | IsAllocationOn E A}.Finite :=
  let _ := Fintype.ofFinite ι
  (Set.Finite.pi' fun _ ↦ hE.finite_subsets).subset fun _ hA ↦ hA.subset

/-- Whenever `ι` is nonempty, there exists at least one allocation of `E` (assigning all of `E`
to one agent and `∅` to the rest). -/
theorem isAllocationOn_nonempty [Nonempty ι] (E : Set α) :
    {A : ι → Set α | IsAllocationOn E A}.Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun i ↦ if i = i₀ then E else ∅, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · ext g
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ by by_cases h : i = i₀ <;> simp_all, fun hg ↦ ⟨i₀, by simp [hg]⟩⟩
  · intro i j hij
    dsimp only [Function.onFun]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact absurd (hi.trans hj.symm) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- For a finite item set `E` and finite agent set `ι`, an additive valuation sums over the
bundles of any allocation of `E` to `v E`. -/
theorem IsAdditiveOn.sum_of_isAllocationOn [Fintype ι] {E : Set α} {v : Set α → ℝ}
    (hv : IsAdditiveOn E v) {A : ι → Set α} (hA : IsAllocationOn E A) (hE : E.Finite) :
    v E = ∑ i, v (A i) := by
  have hsum := hv.sum_partition hA.subset (fun i ↦ hA.finite hE i) hA.pairwise_disjoint
  rwa [hA.iUnion_eq] at hsum

/-- Agent `i` envies agent `j` under allocation `A` if `v i (A i) < v i (A j)`. -/
def EnviesOn (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) : Prop :=
  v i (A i) < v i (A j)

/-- Definitional equality for `EnviesOn`. -/
theorem enviesOn_def (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) :
    EnviesOn v A i j = (v i (A i) < v i (A j)) := (rfl)

/-- Logical characterization of `EnviesOn`. -/
@[simp, grind =]
theorem enviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    EnviesOn v A i j ↔ v i (A i) < v i (A j) :=
  Iff.rfl

/-- Negation characterization of `EnviesOn`. -/
theorem not_enviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    ¬ EnviesOn v A i j ↔ v i (A j) ≤ v i (A i) := by
  simp only [enviesOn_iff, not_lt]

/-- No agent envies themselves. -/
theorem not_enviesOn_self (v : ι → Set α → ℝ) (A : ι → Set α) (i : ι) :
    ¬ EnviesOn v A i i :=
  lt_irrefl _

/-- Agent `i` EF1-envies agent `j` under allocation `A` if `A j` is nonempty and remains strictly
preferred to `A i` after removing any single item `g ∈ A j`. -/
def EF1EnviesOn (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) : Prop :=
  (A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g})

/-- Definitional equality for `EF1EnviesOn`. -/
theorem ef1EnviesOn_def (v : ι → Set α → ℝ) (A : ι → Set α) (i j : ι) :
    EF1EnviesOn v A i j = ((A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g})) := (rfl)

/-- Logical characterization of `EF1EnviesOn`. -/
theorem ef1EnviesOn_iff {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι} :
    EF1EnviesOn v A i j ↔ (A j).Nonempty ∧ ∀ g ∈ A j, v i (A i) < v i (A j \ {g}) :=
  Iff.rfl

/-- If `i` EF1-envies `j`, then `j`'s bundle is nonempty. -/
theorem EF1EnviesOn.nonempty {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (h : EF1EnviesOn v A i j) : (A j).Nonempty :=
  h.1

/-- If `i` EF1-envies `j`, then `v i (A i) < v i (A j \ {g})` for every `g ∈ A j`. -/
theorem EF1EnviesOn.lt {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (h : EF1EnviesOn v A i j) {g : α} (hg : g ∈ A j) : v i (A i) < v i (A j \ {g}) :=
  h.2 g hg

/-- Under additive nonnegative valuations on `E`, EF1-envy implies ordinary envy whenever `A j`
is a finite subset of `E`. -/
theorem EF1EnviesOn.enviesOn_of_isAdditiveOn_isNonnegOn {E : Set α}
    {v : ι → Set α → ℝ} {A : ι → Set α} {i j : ι}
    (hsub : A j ⊆ E) (hfin : (A j).Finite)
    (hadd : IsAdditiveOn E (v i)) (hnn : IsNonnegOn E (v i))
    (h : EF1EnviesOn v A i j) :
    EnviesOn v A i j := by
  obtain ⟨g, hg⟩ := h.nonempty
  have hlt := h.lt hg
  have hsdiff := hadd.sdiff_singleton hsub hfin hg
  have hg_nonneg := hnn g (hsub hg)
  rw [enviesOn_iff]
  linarith

/-- Allocation `A` is envy-free up to one good (`IsEF1On`) under `v` if for every pair `(i, j)`
with `(A j).Nonempty`, some item `g ∈ A j` satisfies `v i (A j \ {g}) ≤ v i (A i)`. -/
def IsEF1On (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  ∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i)

/-- Definitional equality for `IsEF1On`. -/
theorem isEF1On_def (v : ι → Set α → ℝ) (A : ι → Set α) :
    IsEF1On v A = (∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i)) := (rfl)

/-- Logical characterization of `IsEF1On`. -/
theorem isEF1On_iff {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEF1On v A ↔ ∀ i j, (A j).Nonempty → ∃ g ∈ A j, v i (A j \ {g}) ≤ v i (A i) :=
  Iff.rfl

/-- An allocation is `EF1` if and only if no agent EF1-envies any agent. -/
theorem isEF1On_iff_not_ef1EnviesOn {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsEF1On v A ↔ ∀ i j, ¬ EF1EnviesOn v A i j := by
  simp only [isEF1On_iff, ef1EnviesOn_iff]
  push Not
  rfl

/-- Under additive nonnegative valuations on `E`, any envy-free bundle family of finite subsets
of `E` is EF1. -/
theorem IsEF1On.of_not_enviesOn {E : Set α} {v : ι → Set α → ℝ} {A : ι → Set α}
    (hsub : ∀ j, A j ⊆ E) (hfin : ∀ j, (A j).Finite)
    (hadd : ∀ i, IsAdditiveOn E (v i)) (hnn : ∀ i, IsNonnegOn E (v i))
    (hef : ∀ i j, ¬ EnviesOn v A i j) :
    IsEF1On v A := by
  rw [isEF1On_iff_not_ef1EnviesOn]
  intro i j hef1
  exact hef i j (hef1.enviesOn_of_isAdditiveOn_isNonnegOn (hsub j) (hfin j) (hadd i) (hnn i))

/-- Specialization of `IsEF1On.of_not_enviesOn` to allocations of a finite item set `E`. -/
theorem IsEF1On.of_isAllocationOn_not_enviesOn {E : Set α} {v : ι → Set α → ℝ}
    {A : ι → Set α} (hA : IsAllocationOn E A) (hE : E.Finite)
    (hadd : ∀ i, IsAdditiveOn E (v i)) (hnn : ∀ i, IsNonnegOn E (v i))
    (hef : ∀ i j, ¬ EnviesOn v A i j) :
    IsEF1On v A :=
  IsEF1On.of_not_enviesOn hA.subset (fun j ↦ hA.finite hE j) hadd hnn hef

end AllocationsAndEF1

/-! ### Maximin share (MMS) -/

section MaximinShare

variable {ι α : Type*}

/-- Minimum valuation of a bundle across all parts `j : ι` of an allocation `A`. -/
noncomputable def bundleMin [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v (A j))

/-- Definitional equality for `bundleMin`. -/
theorem bundleMin_def [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) :
    bundleMin A v = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ v (A j)) := (rfl)

/-- Equivalence between `bundleMin` and the `Finset.min'` of the image values. -/
theorem bundleMin_eq_min' [Fintype ι] [Nonempty ι] [DecidableEq ℝ]
    (A : ι → Set α) (v : Set α → ℝ) :
    bundleMin A v =
      (Finset.univ.image (fun j ↦ v (A j))).min' (Finset.image_nonempty.mpr Finset.univ_nonempty) :=
  by
  rw [bundleMin_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.inf'_le (fun j ↦ v (A j)) (Finset.mem_univ j)
  · refine Finset.le_inf' Finset.univ_nonempty (fun j ↦ v (A j)) fun j _ ↦ ?_
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Every bundle value in `A` is at least `bundleMin A v`. -/
theorem bundleMin_le [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) (j : ι) :
    bundleMin A v ≤ v (A j) :=
  Finset.inf'_le (fun j ↦ v (A j)) (Finset.mem_univ j)

/-- A real number `x` is at most `bundleMin A v` iff `x ≤ v (A j)` for every part `j`. -/
theorem le_bundleMin_iff [Fintype ι] [Nonempty ι] {A : ι → Set α} {v : Set α → ℝ} {x : ℝ} :
    x ≤ bundleMin A v ↔ ∀ j, x ≤ v (A j) := by
  rw [bundleMin_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_const]

/-- `bundleMin A v ≤ x` iff some part `j` satisfies `v (A j) ≤ x`. -/
theorem bundleMin_le_iff [Fintype ι] [Nonempty ι] {A : ι → Set α} {v : Set α → ℝ} {x : ℝ} :
    bundleMin A v ≤ x ↔ ∃ j, v (A j) ≤ x := by
  rw [bundleMin_def, Finset.inf'_le_iff]
  simp only [Finset.mem_univ, true_and]

/-- `bundleMin A v` is attained by some bundle `A j`. -/
theorem exists_eq_bundleMin [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) :
    ∃ j, v (A j) = bundleMin A v := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ v (A j))
  exact ⟨j, hj.symm⟩

/-- `bundleMin` of a constant valuation equals that constant. -/
@[simp]
theorem bundleMin_const [Fintype ι] [Nonempty ι] (A : ι → Set α) (c : ℝ) :
    bundleMin A (fun _ ↦ c) = c := by
  rw [bundleMin_def, Finset.inf'_const]

/-- Pointwise monotonicity of `bundleMin`. -/
theorem bundleMin_mono [Fintype ι] [Nonempty ι] {A B : ι → Set α} {v₁ v₂ : Set α → ℝ}
    (h : ∀ j, v₁ (A j) ≤ v₂ (B j)) :
    bundleMin A v₁ ≤ bundleMin B v₂ :=
  le_bundleMin_iff.mpr fun j ↦ (bundleMin_le A v₁ j).trans (h j)

/-- The maximin share of valuation `v` over a family `𝒜` of allocations is the supremum of
`bundleMin A v` over `A ∈ 𝒜`. -/
noncomputable def maximinShare [Fintype ι] [Nonempty ι]
    (𝒜 : Set (ι → Set α)) (v : Set α → ℝ) : ℝ :=
  sSup ((fun A ↦ bundleMin A v) '' 𝒜)

/-- Definitional equality for `maximinShare`. -/
theorem maximinShare_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α)) (v : Set α → ℝ) :
    maximinShare 𝒜 v = sSup ((fun A ↦ bundleMin A v) '' 𝒜) := (rfl)

/-- On a finite nonempty family `𝒜`, `maximinShare 𝒜 v` is attained by some `A ∈ 𝒜`. -/
theorem exists_mem_maximinShare_eq [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) :
    ∃ A ∈ 𝒜, maximinShare 𝒜 v = bundleMin A v := by
  classical
  have hneF : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image hfin.toFinset (fun B ↦ bundleMin B v) hneF
  have hA : A ∈ 𝒜 := hfin.mem_toFinset.mp hA_mem
  refine ⟨A, hA, le_antisymm ?_ ?_⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨B, hB, rfl⟩
    exact hA_max B (hfin.mem_toFinset.mpr hB)
  · exact le_csSup (hfin.image _).bddAbove ⟨A, hA, rfl⟩

/-- Any allocation `A ∈ 𝒜` from a finite family `𝒜` has `bundleMin A v ≤ maximinShare 𝒜 v`. -/
theorem bundleMin_le_maximinShare [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) {A : ι → Set α} (hA : A ∈ 𝒜) :
    bundleMin A v ≤ maximinShare 𝒜 v :=
  le_csSup (hfin.image _).bddAbove ⟨A, hA, rfl⟩

/-- If `x ≤ v (A j)` for all `j` at some `A ∈ 𝒜` (with `𝒜` finite), then `x ≤ maximinShare 𝒜 v`.
-/
theorem le_maximinShare_of_mem [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite)
    {A : ι → Set α} (hA : A ∈ 𝒜) {x : ℝ} (hx : ∀ j, x ≤ v (A j)) :
    x ≤ maximinShare 𝒜 v :=
  (le_bundleMin_iff.mpr hx).trans (bundleMin_le_maximinShare hfin hA)

/-- On a finite nonempty family `𝒜`, `maximinShare 𝒜 v ≤ x` iff `bundleMin A v ≤ x` for all
`A ∈ 𝒜`. -/
theorem maximinShare_le_iff [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) {x : ℝ} :
    maximinShare 𝒜 v ≤ x ↔ ∀ A ∈ 𝒜, bundleMin A v ≤ x := by
  rw [maximinShare_def, csSup_le_iff (hfin.image _).bddAbove (hne.image _)]
  exact Set.forall_mem_image

/-- On a finite nonempty family `𝒜`, `x ≤ maximinShare 𝒜 v` iff some `A ∈ 𝒜` has
`x ≤ bundleMin A v`. -/
theorem le_maximinShare_iff [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) {x : ℝ} :
    x ≤ maximinShare 𝒜 v ↔ ∃ A ∈ 𝒜, x ≤ bundleMin A v := by
  constructor
  · intro hx
    obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne
    exact ⟨A, hA, hmax ▸ hx⟩
  · rintro ⟨A, hA, hx⟩
    exact hx.trans (bundleMin_le_maximinShare hfin hA)

/-- Monotonicity of `maximinShare` under inclusion of finite nonempty allocation families. -/
theorem maximinShare_mono_set [Fintype ι] [Nonempty ι]
    {𝒜 ℬ : Set (ι → Set α)} {v : Set α → ℝ}
    (h𝒜ℬ : 𝒜 ⊆ ℬ) (hfin : ℬ.Finite) (hne : 𝒜.Nonempty) :
    maximinShare 𝒜 v ≤ maximinShare ℬ v :=
  (maximinShare_le_iff (hfin.subset h𝒜ℬ) hne).mpr fun _ hA ↦
    bundleMin_le_maximinShare hfin (h𝒜ℬ hA)

/-- Nonnegativity of `maximinShare` when all bundle values in `𝒜` are nonnegative. -/
theorem maximinShare_nonneg_of_nonneg [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (hv : ∀ A ∈ 𝒜, ∀ j, 0 ≤ v (A j)) :
    0 ≤ maximinShare 𝒜 v := by
  obtain ⟨A, hA⟩ := hne
  exact le_maximinShare_of_mem hfin hA (hv A hA)

/-- Allocation `A` satisfies `c`-approximate maximin share (`IsAlphaMMS`) over `𝒜` under `v` if
each agent `i` obtains at least `c * maximinShare 𝒜 (v i)`. -/
def IsAlphaMMS [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (c : ℝ) (A : ι → Set α) : Prop :=
  ∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i)

/-- Definitional equality for `IsAlphaMMS`. -/
theorem isAlphaMMS_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (c : ℝ) (A : ι → Set α) :
    IsAlphaMMS 𝒜 v c A = (∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i)) := (rfl)

/-- Logical characterization of `IsAlphaMMS`. -/
theorem isAlphaMMS_iff [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {c : ℝ} {A : ι → Set α} :
    IsAlphaMMS 𝒜 v c A ↔ ∀ i, c * maximinShare 𝒜 (v i) ≤ v i (A i) :=
  Iff.rfl

/-- Allocation `A` satisfies exact maximin share (`IsMMS`) over `𝒜` under `v` if it satisfies
`1`-approximate MMS. -/
def IsMMS [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (A : ι → Set α) : Prop :=
  IsAlphaMMS 𝒜 v 1 A

/-- Definitional equality for `IsMMS`. -/
theorem isMMS_def [Fintype ι] [Nonempty ι] (𝒜 : Set (ι → Set α))
    (v : ι → Set α → ℝ) (A : ι → Set α) :
    IsMMS 𝒜 v A = IsAlphaMMS 𝒜 v 1 A := (rfl)

/-- Equivalence between `IsMMS` and `IsAlphaMMS` with factor `1`. -/
theorem isMMS_iff_isAlphaMMS [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsMMS 𝒜 v A ↔ IsAlphaMMS 𝒜 v 1 A :=
  Iff.rfl

/-- Logical characterization of `IsMMS`. -/
theorem isMMS_iff [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} :
    IsMMS 𝒜 v A ↔ ∀ i, maximinShare 𝒜 (v i) ≤ v i (A i) := by
  simp only [isMMS_iff_isAlphaMMS, isAlphaMMS_iff, one_mul]

/-- An `IsMMS` allocation satisfies `IsAlphaMMS` with factor `1`. -/
theorem IsMMS.isAlphaMMS [Fintype ι] [Nonempty ι] {𝒜 : Set (ι → Set α)}
    {v : ι → Set α → ℝ} {A : ι → Set α} (h : IsMMS 𝒜 v A) :
    IsAlphaMMS 𝒜 v 1 A :=
  h

/-- For identical valuations across all agents on a finite nonempty family `𝒜`, an exact MMS
allocation always exists inside `𝒜`. -/
theorem exists_isMMS_of_identical [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (v₀ : Set α → ℝ) :
    ∃ A ∈ 𝒜, IsMMS 𝒜 (fun _ ↦ v₀) A := by
  obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne (v := v₀)
  refine ⟨A, hA, isMMS_iff.mpr fun i ↦ ?_⟩
  rw [hmax]
  exact bundleMin_le A v₀ i

/-- Cut-and-choose MMS existence for two agents on a finite item set `E`: if agent `1` has an
additive valuation on `E` (with no restriction on agent `0`'s valuation), there exists an
allocation of `E` satisfying exact `IsMMS`. -/
theorem exists_isMMS_fin2_of_isAdditiveOn {E : Set α} (hE : E.Finite)
    {v : Fin 2 → Set α → ℝ} (hv1 : IsAdditiveOn E (v 1)) :
    ∃ A ∈ {B : Fin 2 → Set α | IsAllocationOn E B},
      IsMMS {B : Fin 2 → Set α | IsAllocationOn E B} v A := by
  let 𝒜 : Set (Fin 2 → Set α) := {B : Fin 2 → Set α | IsAllocationOn E B}
  have hfin : 𝒜.Finite := isAllocationOn_finite hE
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty E
  obtain ⟨A, hA, hmax⟩ := exists_mem_maximinShare_eq hfin hne (v := v 0)
  have hmms1 : maximinShare 𝒜 (v 1) ≤ (v 1 (A 0) + v 1 (A 1)) / 2 := by
    rw [maximinShare_le_iff hfin hne]
    intro B hB
    have hsumB := hv1.sum_of_isAllocationOn hB hE
    have hsumA := hv1.sum_of_isAllocationOn hA hE
    simp only [Fin.sum_univ_two] at hsumB hsumA
    have hb0 : bundleMin B (v 1) ≤ v 1 (B 0) := bundleMin_le B (v 1) 0
    have hb1 : bundleMin B (v 1) ≤ v 1 (B 1) := bundleMin_le B (v 1) 1
    linarith
  by_cases hle : v 1 (A 0) ≤ v 1 (A 1)
  · refine ⟨A, hA, isMMS_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · change maximinShare 𝒜 (v 0) ≤ v 0 (A 0)
      rw [hmax]
      exact bundleMin_le A (v 0) 0
    · change maximinShare 𝒜 (v 1) ≤ v 1 (A 1)
      linarith
  · let A' : Fin 2 → Set α := twoVec (A 1) (A 0)
    have hA' : A' ∈ 𝒜 := by
      refine ⟨fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> exact hA.subset _
      · rw [← hA.iUnion_eq]; ext g
        simp only [Set.mem_iUnion, Fin.exists_fin_two, A', twoVec_zero, twoVec_one]; tauto
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change Disjoint (A 1) (A 0); exact hA.disjoint (by decide : (1 : Fin 2) ≠ 0)
        · change Disjoint (A 0) (A 1); exact hA.disjoint (by decide : (0 : Fin 2) ≠ 1)
        · exact absurd rfl hij
    refine ⟨A', hA', isMMS_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · change maximinShare 𝒜 (v 0) ≤ v 0 (A 1); rw [hmax]; exact bundleMin_le A (v 0) 1
    · change maximinShare 𝒜 (v 1) ≤ v 1 (A 0); linarith

end MaximinShare

/-! ### Shift and scaling invariance -/

section ShiftAndScale

variable {ι α : Type*}

/-- Canonical constant-shifted set function subtracting `c` per item inside `E`. -/
noncomputable def shiftedVal (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) : ℝ :=
  v (S ∩ E) - c * ((S ∩ E).ncard : ℝ)

/-- Definitional equality for `shiftedVal`. -/
theorem shiftedVal_def (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) :
    shiftedVal E v c S = v (S ∩ E) - c * ((S ∩ E).ncard : ℝ) := (rfl)

/-- Evaluation formula for `shiftedVal`. -/
@[simp, grind =]
theorem shiftedVal_apply (E : Set α) (v : Set α → ℝ) (c : ℝ) (S : Set α) :
    shiftedVal E v c S = v (S ∩ E) - c * ((S ∩ E).ncard : ℝ) := (rfl)

/-- On singletons `{g}` with `g ∈ E`, `shiftedVal E v c {g} = v {g} - c`. -/
theorem shiftedVal_singleton {E : Set α} {v : Set α → ℝ} {c : ℝ} {g : α} (hg : g ∈ E) :
    shiftedVal E v c {g} = v {g} - c := by
  have hinter : ({g} : Set α) ∩ E = {g} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hg)
  rw [shiftedVal_apply, hinter, Set.ncard_singleton, Nat.cast_one, mul_one]

/-- On subsets `S ⊆ E`, `shiftedVal E v c S = v S - c * (S.ncard : ℝ)`. -/
theorem shiftedVal_eq_of_subset {E : Set α} {v : Set α → ℝ} {c : ℝ} {S : Set α} (hSE : S ⊆ E) :
    shiftedVal E v c S = v S - c * (S.ncard : ℝ) := by
  rw [shiftedVal_apply, Set.inter_eq_left.mpr hSE]

/-- Shifting an additive valuation on `E` by a constant preserves additivity on `E`. -/
theorem isAdditiveOn_shiftedVal {E : Set α} {v : Set α → ℝ} (hv : IsAdditiveOn E v) (c : ℝ) :
    IsAdditiveOn E (shiftedVal E v c) := by
  intro S hSE hS
  rw [shiftedVal_eq_of_subset hSE, hv hSE hS]
  have hsum : ∑ g ∈ hS.toFinset, shiftedVal E v c {g} = ∑ g ∈ hS.toFinset, (v {g} - c) :=
    Finset.sum_congr rfl fun g hg ↦ shiftedVal_singleton (hSE (hS.mem_toFinset.mp hg))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card S hS]
  ring

/-- Constant shifting preserves bi-valuedness of an additive valuation on `E`. -/
theorem IsBiValuedValuationOn.shiftedVal {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) (c : ℝ) :
    IsBiValuedValuationOn E (shiftedVal E v c) := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨isAdditiveOn_shiftedVal hadd c, a - c, b - c, fun g hg ↦ ?_⟩
  rw [shiftedVal_singleton hg]
  rcases hab g hg with h | h <;> simp [h]

/-- Constant shifting preserves tri-valuedness of an additive valuation on `E`. -/
theorem IsTriValuedValuationOn.shiftedVal {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) (c : ℝ) :
    IsTriValuedValuationOn E (shiftedVal E v c) := by
  rcases hv with ⟨hadd, a, b, d, habd⟩
  refine ⟨isAdditiveOn_shiftedVal hadd c, a - c, b - c, d - c, fun g hg ↦ ?_⟩
  rw [shiftedVal_singleton hg]
  rcases habd g hg with h | h | h <;> simp [h]

/-- Scaling preserves bi-valuedness of an additive valuation on `E`. -/
theorem IsBiValuedValuationOn.smul {E : Set α} {v : Set α → ℝ}
    (hv : IsBiValuedValuationOn E v) (s : ℝ) :
    IsBiValuedValuationOn E (fun S ↦ s * v S) := by
  rcases hv with ⟨hadd, a, b, hab⟩
  refine ⟨hadd.smul s, s * a, s * b, fun g hg ↦ ?_⟩
  rcases hab g hg with h | h <;> simp [h]

/-- Scaling preserves tri-valuedness of an additive valuation on `E`. -/
theorem IsTriValuedValuationOn.smul {E : Set α} {v : Set α → ℝ}
    (hv : IsTriValuedValuationOn E v) (s : ℝ) :
    IsTriValuedValuationOn E (fun S ↦ s * v S) := by
  rcases hv with ⟨hadd, a, b, d, habd⟩
  refine ⟨hadd.smul s, s * a, s * b, s * d, fun g hg ↦ ?_⟩
  rcases habd g hg with h | h | h <;> simp [h]

/-- If `v` and `v'` are additive on `E` and `v' {g} = v {g} - c` on `E`, then every finite subset
`S ⊆ E` satisfies `v' S = v S - c * (S.ncard : ℝ)`. -/
theorem isAdditiveOn_sub_const_eq {E : Set α} {v v' : Set α → ℝ} {c : ℝ}
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hshift : ∀ g ∈ E, v' {g} = v {g} - c)
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) :
    v' S = v S - c * (S.ncard : ℝ) := by
  rw [hv' hSE hS, hv hSE hS]
  have hsum : ∑ g ∈ hS.toFinset, v' {g} = ∑ g ∈ hS.toFinset, (v {g} - c) :=
    Finset.sum_congr rfl fun g hg ↦ hshift g (hSE (hS.mem_toFinset.mp hg))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card S hS]
  ring

/-- On a uniform-cardinality bundle family `A` of finite subsets of `E`, EF1 transfers from
shifted additive valuations `v' i {g} = v i {g} - c i` back to `v` whenever `0 ≤ c i`. -/
theorem isEF1On_of_shift_const {E : Set α} {r : ℕ}
    {v v' : ι → Set α → ℝ} {c : ι → ℝ} {A : ι → Set α}
    (hsub : ∀ k, A k ⊆ E) (hfin : ∀ k, (A k).Finite) (hcard : ∀ k, (A k).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hc : ∀ i, 0 ≤ c i) (hef1 : IsEF1On v' A) :
    IsEF1On v A := by
  intro i j hj
  obtain ⟨g, hg, hle⟩ := hef1 i j hj
  refine ⟨g, hg, ?_⟩
  have hAi := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) (hsub i) (hfin i)
  have hAj := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) (hsub j) (hfin j)
  rw [hcard i] at hAi; rw [hcard j] at hAj
  have hsdiff := (hv i).sdiff_singleton (hsub j) (hfin j) hg
  have hsdiff' := (hv' i).sdiff_singleton (hsub j) (hfin j) hg
  have hsg := hshift i g (hsub j hg)
  linarith [hc i]

/-- Shifting a valuation downward by a constant `d` shifts `bundleMin` by `d`. -/
theorem bundleMin_sub_const [Fintype ι] [Nonempty ι] (A : ι → Set α) (v : Set α → ℝ) (d : ℝ) :
    bundleMin A (fun S ↦ v S - d) = bundleMin A v - d := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_bundleMin A v
  obtain ⟨j₁, hj₁⟩ := exists_eq_bundleMin A (fun S ↦ v S - d)
  exact le_antisymm (by linarith [bundleMin_le A (fun S ↦ v S - d) j₀])
    (by linarith [bundleMin_le A v j₁])

/-- If every bundle in a finite nonempty family `𝒜` is a subset of `E` of finite cardinality `r`
and `v' {g} = v {g} - c` on `E` for additive `v, v'`, then
`maximinShare 𝒜 v = maximinShare 𝒜 v' + c * (r : ℝ)`. -/
theorem maximinShare_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : Set α → ℝ} {c : ℝ}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hshift : ∀ g ∈ E, v' {g} = v {g} - c) :
    maximinShare 𝒜 v = maximinShare 𝒜 v' + c * (r : ℝ) := by
  have hbundle : ∀ B ∈ 𝒜, bundleMin B v' = bundleMin B v - c * (r : ℝ) := fun B hB ↦ by
    have hpt : ∀ j, v' (B j) = v (B j) - c * (r : ℝ) := fun j ↦ by
      rcases h𝒜 B hB j with ⟨hjE, hjfin, hjcard⟩
      rw [isAdditiveOn_sub_const_eq hv hv' hshift hjE hjfin, hjcard]
    have h1 : bundleMin B v' ≤ bundleMin B (fun S ↦ v S - c * (r : ℝ)) :=
      bundleMin_mono fun j ↦ (hpt j).le
    have h2 : bundleMin B (fun S ↦ v S - c * (r : ℝ)) ≤ bundleMin B v' :=
      bundleMin_mono fun j ↦ (hpt j).ge
    rw [le_antisymm h1 h2, bundleMin_sub_const]
  obtain ⟨A₁, hA₁, hmax₁⟩ := exists_mem_maximinShare_eq hfin hne (v := v)
  obtain ⟨A₂, hA₂, hmax₂⟩ := exists_mem_maximinShare_eq hfin hne (v := v')
  exact le_antisymm
    (by linarith [hbundle A₁ hA₁, bundleMin_le_maximinShare hfin hA₁ (v := v')])
    (by linarith [hbundle A₂ hA₂, bundleMin_le_maximinShare hfin hA₂ (v := v)])

/-- On uniform-cardinality feasible bundles of size `r` inside `E`, exact MMS is invariant under
arbitrary per-agent constant shifts `c : ι → ℝ` (with no sign restriction on `c`). -/
theorem isMMS_of_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hA : ∀ i, A i ⊆ E ∧ (A i).Finite ∧ (A i).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A := by
  rw [isMMS_iff] at hmms ⊢
  intro i
  have hmms_eq := maximinShare_shift_const hfin hne h𝒜 (hv i) (hv' i) (hshift i)
  rcases hA i with ⟨hiE, hifin, hicard⟩
  have hval := isAdditiveOn_sub_const_eq (hv i) (hv' i) (hshift i) hiE hifin
  rw [hicard] at hval
  linarith [hmms i]

/-- Specialization of `isMMS_of_shift_const` when the target allocation `A` belongs to `𝒜`. -/
theorem isMMS_of_shift_const_of_mem [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hAmem : A ∈ 𝒜)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i)
    (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A :=
  isMMS_of_shift_const hfin hne h𝒜 (h𝒜 A hAmem) hv hv' hshift hmms

/-- Two-way invariance of `IsMMS` under arbitrary per-agent constant shifts on uniform-cardinality
feasible bundles. -/
theorem isMMS_iff_of_shift_const [Fintype ι] [Nonempty ι]
    {E : Set α} {r : ℕ} {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {c : ι → ℝ}
    {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ j, B j ⊆ E ∧ (B j).Finite ∧ (B j).ncard = r)
    (hA : ∀ i, A i ⊆ E ∧ (A i).Finite ∧ (A i).ncard = r)
    (hv : ∀ i, IsAdditiveOn E (v i)) (hv' : ∀ i, IsAdditiveOn E (v' i))
    (hshift : ∀ i, ∀ g ∈ E, v' i {g} = v i {g} - c i) :
    IsMMS 𝒜 v A ↔ IsMMS 𝒜 v' A := by
  refine ⟨fun hmms ↦ ?_, isMMS_of_shift_const hfin hne h𝒜 hA hv hv' hshift⟩
  refine isMMS_of_shift_const hfin hne h𝒜 hA hv' hv (c := fun i ↦ -c i) ?_ hmms
  intro i g hg; linarith [hshift i g hg]

/-- If `v` and `v'` are additive on `E` and `v {g} = s * v' {g}` on `E`, then `v S = s * v' S`
for every finite subset `S ⊆ E`. -/
theorem isAdditiveOn_smul_eq {E : Set α} {v v' : Set α → ℝ} {s : ℝ}
    (hv : IsAdditiveOn E v) (hv' : IsAdditiveOn E v')
    (hscale : ∀ g ∈ E, v {g} = s * v' {g})
    {S : Set α} (hSE : S ⊆ E) (hS : S.Finite) :
    v S = s * v' S := by
  rw [hv hSE hS, hv' hSE hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g hg ↦ hscale g (hSE (hS.mem_toFinset.mp hg))

/-- Positive (or zero) scalar multiplication commutes with `bundleMin`. -/
theorem bundleMin_smul [Fintype ι] [Nonempty ι]
    (A : ι → Set α) (v : Set α → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    bundleMin A (fun S ↦ s * v S) = s * bundleMin A v := by
  obtain ⟨j₀, hj₀⟩ := exists_eq_bundleMin A v
  obtain ⟨j₁, hj₁⟩ := exists_eq_bundleMin A (fun S ↦ s * v S)
  refine le_antisymm (hj₀ ▸ bundleMin_le A (fun S ↦ s * v S) j₀) ?_
  calc s * bundleMin A v ≤ s * v (A j₁) := mul_le_mul_of_nonneg_left (bundleMin_le A v j₁) hs
    _ = bundleMin A (fun S ↦ s * v S) := hj₁

/-- Positive (or zero) scalar multiplication commutes with `maximinShare` on finite nonempty
allocation families. -/
theorem maximinShare_smul [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v : Set α → ℝ} {s : ℝ}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : 0 ≤ s) :
    maximinShare 𝒜 (fun S ↦ s * v S) = s * maximinShare 𝒜 v := by
  obtain ⟨A₁, hA₁, hmax₁⟩ := exists_mem_maximinShare_eq hfin hne (v := fun S ↦ s * v S)
  obtain ⟨A₂, hA₂, hmax₂⟩ := exists_mem_maximinShare_eq hfin hne (v := v)
  refine le_antisymm ?_ ?_
  · calc maximinShare 𝒜 (fun S ↦ s * v S) = s * bundleMin A₁ v := hmax₁ ▸ bundleMin_smul A₁ v hs
      _ ≤ s * maximinShare 𝒜 v := mul_le_mul_of_nonneg_left (bundleMin_le_maximinShare hfin hA₁) hs
  · calc s * maximinShare 𝒜 v = bundleMin A₂ (fun S ↦ s * v S) :=
        hmax₂ ▸ (bundleMin_smul A₂ v hs).symm
      _ ≤ maximinShare 𝒜 (fun S ↦ s * v S) := bundleMin_le_maximinShare hfin hA₂

/-- Nonnegative per-agent scaling preserves `IsAlphaMMS` over any finite nonempty family `𝒜`. -/
theorem isAlphaMMS_of_nonneg_scale [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {s : ι → ℝ} {c : ℝ} {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : ∀ i, 0 ≤ s i)
    (hscale : ∀ i S, v i S = s i * v' i S) (hmms : IsAlphaMMS 𝒜 v' c A) :
    IsAlphaMMS 𝒜 v c A := by
  rw [isAlphaMMS_iff] at hmms ⊢
  intro i
  have hv_eq : v i = fun S ↦ s i * v' i S := funext (hscale i)
  rw [hv_eq, maximinShare_smul hfin hne (hs i)]
  have hmul : s i * (c * maximinShare 𝒜 (v' i)) ≤ s i * v' i (A i) :=
    mul_le_mul_of_nonneg_left (hmms i) (hs i)
  linarith

/-- Nonnegative per-agent scaling preserves exact `IsMMS` over any finite nonempty family `𝒜`. -/
theorem isMMS_of_nonneg_scale [Fintype ι] [Nonempty ι]
    {𝒜 : Set (ι → Set α)} {v v' : ι → Set α → ℝ} {s : ι → ℝ} {A : ι → Set α}
    (hfin : 𝒜.Finite) (hne : 𝒜.Nonempty) (hs : ∀ i, 0 ≤ s i)
    (hscale : ∀ i S, v i S = s i * v' i S) (hmms : IsMMS 𝒜 v' A) :
    IsMMS 𝒜 v A :=
  isAlphaMMS_of_nonneg_scale hfin hne hs hscale hmms

/-- Nonnegative per-agent scaling preserves `IsEF1On`. -/
theorem isEF1On_of_nonneg_scale {v v' : ι → Set α → ℝ} {s : ι → ℝ} {A : ι → Set α}
    (hs : ∀ i, 0 ≤ s i) (hscale : ∀ i S, v i S = s i * v' i S) (hef1 : IsEF1On v' A) :
    IsEF1On v A := by
  intro i j hj
  obtain ⟨g, hg, hle⟩ := hef1 i j hj
  refine ⟨g, hg, ?_⟩
  rw [hscale i (A j \ {g}), hscale i (A i)]
  exact mul_le_mul_of_nonneg_left hle (hs i)

end ShiftAndScale

/-! ### Concrete finite separation and sharpness witnesses -/

section Witnesses

private noncomputable def finWeightVal {n : ℕ} (w : Fin n → ℝ) (S : Set (Fin n)) : ℝ := by
  classical exact ∑ g : Fin n, if g ∈ S then w g else 0

private lemma finWeightVal_singleton {n : ℕ} (w : Fin n → ℝ) (g : Fin n) :
    finWeightVal w {g} = w g := by
  classical simp [finWeightVal]

private lemma finWeightVal_finset {n : ℕ} (w : Fin n → ℝ) (T : Finset (Fin n)) :
    finWeightVal w (T : Set (Fin n)) = ∑ g ∈ T, w g := by
  classical simp [finWeightVal, Finset.sum_ite_mem]

private lemma finWeightVal_univ {n : ℕ} (w : Fin n → ℝ) :
    finWeightVal w Set.univ = ∑ g : Fin n, w g := by
  rw [← Finset.coe_univ, finWeightVal_finset]

private lemma finWeightVal_sdiff_singleton {n : ℕ} (w : Fin n → ℝ) (T : Finset (Fin n))
    (g : Fin n) :
    finWeightVal w ((T : Set (Fin n)) \ {g}) = ∑ x ∈ T.erase g, w x := by
  rw [← Finset.coe_singleton, ← Finset.coe_sdiff, finWeightVal_finset,
    Finset.sdiff_singleton_eq_erase]

private lemma isAdditiveOn_finWeightVal {n : ℕ} (w : Fin n → ℝ) (E : Set (Fin n)) :
    IsAdditiveOn E (finWeightVal w) := by
  intro S _ hS; classical
  have h : ∀ g : Fin n, (if g ∈ S then w g else 0) = if g ∈ hS.toFinset then w g else 0 :=
    fun g ↦ by simp
  simp [finWeightVal, h, Finset.sum_ite_mem]

private lemma isAllocationOn_fin2_finsets {n : ℕ} {S₀ S₁ : Finset (Fin n)}
    (hu : S₀ ∪ S₁ = Finset.univ) (hd : Disjoint S₀ S₁) :
    IsAllocationOn Set.univ (twoVec (S₀ : Set (Fin n)) (S₁ : Set (Fin n))) := by
  refine ⟨fun _ ↦ Set.subset_univ _, ?_, fun i j hij ↦ ?_⟩
  · ext g; refine ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ ?_⟩; simp only [Set.mem_iUnion]
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ g) with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [Function.onFun]
    · exact absurd rfl hij
    · rw [twoVec_mk0, twoVec_mk1, Finset.disjoint_coe]; exact hd
    · rw [twoVec_mk1, twoVec_mk0, Finset.disjoint_coe]; exact hd.symm
    · exact absurd rfl hij

private lemma isAllocationOn_fin3_finsets {n : ℕ} {S₀ S₁ S₂ : Finset (Fin n)}
    (hu : S₀ ∪ S₁ ∪ S₂ = Finset.univ)
    (hd01 : Disjoint S₀ S₁) (hd02 : Disjoint S₀ S₂) (hd12 : Disjoint S₁ S₂) :
    IsAllocationOn Set.univ
      (threeVec (S₀ : Set (Fin n)) (S₁ : Set (Fin n)) (S₂ : Set (Fin n))) := by
  refine ⟨fun _ ↦ Set.subset_univ _, ?_, fun i j hij ↦ ?_⟩
  · ext g; refine ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ ?_⟩; simp only [Set.mem_iUnion]
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ g) with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [Function.onFun]
    · exact absurd rfl hij
    · rw [threeVec_mk0, threeVec_mk1, Finset.disjoint_coe]; exact hd01
    · rw [threeVec_mk0, threeVec_mk2, Finset.disjoint_coe]; exact hd02
    · rw [threeVec_mk1, threeVec_mk0, Finset.disjoint_coe]; exact hd01.symm
    · exact absurd rfl hij
    · rw [threeVec_mk1, threeVec_mk2, Finset.disjoint_coe]; exact hd12
    · rw [threeVec_mk2, threeVec_mk0, Finset.disjoint_coe]; exact hd02.symm
    · rw [threeVec_mk2, threeVec_mk1, Finset.disjoint_coe]; exact hd12.symm
    · exact absurd rfl hij

private lemma maximinShare_fin3_112_le :
    let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
    maximinShare {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B}
      (finWeightVal w) ≤ 2 := by
  intro w
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty Set.univ
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  rw [maximinShare_le_iff hfin hne]; intro B hB
  have hsum := hadd.sum_of_isAllocationOn hB (Set.toFinite Set.univ)
  rw [finWeightVal_univ, Fin.sum_univ_three, Fin.sum_univ_two] at hsum
  have hb0 := bundleMin_le B (finWeightVal w) 0
  have hb1 := bundleMin_le B (finWeightVal w) 1
  norm_num [w] at hsum; linarith

private lemma maximinShare_fin5_unit_le (k : Fin 5) :
    let w : Fin 5 → ℝ := fun g ↦ if g = k then 1 else 0
    maximinShare {B : Fin 3 → Set (Fin 5) | IsAllocationOn Set.univ B}
      (finWeightVal w) ≤ 1 := by
  intro w
  let 𝒜 : Set (Fin 3 → Set (Fin 5)) := {B | IsAllocationOn Set.univ B}
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := isAllocationOn_nonempty Set.univ
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  rw [maximinShare_le_iff hfin hne]; intro B hB
  have hb0 := bundleMin_le B (finWeightVal w) 0
  have hmono := hadd.mono_of_isNonnegOn (fun g _ ↦ by
    rw [finWeightVal_singleton]; dsimp [w]; split_ifs <;> norm_num)
    (hB.subset 0) (Set.subset_univ _) (Set.toFinite Set.univ)
  have hU : finWeightVal w Set.univ = 1 := by
    rw [finWeightVal_univ]; fin_cases k <;> simp [w]
  linarith

/-- Separation of valuation classes on `Fin 3`: there exists a bi-valued additive valuation
that is not binary. -/
theorem exists_isBiValuedValuationOn_not_isBinaryValuationOn :
    ∃ v : Set (Fin 3) → ℝ,
      IsBiValuedValuationOn Set.univ v ∧ ¬ IsBinaryValuationOn Set.univ v := by
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 2
  refine ⟨finWeightVal w, ⟨isAdditiveOn_finWeightVal w Set.univ, 1, 2, fun g _ ↦ ?_⟩, ?_⟩
  · rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · intro hbin; have h1 := hbin.2 1 (Set.mem_univ 1)
    rw [finWeightVal_singleton] at h1; norm_num [w] at h1

/-- Separation of valuation classes on `Fin 3`: there exists a tri-valued additive valuation
that is not bi-valued. -/
theorem exists_isTriValuedValuationOn_not_isBiValuedValuationOn :
    ∃ v : Set (Fin 3) → ℝ,
      IsTriValuedValuationOn Set.univ v ∧ ¬ IsBiValuedValuationOn Set.univ v := by
  let w : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  refine ⟨finWeightVal w, ⟨isAdditiveOn_finWeightVal w Set.univ, 0, 1, 2, fun g _ ↦ ?_⟩, ?_⟩
  · rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · rintro ⟨_, a, b, hab⟩
    have h0 := hab 0 (Set.mem_univ 0); have h1 := hab 1 (Set.mem_univ 1)
    have h2 := hab 2 (Set.mem_univ 2); rw [finWeightVal_singleton] at h0 h1 h2
    simp only [w, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one,
      Nat.mod_succ, Nat.cast_ofNat] at h0 h1 h2
    rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- Separation between additive and nonnegative valuations on `Fin 2`. -/
theorem exists_isAdditiveOn_not_isNonnegOn :
    ∃ v : Set (Fin 2) → ℝ, IsAdditiveOn Set.univ v ∧ ¬ IsNonnegOn Set.univ v := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  refine ⟨finWeightVal w, isAdditiveOn_finWeightVal w Set.univ, fun hnn ↦ ?_⟩
  have h0 := hnn 0 (Set.mem_univ 0); rw [finWeightVal_singleton] at h0; norm_num [w] at h0

/-- Separation between general set functions and additive valuations on `Fin 2`: a unit-demand
valuation is non-additive. -/
theorem exists_not_isAdditiveOn :
    ∃ v : Set (Fin 2) → ℝ, ¬ IsAdditiveOn Set.univ v := by
  classical
  let v : Set (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  refine ⟨v, fun hadd ↦ ?_⟩
  have h := hadd (Set.subset_univ _) (Set.toFinite Set.univ)
  have htoFin : (Set.toFinite (Set.univ : Set (Fin 2))).toFinset = Finset.univ := by ext x; simp
  rw [htoFin, Fin.sum_univ_two] at h; norm_num [v] at h

/-- Witness on `Fin 2` agents and `Fin 3` goods: a binary additive allocation that is `IsEF1On`
yet exhibits strict envy (`EnviesOn`). -/
theorem exists_isAllocationOn_isEF1On_and_enviesOn :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ IsEF1On v A ∧ EnviesOn v A 0 1 := by
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0}
  let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, A, fun _ ↦ ⟨isAdditiveOn_finWeightVal w Set.univ, fun _ _ ↦
    Or.inr (by dsimp [v]; rw [finWeightVal_singleton])⟩, hA, ?_, ?_⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨1, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_one]; refine ⟨1, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₁, w]
  · dsimp [A, v]
    rw [enviesOn_iff, twoVec_zero, twoVec_one, finWeightVal_finset, finWeightVal_finset]
    simp [S₀, S₁, w]

/-- Witness on `Fin 2` agents and `Fin 3` goods: an allocation exhibiting `EF1EnviesOn` and hence
failing `IsEF1On`. -/
theorem exists_isAllocationOn_ef1EnviesOn_not_isEF1On :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ EF1EnviesOn v A 0 1 ∧ ¬ IsEF1On v A := by
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := ∅
  let S₁ : Finset (Fin 3) := Finset.univ
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hef1e : EF1EnviesOn v A 0 1 := by
    refine ⟨⟨0, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩, fun g _ ↦ ?_⟩
    dsimp [A, v]; rw [twoVec_zero, twoVec_one, finWeightVal_sdiff_singleton, finWeightVal_finset]
    fin_cases g <;> simp [S₀, S₁, w]
  refine ⟨v, A, fun _ ↦ ⟨isAdditiveOn_finWeightVal w Set.univ, fun _ _ ↦
    Or.inr (by dsimp [v]; rw [finWeightVal_singleton])⟩, hA, hef1e,
    fun hef1 ↦ (isEF1On_iff_not_ef1EnviesOn.mp hef1) 0 1 hef1e⟩

/-- Witness on `Fin 2` agents and `Fin 3` goods: an allocation with bi-valued additive
valuations that satisfies `IsEF1On` and `IsAlphaMMS _ _ (1 / 2)` yet fails `IsMMS`. -/
theorem exists_isAllocationOn_isEF1On_not_isMMS :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBiValuedValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧ IsEF1On v A ∧
      IsAlphaMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v (1 / 2) A ∧
      ¬ IsMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v A := by
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  let M₀ : Finset (Fin 3) := {0, 1}; let M₁ : Finset (Fin 3) := {2}
  let M : Fin 2 → Set (Fin 3) := twoVec (M₀ : Set (Fin 3)) (M₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hM : IsAllocationOn Set.univ M := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  have hmms_eq : maximinShare 𝒜 (finWeightVal w) = 2 := by
    refine le_antisymm maximinShare_fin3_112_le (le_maximinShare_of_mem hfin hM fun j ↦ ?_)
    fin_cases j <;> dsimp [M]
    · rw [twoVec_zero, finWeightVal_finset]; simp [M₀, w]; norm_num
    · rw [twoVec_one, finWeightVal_finset]; simp [M₁, w]
  refine ⟨v, A, fun _ ↦ ⟨hadd, 1, 2, fun g _ ↦ ?_⟩, hA, ?_, ?_, ?_⟩
  · dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · intro i j _; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; simp [S₁, w]
  · rw [isAlphaMMS_iff]; intro i
    change (1 / 2) * maximinShare 𝒜 (finWeightVal w) ≤ finWeightVal w (A i); rw [hmms_eq]
    fin_cases i <;> dsimp [A]
    · rw [twoVec_zero, finWeightVal_finset]; simp [S₀, w]
    · rw [twoVec_one, finWeightVal_finset]; simp [S₁, w]
  · intro hmms; have h0 := isMMS_iff.mp hmms 0
    change maximinShare 𝒜 (finWeightVal w) ≤ finWeightVal w (A 0) at h0
    rw [hmms_eq] at h0; dsimp [A] at h0
    rw [twoVec_zero, finWeightVal_finset] at h0; simp [S₀, w] at h0

/-- Witness on `Fin 3` agents and `Fin 5` goods: an allocation with binary additive valuations
that satisfies exact `IsMMS` yet fails `IsEF1On`. -/
theorem exists_isAllocationOn_isMMS_not_isEF1On :
    ∃ (v : Fin 3 → Set (Fin 5) → ℝ) (A : Fin 3 → Set (Fin 5)),
      (∀ i, IsBinaryValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      IsMMS {B : Fin 3 → Set (Fin 5) | IsAllocationOn Set.univ B} v A ∧
      ¬ IsEF1On v A := by
  let 𝒜 : Set (Fin 3 → Set (Fin 5)) := {B | IsAllocationOn Set.univ B}
  let w₀ : Fin 5 → ℝ := fun _ ↦ 1
  let w₁ : Fin 5 → ℝ := fun g ↦ if g = 1 then 1 else 0
  let w₂ : Fin 5 → ℝ := fun g ↦ if g = 4 then 1 else 0
  let w : Fin 3 → Fin 5 → ℝ := threeVec w₀ w₁ w₂
  let v : Fin 3 → Set (Fin 5) → ℝ := fun i ↦ finWeightVal (w i)
  let S₀ : Finset (Fin 5) := {0}; let S₁ : Finset (Fin 5) := {1, 2, 3}
  let S₂ : Finset (Fin 5) := {4}
  let A : Fin 3 → Set (Fin 5) :=
    threeVec (S₀ : Set (Fin 5)) (S₁ : Set (Fin 5)) (S₂ : Set (Fin 5))
  have hA : IsAllocationOn Set.univ A :=
    isAllocationOn_fin3_finsets (by decide) (by decide) (by decide) (by decide)
  have hfin : 𝒜.Finite := isAllocationOn_finite (Set.toFinite Set.univ)
  have hne : 𝒜.Nonempty := ⟨A, hA⟩
  have hadd0 : IsAdditiveOn Set.univ (v 0) := isAdditiveOn_finWeightVal (w 0) Set.univ
  have hmms0 : maximinShare 𝒜 (v 0) ≤ 1 := by
    classical
    rw [maximinShare_le_iff hfin hne]; intro B hB; by_contra hgt; rw [not_le] at hgt
    have hcard_eq : ∀ j, v 0 (B j) = ((Finset.univ.filter (· ∈ B j)).card : ℝ) := fun j ↦ by
      dsimp [v, w]; rw [threeVec_zero]; simp [finWeightVal, w₀]
    have hge2 : ∀ j, (2 : ℝ) ≤ v 0 (B j) := fun j ↦ by
      have h1 : 1 < ((Finset.univ.filter (· ∈ B j)).card : ℝ) :=
        (hcard_eq j) ▸ hgt.trans_le (bundleMin_le B (v 0) j)
      have hnat : 2 ≤ (Finset.univ.filter (· ∈ B j)).card := by exact_mod_cast h1
      rw [hcard_eq j]; exact_mod_cast hnat
    have hsum := hadd0.sum_of_isAllocationOn hB (Set.toFinite Set.univ)
    have hU : v 0 Set.univ = 5 := by
      dsimp [v, w]; rw [threeVec_zero, finWeightVal_univ, Fin.sum_univ_five]; norm_num [w₀]
    rw [hU, Fin.sum_univ_three] at hsum; linarith [hge2 0, hge2 1, hge2 2]
  have hmms1 : maximinShare 𝒜 (v 1) ≤ 1 := by
    dsimp [v, w]; rw [threeVec_one]; exact maximinShare_fin5_unit_le 1
  have hmms2 : maximinShare 𝒜 (v 2) ≤ 1 := by
    dsimp [v, w]; rw [threeVec_two]; exact maximinShare_fin5_unit_le 4
  refine ⟨v, A, fun i ↦ ⟨isAdditiveOn_finWeightVal (w i) Set.univ, fun g _ ↦ ?_⟩, hA, ?_, ?_⟩
  · fin_cases i <;> dsimp [v, w] <;> rw [finWeightVal_singleton]
    · rw [threeVec_zero]; simp [w₀]
    · rw [threeVec_one]; fin_cases g <;> simp [w₁]
    · rw [threeVec_two]; fin_cases g <;> simp [w₂]
  · rw [isMMS_iff]; intro i; fin_cases i
    · have hval : v 0 (A 0) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_zero]; rw [finWeightVal_finset]; simp [S₀, w₀]
      change maximinShare 𝒜 (v 0) ≤ v 0 (A 0); linarith
    · have hval : v 1 (A 1) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_one]; rw [finWeightVal_finset]; simp [S₁, w₁]
      change maximinShare 𝒜 (v 1) ≤ v 1 (A 1); linarith
    · have hval : v 2 (A 2) = 1 := by
        dsimp [A, v, w]; simp only [threeVec_two]; rw [finWeightVal_finset]; simp [S₂, w₂]
      change maximinShare 𝒜 (v 2) ≤ v 2 (A 2); linarith
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨1, by dsimp [A]; rw [threeVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [threeVec_one] at hg; simpa using hg
    dsimp [A, v, w] at hle
    simp only [threeVec_zero, threeVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle

/-- Simultaneous `IsMMS` and `IsEF1On` witness on `Fin 2` agents and `Fin 3` goods. -/
theorem exists_isAllocationOn_isMMS_and_isEF1On :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsBiValuedValuationOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      IsMMS {B : Fin 2 → Set (Fin 3) | IsAllocationOn Set.univ B} v A ∧
      IsEF1On v A := by
  let 𝒜 : Set (Fin 2 → Set (Fin 3)) := {B | IsAllocationOn Set.univ B}
  let w : Fin 3 → ℝ := fun i ↦ if i = 2 then 2 else 1
  let v : Fin 2 → Set (Fin 3) → ℝ := fun _ ↦ finWeightVal w
  let S₀ : Finset (Fin 3) := {0, 1}; let S₁ : Finset (Fin 3) := {2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  have hadd : IsAdditiveOn Set.univ (finWeightVal w) := isAdditiveOn_finWeightVal w Set.univ
  have hmms_le : maximinShare 𝒜 (finWeightVal w) ≤ 2 := maximinShare_fin3_112_le
  refine ⟨v, A, fun _ ↦ ⟨hadd, 1, 2, fun g _ ↦ ?_⟩, hA, ?_, ?_⟩
  · dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> simp [w]
  · rw [isMMS_iff]; intro i; fin_cases i
    · have h0 : v 0 (A 0) = 2 := by
        dsimp [A, v]; rw [twoVec_zero, finWeightVal_finset]; simp [S₀, w]; norm_num
      change maximinShare 𝒜 (finWeightVal w) ≤ v 0 (A 0); linarith
    · have h1 : v 1 (A 1) = 2 := by
        dsimp [A, v]; rw [twoVec_one, finWeightVal_finset]; simp [S₁, w]
      change maximinShare 𝒜 (finWeightVal w) ≤ v 1 (A 1); linarith
  · refine IsEF1On.of_isAllocationOn_not_enviesOn hA (Set.toFinite Set.univ) (fun _ ↦ hadd)
      (fun _ g _ ↦ by dsimp [v]; rw [finWeightVal_singleton]; fin_cases g <;> norm_num [w])
      fun i j ↦ ?_
    rw [not_enviesOn_iff]; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; rw [finWeightVal_finset]
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w]; norm_num
    · simp only [twoVec_one]; rw [finWeightVal_finset]

/-- Sharpness of `0 ≤ c i` in `isEF1On_of_shift_const`: on a uniform-cardinality `r = 2`
allocation of `Fin 4`, shifting by `c = -1 < 0` can produce an `IsEF1On` valuation `v'` from a
valuation `v` that is not `IsEF1On`. -/
theorem exists_not_isEF1On_of_neg_shift :
    ∃ (v v' : Fin 2 → Set (Fin 4) → ℝ) (c : Fin 2 → ℝ) (A : Fin 2 → Set (Fin 4)),
      IsAllocationOn Set.univ A ∧
      (∀ k, (A k).Finite ∧ (A k).ncard = 2) ∧
      (∀ i, IsAdditiveOn Set.univ (v i) ∧ IsAdditiveOn Set.univ (v' i)) ∧
      (∀ i g, v' i {g} = v i {g} - c i) ∧
      (∀ i, c i < 0) ∧
      IsEF1On v' A ∧ ¬ IsEF1On v A := by
  let w₀ : Fin 4 → ℝ := fun g ↦ if g = 0 ∨ g = 1 then 0 else 1
  let w₁ : Fin 4 → ℝ := fun _ ↦ 0
  let w₀' : Fin 4 → ℝ := fun g ↦ w₀ g + 1; let w₁' : Fin 4 → ℝ := fun _ ↦ 1
  let v : Fin 2 → Set (Fin 4) → ℝ := twoVec (finWeightVal w₀) (finWeightVal w₁)
  let v' : Fin 2 → Set (Fin 4) → ℝ := twoVec (finWeightVal w₀') (finWeightVal w₁')
  let c : Fin 2 → ℝ := fun _ ↦ -1
  let S₀ : Finset (Fin 4) := {0, 1}; let S₁ : Finset (Fin 4) := {2, 3}
  let A : Fin 2 → Set (Fin 4) := twoVec (S₀ : Set (Fin 4)) (S₁ : Set (Fin 4))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, v', c, A, hA, fun k ↦ ?_, fun i ↦ ?_, fun i g ↦ ?_, fun _ ↦ by norm_num [c], ?_, ?_⟩
  · fin_cases k <;> dsimp [A]
    · rw [twoVec_zero]; exact ⟨Set.toFinite _, by simp [S₀]⟩
    · rw [twoVec_one]; exact ⟨Set.toFinite _, by simp [S₁]⟩
  · fin_cases i <;> dsimp [v, v']
    · simp only [twoVec_zero]; exact ⟨isAdditiveOn_finWeightVal _ _, isAdditiveOn_finWeightVal _ _⟩
    · simp only [twoVec_one]; exact ⟨isAdditiveOn_finWeightVal _ _, isAdditiveOn_finWeightVal _ _⟩
  · fin_cases i <;> dsimp [v, v', c]
    · simp only [twoVec_zero]; rw [finWeightVal_singleton, finWeightVal_singleton]
      dsimp [w₀']; ring
    · simp only [twoVec_one]; rw [finWeightVal_singleton, finWeightVal_singleton]
      dsimp [w₁', w₁]; ring
  · intro i j _; fin_cases i <;> fin_cases j <;> dsimp [A, v']
    · simp only [twoVec_zero]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, w₀', w₀]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, S₁, w₀', w₀]
    · simp only [twoVec_zero, twoVec_one]; refine ⟨0, by simp [S₀], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₀, S₁, w₁']
    · simp only [twoVec_one]; refine ⟨2, by simp [S₁], ?_⟩
      rw [finWeightVal_sdiff_singleton, finWeightVal_finset]; norm_num [S₁, w₁']
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨2, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [twoVec_one] at hg; simpa using hg
    dsimp [A, v] at hle; simp only [twoVec_zero, twoVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle <;> norm_num at hle

/-- Sharpness of `IsNonnegOn` in `IsEF1On.of_not_enviesOn`: for negative additive chores on
`Fin 3`, an envy-free allocation can fail `IsEF1On`. -/
theorem exists_not_isEF1On_of_not_isNonnegOn :
    ∃ (v : Fin 2 → Set (Fin 3) → ℝ) (A : Fin 2 → Set (Fin 3)),
      (∀ i, IsAdditiveOn Set.univ (v i)) ∧
      IsAllocationOn Set.univ A ∧
      (∀ i j, ¬ EnviesOn v A i j) ∧
      ¬ IsEF1On v A := by
  let w₀ : Fin 3 → ℝ := fun g ↦ if g = 0 then -1.5 else -1
  let w₁ : Fin 3 → ℝ := fun g ↦ if g = 0 then -3 else -1
  let v : Fin 2 → Set (Fin 3) → ℝ := twoVec (finWeightVal w₀) (finWeightVal w₁)
  let S₀ : Finset (Fin 3) := {0}; let S₁ : Finset (Fin 3) := {1, 2}
  let A : Fin 2 → Set (Fin 3) := twoVec (S₀ : Set (Fin 3)) (S₁ : Set (Fin 3))
  have hA : IsAllocationOn Set.univ A := isAllocationOn_fin2_finsets (by decide) (by decide)
  refine ⟨v, A, fun i ↦ ?_, hA, ?_, ?_⟩
  · fin_cases i <;> dsimp [v]
    · rw [twoVec_zero]; exact isAdditiveOn_finWeightVal _ _
    · rw [twoVec_one]; exact isAdditiveOn_finWeightVal _ _
  · intro i j; rw [not_enviesOn_iff]; fin_cases i <;> fin_cases j <;> dsimp [A, v]
    · simp only [twoVec_zero]; rw [finWeightVal_finset]
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w₀]; norm_num
    · simp only [twoVec_zero, twoVec_one]; rw [finWeightVal_finset, finWeightVal_finset]
      simp [S₀, S₁, w₁]; norm_num
    · simp only [twoVec_one]; rw [finWeightVal_finset]
  · intro hef1
    obtain ⟨g, hg, hle⟩ := hef1 0 1 ⟨1, by dsimp [A]; rw [twoVec_one]; simp [S₁]⟩
    have hgS1 : g ∈ S₁ := by dsimp [A] at hg; rw [twoVec_one] at hg; simpa using hg
    dsimp [A, v] at hle; simp only [twoVec_zero, twoVec_one] at hle
    rw [finWeightVal_sdiff_singleton, finWeightVal_finset] at hle
    fin_cases g <;> simp [S₀, S₁, w₀] at hgS1 hle <;> norm_num at hle

end Witnesses

end GameTheory
