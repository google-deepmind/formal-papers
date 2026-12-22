module

public import PaperLib.Combinatorics.Derangements.LaguerreFunctional
public import Mathlib.Combinatorics.Derangements.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Derangements.PartialInjection
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Fin.VecNotation
import TauCeti.GroupTheory.Perm.Partition

/-!
# Multiset Derangements, Cycle-Weight Enumerators, and Laguerre Integrals

This module develops colored and multiset derangements, their cycle-weight enumerators,
the algebraic and analytic Foata--Zeilberger (1988) and Even--Gillis (1976) theorems, sharp
degree bounds, the majority nonemptiness criterion, and private non-vacuity and sharpness
witnesses:

1. **Colored and multiset derangements**: `PaperLib.Equiv.Perm.colorDerangements c`,
   `PaperLib.Equiv.colorDerangementsCongr`, `PaperLib.Equiv.Perm.multisetDerangementsOn A`,
   `PaperLib.Equiv.Perm.multisetDerangements k`,
   `PaperLib.Equiv.Perm.multisetDerangementsOnEquiv`, and the enumerators
   `PaperLib.Equiv.Perm.colorDerangementPoly` and
   `PaperLib.Equiv.Perm.multisetDerangementPoly`.
2. **Foata--Zeilberger and Even--Gillis theorems**: Combining inclusion--exclusion with
   `Equiv.Perm.permExtendInjEquiv` and `Equiv.Perm.sum_pow_closedCycleCount_eq_ascPochhammer`
   (`PaperLib.Combinatorics.Derangements.PartialInjection`) yields
   `PaperLib.Equiv.Perm.multisetDerangementPoly_eq_pochhammerEval`, its `aeval` specialization,
   the analytic Foata--Zeilberger integral formula (`0 < α : ℝ`), and the Even--Gillis theorem
   (`α = 1`).
3. **Degree bounds, nonemptiness criterion, exact degree, and witnesses**: Every cycle of a color
   derangement has size ≥ 2, giving `(multisetDerangementPoly k).natDegree ≤ (∑ i, k i) / 2`.
   We prove `(multisetDerangements k).Nonempty ↔ ∀ i, 2 * k i ≤ ∑ j, k j`, construct an explicit
   derangement attaining `(∑ i, k i) / 2` cycles, deduce the exact degree `(∑ i, k i) / 2` and
   positivity of the leading coefficient, and verify private non-vacuity and sharpness witnesses
   at `![2, 2]`, `![4, 1, 1]`, and `![1, 1, 1]`.

## Main declarations

- `PaperLib.Equiv.Perm.colorDerangements`, `PaperLib.Equiv.Perm.colorDerangements_def`,
  `PaperLib.Equiv.Perm.mem_colorDerangements_iff`, `PaperLib.Equiv.Perm.colorDerangements_id`,
  `PaperLib.Equiv.colorDerangementsCongr`, `PaperLib.Equiv.Perm.multisetDerangementsOn`,
  `PaperLib.Equiv.Perm.multisetDerangements`, `PaperLib.Equiv.Perm.biUnionEquivSigmaCard`,
  `PaperLib.Equiv.Perm.multisetDerangementsOnEquiv`,
  `PaperLib.Equiv.Perm.card_multisetDerangementsOn_eq`,
  `PaperLib.Equiv.Perm.sum_pow_orbitCount_multisetDerangementsOn_eq`,
  `PaperLib.Equiv.Perm.colorDerangementPoly`, `PaperLib.Equiv.Perm.multisetDerangementPoly`,
  `PaperLib.Equiv.Perm.aeval_colorDerangementPoly`,
  `PaperLib.Equiv.Perm.aeval_multisetDerangementPoly`,
  `PaperLib.Equiv.Perm.eval_one_multisetDerangementPoly`.
- `PaperLib.Equiv.Perm.multisetDerangementPoly_eq_pochhammerEval`,
  `PaperLib.Equiv.Perm.aeval_multisetDerangementPoly_eq_pochhammerEval`,
  `PaperLib.Equiv.Perm.eval_multisetDerangementPoly_eq_integral`,
  `PaperLib.Equiv.Perm.sum_pow_orbitCount_multisetDerangementsOn_eq_integral`,
  `PaperLib.Equiv.Perm.card_multisetDerangements_eq_integral`,
  `PaperLib.Equiv.Perm.card_multisetDerangementsOn_eq_integral`.
- `PaperLib.Equiv.Perm.two_le_card_orbit_of_mem_colorDerangements`,
  `PaperLib.Equiv.Perm.two_mul_orbitCount_le_card_of_mem_colorDerangements`,
  `PaperLib.Equiv.Perm.natDegree_multisetDerangementPoly_le`,
  `PaperLib.Equiv.Perm.exists_orbitCount_eq_half_sum_of_forall_two_mul_le`,
  `PaperLib.Equiv.Perm.nonempty_multisetDerangements_iff`,
  `PaperLib.Equiv.Perm.natDegree_multisetDerangementPoly_of_forall_two_mul_le`.

## References

* Shalosh B. Ekhad, Doron Zeilberger, *Efficient Weighted Counting of Multiset Derangements*,
  arXiv:2501.04189 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped Function Nat Polynomial

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

/-! ### Section 1: Colored and Multiset Derangements -/

section ColoredDerangements

/-- The set of `c`-colored derangements of `β`: permutations `σ` with `c (σ x) ≠ c x`. -/
@[expose] def colorDerangements {β ι : Type*} (c : β → ι) : Set (Perm β) := {σ | ∀ x, c (σ x) ≠ c x}

/-- Definitional unfolding of `PaperLib.Equiv.Perm.colorDerangements`. -/
theorem colorDerangements_def {β ι : Type*} (c : β → ι) :
    colorDerangements c = {σ | ∀ x, c (σ x) ≠ c x} := rfl

/-- Membership characterization of `PaperLib.Equiv.Perm.colorDerangements`. -/
@[grind =] theorem mem_colorDerangements_iff {β ι : Type*} {c : β → ι} {σ : Perm β} :
    σ ∈ colorDerangements c ↔ ∀ x, c (σ x) ≠ c x := Iff.rfl

/-- Decidability of membership in `PaperLib.Equiv.Perm.colorDerangements c`. -/
instance instDecidablePredMemColorDerangements {β ι : Type*} [Fintype β] [DecidableEq ι]
    (c : β → ι) : DecidablePred (· ∈ colorDerangements c) :=
  fun _ ↦ decidable_of_iff (∀ _, _) mem_colorDerangements_iff.symm

/-- When `c = id`, `colorDerangements id` coincides with `derangements β`. -/
theorem colorDerangements_id (β : Type*) : colorDerangements (id : β → β) = derangements β := rfl

end ColoredDerangements

end PaperLib.Equiv.Perm

namespace PaperLib.Equiv

/-- Transport of colored derangements along a bijection `e : β₁ ≃ β₂` compatible with the color
partitions (`c₁ x = c₁ y ↔ c₂ (e x) = c₂ (e y)`). -/
@[expose] def colorDerangementsCongr {β₁ β₂ ι₁ ι₂ : Type*} (e : β₁ ≃ β₂)
    {c₁ : β₁ → ι₁} {c₂ : β₂ → ι₂} (hc : ∀ x y, c₁ x = c₁ y ↔ c₂ (e x) = c₂ (e y)) :
    PaperLib.Equiv.Perm.colorDerangements c₁ ≃ PaperLib.Equiv.Perm.colorDerangements c₂ where
  toFun σ := ⟨_root_.Equiv.permCongr e σ.val, fun y ↦ by
    simpa [_root_.Equiv.permCongr_apply] using
      (hc (σ.val (e.symm y)) (e.symm y)).not.mp (σ.property (e.symm y))⟩
  invFun τ := ⟨_root_.Equiv.permCongr e.symm τ.val, fun x ↦ by
    simpa [_root_.Equiv.permCongr_apply, hc] using τ.property (e x)⟩
  left_inv σ := Subtype.ext (by ext x; simp)
  right_inv τ := Subtype.ext (by ext y; simp)

/-- Underlying permutation of `PaperLib.Equiv.colorDerangementsCongr`. -/
@[simp] theorem colorDerangementsCongr_apply_coe {β₁ β₂ ι₁ ι₂ : Type*} (e : β₁ ≃ β₂)
    {c₁ : β₁ → ι₁} {c₂ : β₂ → ι₂} (hc : ∀ x y, c₁ x = c₁ y ↔ c₂ (e x) = c₂ (e y))
    (σ : PaperLib.Equiv.Perm.colorDerangements c₁) :
    ((colorDerangementsCongr e hc σ : _root_.Equiv.Perm β₂)) = _root_.Equiv.permCongr e σ.val := rfl

/-- Underlying permutation of the inverse of `PaperLib.Equiv.colorDerangementsCongr`. -/
@[simp] theorem colorDerangementsCongr_symm_apply_coe {β₁ β₂ ι₁ ι₂ : Type*} (e : β₁ ≃ β₂)
    {c₁ : β₁ → ι₁} {c₂ : β₂ → ι₂} (hc : ∀ x y, c₁ x = c₁ y ↔ c₂ (e x) = c₂ (e y))
    (τ : PaperLib.Equiv.Perm.colorDerangements c₂) :
    (((colorDerangementsCongr e hc).symm τ : _root_.Equiv.Perm β₁)) =
      _root_.Equiv.permCongr e.symm τ.val := rfl

/-- `PaperLib.Equiv.colorDerangementsCongr` preserves `TauCeti.orbitCount`. -/
theorem orbitCount_colorDerangementsCongr {β₁ β₂ ι₁ ι₂ : Type*} (e : β₁ ≃ β₂)
    {c₁ : β₁ → ι₁} {c₂ : β₂ → ι₂} (hc : ∀ x y, c₁ x = c₁ y ↔ c₂ (e x) = c₂ (e y))
    (σ : PaperLib.Equiv.Perm.colorDerangements c₁) :
    TauCeti.orbitCount (colorDerangementsCongr e hc σ : _root_.Equiv.Perm β₂) =
      TauCeti.orbitCount σ.val := by
  rw [colorDerangementsCongr_apply_coe, _root_.Equiv.orbitCount_permCongr]

end PaperLib.Equiv

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section MultisetDerangements

/-- Multiset derangements on a block family `A : ι → Finset α`: permutations of
`Finset.univ.biUnion A` moving every element out of every block `A i` containing it. -/
@[expose] def multisetDerangementsOn {α ι : Type*} [DecidableEq α] [Fintype ι] (A : ι → Finset α) :
    Set (Perm (Finset.univ.biUnion A)) :=
  {σ | ∀ i (x : Finset.univ.biUnion A), x.val ∈ A i → (σ x).val ∉ A i}

/-- Definitional unfolding of `PaperLib.Equiv.Perm.multisetDerangementsOn`. -/
theorem multisetDerangementsOn_def {α ι : Type*} [DecidableEq α] [Fintype ι] (A : ι → Finset α) :
    multisetDerangementsOn A =
      {σ | ∀ i (x : Finset.univ.biUnion A), x.val ∈ A i → (σ x).val ∉ A i} := rfl

/-- Membership characterization of `PaperLib.Equiv.Perm.multisetDerangementsOn`. -/
@[grind =] theorem mem_multisetDerangementsOn_iff {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} {σ : Perm (Finset.univ.biUnion A)} :
    σ ∈ multisetDerangementsOn A ↔
      ∀ i (x : Finset.univ.biUnion A), x.val ∈ A i → (σ x).val ∉ A i := Iff.rfl

/-- Decidability of membership in `PaperLib.Equiv.Perm.multisetDerangementsOn A`. -/
instance instDecidablePredMemMultisetDerangementsOn {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) : DecidablePred (· ∈ multisetDerangementsOn A) :=
  fun _ ↦ decidable_of_iff (∀ _ _, _) mem_multisetDerangementsOn_iff.symm

/-- Canonical multiset derangements with color multiplicities `k : ι → ℕ`. -/
@[expose] def multisetDerangements {ι : Type*} (k : ι → ℕ) : Set (Perm (Σ i : ι, Fin (k i))) :=
  colorDerangements Sigma.fst

/-- Definitional unfolding of `PaperLib.Equiv.Perm.multisetDerangements`. -/
theorem multisetDerangements_def {ι : Type*} (k : ι → ℕ) :
    multisetDerangements k = colorDerangements Sigma.fst := rfl

/-- Membership characterization of `PaperLib.Equiv.Perm.multisetDerangements`. -/
@[grind =] theorem mem_multisetDerangements_iff {ι : Type*} {k : ι → ℕ}
    {σ : Perm (Σ i : ι, Fin (k i))} : σ ∈ multisetDerangements k ↔ ∀ x, (σ x).1 ≠ x.1 := Iff.rfl

/-- Decidability of membership in `PaperLib.Equiv.Perm.multisetDerangements k`. -/
instance instDecidablePredMemMultisetDerangements {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) : DecidablePred (· ∈ multisetDerangements k) :=
  fun _ ↦ decidable_of_iff (∀ _, _) mem_multisetDerangements_iff.symm

/-- Flattening `Finset.univ.biUnion A` to `Σ i : ι, Fin (A i).card` for a pairwise-disjoint
block family `A : ι → Finset α`. -/
noncomputable def biUnionEquivSigmaCard {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A)) :
    ↥(Finset.univ.biUnion A) ≃ Σ i : ι, Fin (A i).card :=
  let e1 : (Σ i : ι, ↥(A i)) ≃ ↥(Finset.univ.biUnion A) :=
    _root_.Equiv.ofBijective (fun p ↦ ⟨p.2.val, mem_biUnion.mpr ⟨p.1, mem_univ p.1, p.2.property⟩⟩)
      ⟨by
        rintro ⟨i, ⟨a, ha⟩⟩ ⟨j, ⟨b, hb⟩⟩ h; obtain rfl : a = b := congrArg Subtype.val h
        have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hA hne) ha hb
        subst hij; rfl,
      fun ⟨a, ha⟩ ↦ by obtain ⟨i, -, hi⟩ := mem_biUnion.mp ha; exact ⟨⟨i, ⟨a, hi⟩⟩, rfl⟩⟩
  e1.symm.trans (_root_.Equiv.sigmaCongrRight fun i ↦
    (Fintype.equivFin (A i)).trans (finCongr (Fintype.card_coe (A i))))

private theorem biUnionEquivSigmaCard_fst_eq_iff {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A))
    (x : ↥(Finset.univ.biUnion A)) (i : ι) :
    (biUnionEquivSigmaCard hA x).1 = i ↔ x.val ∈ A i := by
  have hx := (biUnionEquivSigmaCard hA).symm_apply_apply x
  set p := biUnionEquivSigmaCard hA x
  have hmem : ((biUnionEquivSigmaCard hA).symm p).val ∈ A p.1 := by
    dsimp [biUnionEquivSigmaCard]
    exact ((Fintype.equivFin (A p.1)).symm ((finCongr (Fintype.card_coe
        (A p.1))).symm p.2)).property
  rw [hx] at hmem
  exact ⟨by rintro rfl; exact hmem,
    fun hi ↦ by by_contra hne; exact Finset.disjoint_left.mp (hA hne) hmem hi⟩

/-- Explicit bijection between `multisetDerangementsOn A` and canonical
`multisetDerangements (fun i ↦ (A i).card)` for any pairwise-disjoint family `A : ι → Finset α`. -/
@[expose] noncomputable def multisetDerangementsOnEquiv {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A)) :
    multisetDerangementsOn A ≃ multisetDerangements (fun i ↦ (A i).card) :=
  let e := biUnionEquivSigmaCard hA
  _root_.Equiv.subtypeEquiv (_root_.Equiv.permCongr e) fun σ ↦ by
    rw [mem_multisetDerangementsOn_iff, mem_multisetDerangements_iff]
    refine ⟨fun hσ y hfst ↦ ?_, fun hσ i x hx hσx ↦ ?_⟩
    · have hy := e.apply_symm_apply y; set x := e.symm y
      have heq : (e.permCongr σ y).1 = (e (σ x)).1 := by simp [_root_.Equiv.permCongr_apply, x]
      rw [heq, ← hy] at hfst
      exact hσ (e x).1 x ((biUnionEquivSigmaCard_fst_eq_iff hA x _).mp rfl)
        ((biUnionEquivSigmaCard_fst_eq_iff hA (σ x) _).mp hfst)
    · have hne := hσ (e x)
      simp only [_root_.Equiv.permCongr_apply, _root_.Equiv.symm_apply_apply] at hne
      exact hne (((biUnionEquivSigmaCard_fst_eq_iff hA (σ x) i).mpr hσx).trans
        ((biUnionEquivSigmaCard_fst_eq_iff hA x i).mpr hx).symm)

/-- Underlying permutation of `PaperLib.Equiv.Perm.multisetDerangementsOnEquiv`. -/
@[simp] theorem multisetDerangementsOnEquiv_apply_coe {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A)) (σ : multisetDerangementsOn A) :
    ((multisetDerangementsOnEquiv hA σ : Perm (Σ i : ι, Fin (A i).card))) =
      (biUnionEquivSigmaCard hA).permCongr σ.val := rfl

/-- `PaperLib.Equiv.Perm.multisetDerangementsOnEquiv` preserves `TauCeti.orbitCount`. -/
theorem orbitCount_multisetDerangementsOnEquiv {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A)) (σ : multisetDerangementsOn A) :
    TauCeti.orbitCount (multisetDerangementsOnEquiv hA σ : Perm (Σ i : ι, Fin (A i).card)) =
      TauCeti.orbitCount σ.val := by
  rw [multisetDerangementsOnEquiv_apply_coe, _root_.Equiv.orbitCount_permCongr]

/-- Cardinality equality between `multisetDerangementsOn A` and
`multisetDerangements (fun i ↦ (A i).card)` for pairwise-disjoint `A`. -/
theorem card_multisetDerangementsOn_eq {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {A : ι → Finset α} (hA : Pairwise (_root_.Disjoint on A)) :
    (multisetDerangementsOn A).toFinset.card =
      (multisetDerangements (fun i ↦ (A i).card)).toFinset.card := by
  rw [Set.toFinset_card, Set.toFinset_card]
  exact Fintype.card_congr (multisetDerangementsOnEquiv hA)

/-- Orbit-count sum equality between `multisetDerangementsOn A` and
`multisetDerangements (fun i ↦ (A i).card)` for pairwise-disjoint `A`. -/
theorem sum_pow_orbitCount_multisetDerangementsOn_eq {α ι R : Type*} [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [CommSemiring R] {A : ι → Finset α}
    (hA : Pairwise (_root_.Disjoint on A)) (a : R) :
    ∑ σ ∈ (multisetDerangementsOn A).toFinset, a ^ TauCeti.orbitCount σ =
      ∑ σ ∈ (multisetDerangements (fun i ↦ (A i).card)).toFinset, a ^ TauCeti.orbitCount σ := by
  rw [← Finset.sum_coe_sort (multisetDerangementsOn A).toFinset,
    ← Finset.sum_coe_sort (multisetDerangements (fun i ↦ (A i).card)).toFinset]
  let e1 : (multisetDerangementsOn A).toFinset ≃ multisetDerangementsOn A :=
    _root_.Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset
  let e2 : (multisetDerangements (fun i ↦ (A i).card)).toFinset ≃
      multisetDerangements (fun i ↦ (A i).card) :=
    _root_.Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset
  exact Fintype.sum_equiv ((e1.trans (multisetDerangementsOnEquiv hA)).trans e2.symm) _ _
    fun _ ↦ by simp [e1, e2]
end MultisetDerangements
section CycleEnumeratorPoly
/-- Cycle-weight enumerator polynomial `∑ σ ∈ (colorDerangements c).toFinset, X ^ orbitCount σ`. -/
noncomputable def colorDerangementPoly {β ι : Type*} [Fintype β] [DecidableEq ι]
    (c : β → ι) : ℤ[X] := by
  classical exact ∑ σ ∈ (colorDerangements c).toFinset, Polynomial.X ^ TauCeti.orbitCount σ

/-- Definitional expansion of `PaperLib.Equiv.Perm.colorDerangementPoly`. -/
theorem colorDerangementPoly_def {β ι : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]
    (c : β → ι) :
    colorDerangementPoly c =
      ∑ σ ∈ (colorDerangements c).toFinset, Polynomial.X ^ TauCeti.orbitCount σ := by
  classical dsimp [colorDerangementPoly]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Cycle-weight enumerator polynomial of canonical multiset derangements. -/
noncomputable def multisetDerangementPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) : ℤ[X] :=
  colorDerangementPoly (Sigma.fst : (Σ i : ι, Fin (k i)) → ι)

/-- Definitional expansion of `PaperLib.Equiv.Perm.multisetDerangementPoly`. -/
theorem multisetDerangementPoly_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    multisetDerangementPoly k =
      ∑ σ ∈ (multisetDerangements k).toFinset, Polynomial.X ^ TauCeti.orbitCount σ := by
  dsimp [multisetDerangementPoly]; rw [colorDerangementPoly_def]
  exact Finset.sum_congr (by ext; rw [Set.mem_toFinset, Set.mem_toFinset]; rfl) fun _ _ ↦ rfl

/-- Evaluation of `colorDerangementPoly c` via `Polynomial.aeval a`. -/
theorem aeval_colorDerangementPoly {β ι R : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]
    [CommRing R] (c : β → ι) (a : R) :
    Polynomial.aeval a (colorDerangementPoly c) =
      ∑ σ ∈ (colorDerangements c).toFinset, a ^ TauCeti.orbitCount σ := by
  rw [colorDerangementPoly_def, map_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Evaluation of `multisetDerangementPoly k` via `Polynomial.aeval a`. -/
theorem aeval_multisetDerangementPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (k : ι → ℕ) (a : R) :
    Polynomial.aeval a (multisetDerangementPoly k) =
      ∑ σ ∈ (multisetDerangements k).toFinset, a ^ TauCeti.orbitCount σ := by
  rw [multisetDerangementPoly_def, map_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Evaluating `multisetDerangementPoly k` at `1 : ℤ` yields the multiset derangement count. -/
theorem eval_one_multisetDerangementPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    (multisetDerangementPoly k).eval 1 = ((multisetDerangements k).toFinset.card : ℤ) := by
  have h := aeval_multisetDerangementPoly k (1 : ℤ); simpa using h

end CycleEnumeratorPoly

/-! ### Section 2: Foata--Zeilberger and Even--Gillis Theorems -/

section FoataZeilberger

private def fiberInj {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (f : (i : ι) → Finset (Fin (k i))) (σ : Perm (Σ i, Fin (k i)))
    (hσ : ∀ v ∈ Finset.univ.sigma f, (σ v).1 = v.1) (i : ι) : ↥(f i) ↪ Fin (k i) :=
  ⟨fun ⟨a, ha⟩ ↦ Fin.cast (congrArg k (hσ ⟨i, a⟩ (mem_sigma.mpr ⟨mem_univ i, ha⟩))) (σ ⟨i, a⟩).2,
    fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h ↦ by
      have hc₁ := hσ ⟨i, a₁⟩ (mem_sigma.mpr ⟨mem_univ i, ha₁⟩)
      have hc₂ := hσ ⟨i, a₂⟩ (mem_sigma.mpr ⟨mem_univ i, ha₂⟩)
      have h' : σ ⟨i, a₁⟩ = σ ⟨i, a₂⟩ := Sigma.ext (hc₁.trans hc₂.symm)
        ((Fin.heq_ext_iff (congrArg k (hc₁.trans hc₂.symm))).mpr
          (by simpa using congrArg Fin.val h))
      exact Subtype.ext (eq_of_heq (Sigma.ext_iff.mp (σ.injective h')).2)⟩

private noncomputable def fiberPermSplitEquiv {ι : Type*} [Fintype ι]
    {k : ι → ℕ} (f : (i : ι) → Finset (Fin (k i))) :
    {σ : Perm (Σ i, Fin (k i)) // ∀ v ∈ Finset.univ.sigma f, (σ v).1 = v.1} ≃
      Σ ψ : ((i : ι) → (↥(f i) ↪ Fin (k i))),
        {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥(Finset.univ.sigma f),
          σ v.val = ⟨v.val.1, ψ v.val.1 ⟨v.val.2, (mem_sigma.mp v.property).2⟩⟩} :=
  { toFun := fun ⟨σ, hσ⟩ ↦
      ⟨fiberInj f σ hσ, ⟨σ, fun ⟨⟨i, a⟩, ha⟩ ↦ by
        have hc := hσ ⟨i, a⟩ ha
        refine Sigma.ext hc ?_
        rw [Fin.heq_ext_iff (congrArg k hc)]
        rfl⟩⟩
    invFun := fun ⟨_, σ⟩ ↦ ⟨σ.val, fun v hv ↦ by rw [σ.property ⟨v, hv⟩]⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨ψ, σ⟩ ↦ by
      have hψ : fiberInj f σ.val (fun v hv ↦ by rw [σ.property ⟨v, hv⟩]) = ψ := by
        ext i ⟨a, ha⟩
        have h := σ.property ⟨⟨i, a⟩, mem_sigma.mpr ⟨mem_univ i, ha⟩⟩
        change (σ.val ⟨i, a⟩).2.val = (ψ i ⟨a, ha⟩).val
        rw [h]
      refine Sigma.ext hψ ((Subtype.heq_iff_coe_eq ?_).mpr rfl)
      intro τ; simp only [hψ] }

/-- **Algebraic Foata--Zeilberger Theorem**: over `ℤ[X]`, the cycle-weight enumerator of multiset
derangements equals
`(-1) ^ (∑ i, k i) • pochhammerEval X (∏ i, clearedGenLaguerre ℤ[X] (X - 1) (k i))`. -/
theorem multisetDerangementPoly_eq_pochhammerEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) :
    multisetDerangementPoly k =
      (-1 : ℤ) ^ (∑ i, k i) •
        Polynomial.pochhammerEval (Polynomial.X : ℤ[X])
          (∏ i : ι, Polynomial.clearedGenLaguerre ℤ[X] (Polynomial.X - 1) (k i)) := by
  classical
  let x : ℤ[X] := Polynomial.X
  rw [multisetDerangementPoly_def]
  have hfilt : (∑ σ ∈ (multisetDerangements k).toFinset, x ^ TauCeti.orbitCount σ) =
      ∑ σ : Perm (Σ i, Fin (k i)),
        (if σ ∈ multisetDerangements k then (1 : ℤ[X]) else 0) * x ^ TauCeti.orbitCount σ := by
    have h1 : ∀ σ : Perm (Σ i, Fin (k i)),
        (if σ ∈ multisetDerangements k then (1 : ℤ[X]) else 0) * x ^ TauCeti.orbitCount σ =
          if σ ∈ (multisetDerangements k).toFinset then x ^ TauCeti.orbitCount σ else 0 :=
      fun σ ↦ by by_cases h : σ ∈ multisetDerangements k <;> simp [h]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hie : ∀ σ : Perm (Σ i, Fin (k i)),
      (if σ ∈ multisetDerangements k then (1 : ℤ[X]) else 0) =
        ∑ s : Finset (Σ i, Fin (k i)),
          (-1 : ℤ[X]) ^ s.card * if ∀ v ∈ s, (σ v).1 = v.1 then 1 else 0 := by
    intro σ
    have hprod : (if σ ∈ multisetDerangements k then (1 : ℤ[X]) else 0) =
        ∏ v : Σ i, Fin (k i), ((-if (σ v).1 = v.1 then (1 : ℤ[X]) else 0) + 1) := by
      split_ifs with hσ
      · exact (Finset.prod_eq_one fun v _ ↦ by simp [hσ v]).symm
      · rw [mem_multisetDerangements_iff] at hσ; push Not at hσ
        obtain ⟨v, hv⟩ := hσ; exact (Finset.prod_eq_zero (mem_univ v) (by simp [hv])).symm
    rw [hprod, Fintype.prod_add]
    refine Fintype.sum_congr _ _ fun s ↦ ?_
    rw [prod_const_one, mul_one, Finset.prod_neg]
    congr 1
    by_cases hs : ∀ v ∈ s, (σ v).1 = v.1
    · rw [ite_eq_left hs]; exact Finset.prod_eq_one fun v hv ↦ ite_eq_left (hs v hv)
    · rw [ite_eq_right hs]; push Not at hs; obtain ⟨v, hvs, hvn⟩ := hs
      exact Finset.prod_eq_zero hvs (ite_eq_right hvn)
  rw [hfilt]; simp_rw [hie, Finset.sum_mul]; rw [Finset.sum_comm]
  let eCompl : Finset (Σ i, Fin (k i)) ≃ ((i : ι) → Finset (Fin (k i))) :=
    { toFun := fun s i ↦ (Finset.univ.filter fun a : Fin (k i) ↦ (⟨i, a⟩ : Σ i, Fin (k i)) ∈ s)ᶜ
      invFun := fun g ↦ Finset.univ.sigma fun i ↦ (g i)ᶜ
      left_inv := fun s ↦ Finset.ext fun ⟨i, a⟩ ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ Finset.ext fun a ↦ by simp }
  rw [← eCompl.symm.sum_comp]
  have hinner_eval : ∀ g : (i : ι) → Finset (Fin (k i)),
      (∑ σ : Perm (Σ i, Fin (k i)),
        (-1 : ℤ[X]) ^ (eCompl.symm g).card *
          (if ∀ v ∈ eCompl.symm g, (σ v).1 = v.1 then (1 : ℤ[X]) else 0) *
          x ^ TauCeti.orbitCount σ) =
      (-1 : ℤ[X]) ^ (∑ i, (k i - (g i).card)) *
        (∏ i, (ascPochhammer ℤ[X] (k i - (g i).card)).eval (x + ((g i).card : ℤ[X]))) *
        (ascPochhammer ℤ[X] (∑ i, (g i).card)).eval x := by
    intro g
    let f : (i : ι) → Finset (Fin (k i)) := fun i ↦ (g i)ᶜ
    let s := Finset.univ.sigma f
    have hfc : ∀ i, (f i).card = k i - (g i).card ∧ k i - (f i).card = (g i).card := fun i ↦ by
      have h1 : (f i).card = k i - (g i).card := by simp [f, Finset.card_compl]
      have hle : (g i).card ≤ k i := by simpa using (g i).card_le_univ
      exact ⟨h1, by rw [h1]; omega⟩
    have hscard : (eCompl.symm g).card = ∑ i, (k i - (g i).card) := by
      change s.card = _; rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ (hfc i).1
    have hsum_sub : (∑ σ : Perm (Σ i, Fin (k i)),
        (-1 : ℤ[X]) ^ (eCompl.symm g).card *
          (if ∀ v ∈ eCompl.symm g, (σ v).1 = v.1 then (1 : ℤ[X]) else 0) *
          x ^ TauCeti.orbitCount σ) =
        (-1 : ℤ[X]) ^ (∑ i, (k i - (g i).card)) *
          ∑ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v ∈ s, (σ v).1 = v.1},
            x ^ TauCeti.orbitCount σ.val := by
      have hite : ∀ σ : Perm (Σ i, Fin (k i)),
          (-1 : ℤ[X]) ^ (eCompl.symm g).card *
            (if ∀ v ∈ eCompl.symm g, (σ v).1 = v.1 then (1 : ℤ[X]) else 0) *
            x ^ TauCeti.orbitCount σ =
          if ∀ v ∈ s, (σ v).1 = v.1 then
            (-1 : ℤ[X]) ^ (∑ i, (k i - (g i).card)) * x ^ TauCeti.orbitCount σ else 0 := fun σ ↦ by
        have hs_eq : eCompl.symm g = s := rfl
        rw [hscard, hs_eq]
        by_cases h : ∀ v ∈ s, (σ v).1 = v.1
        · rw [ite_eq_left h, ite_eq_left h, mul_one]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]
      simp_rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]; congr 1
      rw [← Finset.sum_coe_sort
        (Finset.univ.filter fun σ : Perm (Σ i, Fin (k i)) ↦ ∀ v ∈ s, (σ v).1 = v.1)]
      exact Fintype.sum_equiv (_root_.Equiv.subtypeEquivRight fun σ ↦ by simp) _ _ fun _ ↦ rfl
    rw [hsum_sub, ← (fiberPermSplitEquiv f).symm.sum_comp, Fintype.sum_sigma]
    dsimp [fiberPermSplitEquiv]
    have hsplit : ∀ ψ : (i : ι) → (↥(f i) ↪ Fin (k i)),
        (∑ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥s,
            σ v.val = ⟨v.val.1, ψ v.val.1 ⟨v.val.2, (mem_sigma.mp v.property).2⟩⟩},
          x ^ TauCeti.orbitCount σ.val) =
        (∏ i, x ^ closedCycleCount (f i) (ψ i)) *
          (ascPochhammer ℤ[X] (∑ i, (g i).card)).eval x := by
      intro ψ
      let Φ : ↥s ↪ (Σ i, Fin (k i)) :=
        ⟨fun v ↦ ⟨v.val.1, ψ v.val.1 ⟨v.val.2, (mem_sigma.mp v.property).2⟩⟩, by
          rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ h; dsimp at h
          obtain rfl : i = j := congrArg Sigma.fst h
          exact Subtype.ext (Sigma.ext rfl (heq_of_eq (congrArg (Subtype.val : ↥(f i) → Fin (k i))
            ((ψ i).injective (eq_of_heq (Sigma.ext_iff.mp h).2)))))⟩
      have heqσ : ∀ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥s, σ v.val = Φ v},
          TauCeti.orbitCount σ.val = (∑ i, closedCycleCount (f i) (ψ i)) +
            TauCeti.orbitCount (permExtendInjEquiv s Φ σ) := fun σ ↦ by
        rw [orbitCount_permExtendInjEquiv s Φ σ, closedCycleCount_sigma f ψ]
      have hcard_compl : Fintype.card {v : Σ i, Fin (k i) // v ∉ s} = ∑ i, (g i).card := by
        rw [Fintype.card_subtype_compl, Fintype.card_sigma, Fintype.card_coe s]
        simp_rw [Fintype.card_fin, s, Finset.card_sigma, (hfc _).1]
        have hsum_eq : (∑ i, (k i - (g i).card)) + ∑ i, (g i).card = ∑ i, k i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦
            Nat.sub_add_cancel (by simpa using (g i).card_le_univ)
        omega
      have h1 : (∑ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥s, σ v.val = Φ v},
            x ^ TauCeti.orbitCount σ.val) = (∏ i, x ^ closedCycleCount (f i) (ψ i)) *
            ∑ τ : Perm {v : Σ i, Fin (k i) // v ∉ s}, x ^ TauCeti.orbitCount τ := by
        simp_rw [heqσ, pow_add, ← Finset.mul_sum, Finset.prod_pow_eq_pow_sum]; congr 1
        exact (permExtendInjEquiv s Φ).sum_comp
          (fun τ : Perm {v : Σ i, Fin (k i) // v ∉ s} ↦ x ^ TauCeti.orbitCount τ)
      have hev_poch : ∀ n : ℕ, (ascPochhammer ℤ[X] n).eval x = ascPochhammer ℤ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast, ih, ascPochhammer_succ_right]
      change ∑ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥s, σ v.val = Φ v},
        x ^ TauCeti.orbitCount σ.val = _
      rw [h1, show (∑ τ : Perm {v : Σ i, Fin (k i) // v ∉ s}, x ^ TauCeti.orbitCount τ) =
          ascPochhammer ℤ (Fintype.card {v : Σ i, Fin (k i) // v ∉ s}) from
        sum_X_pow_orbitCount ℤ, hcard_compl, hev_poch]
    rw [show (∑ ψ : (i : ι) → (↥(f i) ↪ Fin (k i)),
          ∑ σ : {σ : Perm (Σ i, Fin (k i)) // ∀ v : ↥s,
            σ v.val = ⟨v.val.1, ψ v.val.1 ⟨v.val.2, (mem_sigma.mp v.property).2⟩⟩},
          x ^ TauCeti.orbitCount σ.val) =
        ∑ ψ : (i : ι) → (↥(f i) ↪ Fin (k i)),
          (∏ i, x ^ closedCycleCount (f i) (ψ i)) *
            (ascPochhammer ℤ[X] (∑ i, (g i).card)).eval x from
      Finset.sum_congr rfl fun ψ _ ↦ hsplit ψ]
    have hps : (∑ ψ : (i : ι) → (↥(f i) ↪ Fin (k i)), ∏ i, x ^ closedCycleCount (f i) (ψ i)) =
        ∏ i : ι, ∑ ψi : ↥(f i) ↪ Fin (k i), x ^ closedCycleCount (f i) ψi := by
      convert (Finset.prod_univ_sum (fun i : ι ↦ (Finset.univ : Finset (↥(f i) ↪ Fin (k i))))
        (fun i (ψi : ↥(f i) ↪ Fin (k i)) ↦ x ^ closedCycleCount (f i) ψi)).symm
      ext; simp
    rw [← Finset.sum_mul, hps]
    simp_rw [sum_pow_closedCycleCount_eq_ascPochhammer x, Fintype.card_fin, (hfc _).2, (hfc _).1]
    ring
  simp_rw [hinner_eval]
  let piRange : Finset (ι → ℕ) := Fintype.piFinset fun i : ι ↦ Finset.range (k i + 1)
  have hmaps : Set.MapsTo (fun (g : (i : ι) → Finset (Fin (k i))) (i : ι) ↦ (g i).card)
      (Finset.univ : Finset ((i : ι) → Finset (Fin (k i)))) (piRange : Set (ι → ℕ)) := fun g _ ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using (g i).card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ m ∈ piRange,
      (∑ g ∈ Finset.univ.filter (fun g : (i : ι) → Finset (Fin (k i)) ↦ (fun i ↦ (g i).card) = m),
        (-1 : ℤ[X]) ^ (∑ i, (k i - (g i).card)) *
          (∏ i, (ascPochhammer ℤ[X] (k i - (g i).card)).eval (x + ((g i).card : ℤ[X]))) *
          (ascPochhammer ℤ[X] (∑ i, (g i).card)).eval x) =
      (-1 : ℤ[X]) ^ (∑ i, k i) *
        ((∏ i, (-1 : ℤ[X]) ^ m i * ((k i).choose (m i) : ℤ[X]) *
            (ascPochhammer ℤ[X] (k i - m i)).eval (x + (m i : ℤ[X]))) *
          (ascPochhammer ℤ[X] (∑ i, m i)).eval x) := by
    intro m hm; rw [Fintype.mem_piFinset] at hm
    have hmle : ∀ i, m i ≤ k i := fun i ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    have hsign : (-1 : ℤ[X]) ^ (∑ i, (k i - m i)) =
        (-1 : ℤ[X]) ^ (∑ i, k i) * ∏ i, (-1 : ℤ[X]) ^ m i := by
      have hsum_k : (∑ i, (k i - m i)) + ∑ i, m i = ∑ i, k i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmle i)
      rw [← hsum_k, pow_add, Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, mul_one]
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : (i : ι) → Finset (Fin (k i)) ↦
        (fun i ↦ (g i).card) = m),
        (-1 : ℤ[X]) ^ (∑ i, (k i - (g i).card)) *
          (∏ i, (ascPochhammer ℤ[X] (k i - (g i).card)).eval (x + ((g i).card : ℤ[X]))) *
          (ascPochhammer ℤ[X] (∑ i, (g i).card)).eval x =
        (-1 : ℤ[X]) ^ (∑ i, k i) * (∏ i, (-1 : ℤ[X]) ^ m i) *
          (∏ i, (ascPochhammer ℤ[X] (k i - m i)).eval (x + (m i : ℤ[X]))) *
          (ascPochhammer ℤ[X] (∑ i, m i)).eval x := fun g hg ↦ by
      have hgm : ∀ i, (g i).card = m i := congrFun (Finset.mem_filter.mp hg).2
      simp_rw [hgm, hsign]
    have hcard_fib :
        (Finset.univ.filter (fun g : (i : ι) → Finset (Fin (k i)) ↦
          (fun i ↦ (g i).card) = m)).card = ∏ i, (k i).choose (m i) := by
      have hfilt_eq : Finset.univ.filter (fun g : (i : ι) → Finset (Fin (k i)) ↦
          (fun i ↦ (g i).card) = m) =
          Fintype.piFinset (fun i ↦ Finset.powersetCard (m i) Finset.univ) := by
        ext g; simp [Fintype.mem_piFinset, funext_iff, Finset.mem_powersetCard]
      rw [hfilt_eq, Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_fib, nsmul_eq_mul, Nat.cast_prod]
    simp_rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  congr 1
  have hprod_sum : (∏ i : ι, Polynomial.clearedGenLaguerre ℤ[X] (x - 1) (k i)) =
      ∑ m ∈ piRange,
        Polynomial.C (∏ i, (-1 : ℤ[X]) ^ m i * ((k i).choose (m i) : ℤ[X]) *
          (ascPochhammer ℤ[X] (k i - m i)).eval (x + (m i : ℤ[X]))) *
        Polynomial.X ^ (∑ i, m i) := by
    simp_rw [Polynomial.clearedGenLaguerre_def]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show x - 1 + (m i : ℤ[X]) + 1 = x + (m i : ℤ[X]) by ring]
  rw [hprod_sum, Polynomial.pochhammerEval_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.pochhammerEval_C_mul, Polynomial.pochhammerEval_X_pow]

/-- Algebraic Foata--Zeilberger specialization via `Polynomial.aeval a` over any `CommRing R`. -/
theorem aeval_multisetDerangementPoly_eq_pochhammerEval {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (a : R) (k : ι → ℕ) :
    Polynomial.aeval a (multisetDerangementPoly k) =
      (-1 : R) ^ (∑ i, k i) *
        Polynomial.pochhammerEval a
          (∏ i : ι, Polynomial.clearedGenLaguerre R (a - 1) (k i)) := by
  have h := congrArg (Polynomial.aeval a) (multisetDerangementPoly_eq_pochhammerEval k)
  rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← AlgHom.coe_toRingHom, ← Polynomial.map_pochhammerEval _ (Polynomial.X : ℤ[X]),
    Polynomial.map_prod] at h
  simpa [Polynomial.map_clearedGenLaguerre] using h

/-- **Analytic Foata--Zeilberger Theorem**: for `0 < α : ℝ`,
`aeval α (multisetDerangementPoly k)` equals the Gamma-weighted generalized Laguerre integral. -/
theorem eval_multisetDerangementPoly_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (k : ι → ℕ) :
    Polynomial.aeval α (multisetDerangementPoly k) =
      (-1 : ℝ) ^ (∑ i, k i) * (Real.Gamma α)⁻¹ * (∏ i : ι, ((k i)! : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (∏ i : ι, (Polynomial.genLaguerre ℝ (α - 1) (k i)).eval x) *
            (x ^ (α - 1) * Real.exp (-x)) := by
  rw [aeval_multisetDerangementPoly_eq_pochhammerEval α k,
    ← Polynomial.inv_gamma_mul_integral_poly_mul_rpow_sub_one_exp_neg hα]
  have hint : ∫ x in Set.Ioi (0 : ℝ),
      (∏ i : ι, Polynomial.clearedGenLaguerre ℝ (α - 1) (k i)).eval x *
        (x ^ (α - 1) * Real.exp (-x)) =
      (∏ i : ι, ((k i)! : ℝ)) * ∫ x in Set.Ioi (0 : ℝ),
        (∏ i : ι, (Polynomial.genLaguerre ℝ (α - 1) (k i)).eval x) *
          (x ^ (α - 1) * Real.exp (-x)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp [Polynomial.clearedGenLaguerre_eq_factorial_mul_genLaguerre, Polynomial.eval_prod,
        Finset.prod_mul_distrib]; ring
  rw [hint]; ring

/-- **Analytic Foata--Zeilberger Theorem** for any pairwise-disjoint block family
`A : ι → Finset γ` and `0 < α : ℝ`. -/
theorem sum_pow_orbitCount_multisetDerangementsOn_eq_integral {γ ι : Type*} [DecidableEq γ]
    [Fintype ι] {A : ι → Finset γ} (hA : Pairwise (_root_.Disjoint on A))
    {α : ℝ} (hα : 0 < α) :
    ∑ σ ∈ (multisetDerangementsOn A).toFinset, α ^ TauCeti.orbitCount σ =
      (-1 : ℝ) ^ (∑ i, (A i).card) * (Real.Gamma α)⁻¹ * (∏ i : ι, (((A i).card)! : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (∏ i : ι, (Polynomial.genLaguerre ℝ (α - 1) (A i).card).eval x) *
            (x ^ (α - 1) * Real.exp (-x)) := by
  classical
  exact ((sum_pow_orbitCount_multisetDerangementsOn_eq (R := ℝ) hA α).trans
    (aeval_multisetDerangementPoly (fun i ↦ (A i).card) α).symm).trans
    (eval_multisetDerangementPoly_eq_integral hα (fun i ↦ (A i).card))

/-- **Even--Gillis Theorem** (`α = 1`): canonical multiset derangement count as a Laguerre
integral on `(0, ∞)`. -/
theorem card_multisetDerangements_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) :
    ((multisetDerangements k).toFinset.card : ℝ) =
      (-1 : ℝ) ^ (∑ i, k i) * (∏ i : ι, ((k i)! : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (∏ i : ι, (Polynomial.genLaguerre ℝ 0 (k i)).eval x) * Real.exp (-x) := by
  have h := eval_multisetDerangementPoly_eq_integral (α := 1) zero_lt_one k
  rw [aeval_multisetDerangementPoly] at h; simpa [Real.Gamma_one] using h

/-- **Even--Gillis Theorem** for any pairwise-disjoint block family `A : ι → Finset γ`. -/
theorem card_multisetDerangementsOn_eq_integral {γ ι : Type*} [DecidableEq γ] [Fintype ι]
    {A : ι → Finset γ} (hA : Pairwise (_root_.Disjoint on A)) :
    ((multisetDerangementsOn A).toFinset.card : ℝ) =
      (-1 : ℝ) ^ (∑ i, (A i).card) * (∏ i : ι, (((A i).card)! : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ),
          (∏ i : ι, (Polynomial.genLaguerre ℝ 0 (A i).card).eval x) * Real.exp (-x) := by
  have h := sum_pow_orbitCount_multisetDerangementsOn_eq_integral hA (α := 1) zero_lt_one
  simpa [Real.Gamma_one] using h

end FoataZeilberger

/-! ### Section 3: Degree Bounds, Nonemptiness Criterion, Exact Degree, and Witnesses -/

section DegreeAndNonemptiness

/-- Every cycle of a color derangement has cardinality at least `2`. -/
theorem two_le_card_orbit_of_mem_colorDerangements {β ι : Type*} [Finite β]
    {c : β → ι} {σ : Perm β} (hσ : σ ∈ colorDerangements c) (x : β) :
    2 ≤ Nat.card {y : β | σ.SameCycle x y} := by
  classical
  have := Fintype.ofFinite β
  have hxne : σ x ≠ x := fun h ↦ hσ x (congrArg c h)
  have hsub : ({x, σ x} : Finset β) ⊆ Finset.univ.filter fun y ↦ σ.SameCycle x y := by
    intro y hy; rcases Finset.mem_insert.mp hy with hy' | hy'
    · rw [hy']; exact mem_filter.mpr ⟨mem_univ _, SameCycle.refl σ x⟩
    · rw [Finset.mem_singleton.mp hy']; exact mem_filter.mpr ⟨mem_univ _, ⟨1, by simp⟩⟩
  have hcard : Nat.card {y : β | σ.SameCycle x y} =
      (Finset.univ.filter fun y ↦ σ.SameCycle x y).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl
  rw [hcard]; exact (Finset.card_pair hxne.symm).symm.trans_le (Finset.card_le_card hsub)

/-- Twice the orbit count of a color derangement is at most the cardinality of the ambient set. -/
theorem two_mul_orbitCount_le_card_of_mem_colorDerangements {β ι : Type*} [Fintype β]
    {c : β → ι} {σ : Perm β} (hσ : σ ∈ colorDerangements c) :
    2 * TauCeti.orbitCount σ ≤ Fintype.card β := by
  classical
  rw [orbitCount_eq_card_parts_partition]
  have hsupp : σ.supportFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ mem_supportFinset_iff.mpr fun h ↦ hσ x (congrArg c h)
  rw [parts_partition_eq_cycleType hsupp]
  have hle : σ.cycleType.card • 2 ≤ σ.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun _ hn ↦ two_le_of_mem_cycleType hn
  rw [smul_eq_mul, mul_comm, sum_cycleType, hsupp, Finset.card_univ] at hle; exact hle

/-- Upper bound `(multisetDerangementPoly k).natDegree ≤ (∑ i, k i) / 2`. -/
theorem natDegree_multisetDerangementPoly_le {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    (multisetDerangementPoly k).natDegree ≤ (∑ i, k i) / 2 := by
  rw [multisetDerangementPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦ ?_
  have hmul := two_mul_orbitCount_le_card_of_mem_colorDerangements (Set.mem_toFinset.mp hσ)
  rw [Fintype.card_sigma] at hmul; simp_rw [Fintype.card_fin] at hmul
  exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

private noncomputable def sigmaFinFlat {r : ℕ} (k : Fin r → ℕ) :
    (Σ i : Fin r, Fin (k i)) ≃ Fin (∑ i : Fin r, k i) := by
  let pref : Fin r → ℕ := fun i ↦ ∑ j : Fin r with j < i, k j
  have hpref_add : ∀ i : Fin r, pref i + k i ≤ ∑ j : Fin r, k j := fun i ↦ by
    have hdisj : _root_.Disjoint (Finset.univ.filter fun j : Fin r ↦ j < i) {i} := by simp
    have hle := Finset.sum_le_sum_of_subset (f := k) (subset_univ
      ((Finset.univ.filter fun j : Fin r ↦ j < i) ∪ {i}))
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at hle; exact hle
  have hpref_mono : ∀ {i₁ i₂ : Fin r}, i₁ < i₂ → pref i₁ + k i₁ ≤ pref i₂ := fun {i₁ i₂} hlt ↦ by
    have hdisj : _root_.Disjoint (Finset.univ.filter fun j : Fin r ↦ j < i₁) {i₁} := by simp
    have hsub : (Finset.univ.filter fun j : Fin r ↦ j < i₁) ∪ {i₁} ⊆
        Finset.univ.filter fun j : Fin r ↦ j < i₂ := fun j hj ↦ by
      rcases mem_union.mp hj with hj' | hj'
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2.trans hlt⟩
      · rw [mem_singleton.mp hj']; exact mem_filter.mpr ⟨mem_univ _, hlt⟩
    have hle := Finset.sum_le_sum_of_subset (f := k) hsub
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at hle; exact hle
  refine _root_.Equiv.ofBijective (fun p ↦ ⟨pref p.1 + p.2.val, by have := hpref_add p.1; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨?_, by simp [Fintype.card_sigma, Fintype.card_fin]⟩)
  rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
  have hv : pref i₁ + x₁.val = pref i₂ + x₂.val := congrArg Fin.val h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := hpref_mono hlt; have := x₁.isLt; omega
  · exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv)))
  · have := hpref_mono hgt; have := x₂.isLt; omega

private lemma sigmaFinFlat_fst_ne_of_dist_ge {r m : ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, k i ≤ m) {p q : Fin (∑ i, k i)}
    (hpq : p.val + m ≤ q.val ∨ q.val + m ≤ p.val) :
    ((sigmaFinFlat k).symm p).1 ≠ ((sigmaFinFlat k).symm q).1 := by
  intro heq
  set a := (sigmaFinFlat k).symm p; set b := (sigmaFinFlat k).symm q
  have hpv : p.val = (∑ j : Fin r with j < a.1, k j) + a.2.val :=
    (congrArg Fin.val ((sigmaFinFlat k).apply_symm_apply p)).symm
  have hqv : q.val = (∑ j : Fin r with j < b.1, k j) + b.2.val :=
    (congrArg Fin.val ((sigmaFinFlat k).apply_symm_apply q)).symm
  rcases a with ⟨ia, xa⟩; rcases b with ⟨ib, xb⟩; dsimp at heq hpv hqv; subst heq
  have := xa.isLt; have := xb.isLt; have := hk ia; omega

private lemma exists_perm_even_half {r m : ℕ} {k : Fin r → ℕ} (hsum : ∑ i, k i = 2 * m)
    (hk : ∀ i, k i ≤ m) :
    ∃ π : Perm (Fin (∑ i, k i)),
      (∀ p, ((sigmaFinFlat k).symm (π p)).1 ≠ ((sigmaFinFlat k).symm p).1) ∧
        TauCeti.orbitCount π = m := by
  let toV : ℕ → ℕ := fun x ↦ if x < m then x + m else x - m
  have htoV_lt : ∀ x < 2 * m, toV x < 2 * m := fun x hx ↦ by dsimp [toV]; split_ifs <;> omega
  have htoV_inv : ∀ x < 2 * m, toV (toV x) = x := fun x hx ↦ by dsimp [toV]; split_ifs <;> omega
  let π : Perm (Fin (∑ i, k i)) :=
    { toFun := fun p ↦ ⟨toV p.val, Nat.lt_of_lt_of_eq (htoV_lt p.val
        (Nat.lt_of_lt_of_eq p.isLt hsum)) hsum.symm⟩
      invFun := fun p ↦ ⟨toV p.val, Nat.lt_of_lt_of_eq (htoV_lt p.val
        (Nat.lt_of_lt_of_eq p.isLt hsum)) hsum.symm⟩
      left_inv := fun p ↦ Fin.ext (htoV_inv p.val (Nat.lt_of_lt_of_eq p.isLt hsum))
      right_inv := fun p ↦ Fin.ext (htoV_inv p.val (Nat.lt_of_lt_of_eq p.isLt hsum)) }
  refine ⟨π, fun p ↦ sigmaFinFlat_fst_ne_of_dist_ge hk ?_, ?_⟩
  · have hp : p.val < 2 * m := hsum ▸ p.isLt
    have hval : (π p).val = toV p.val := rfl
    rw [hval]; dsimp [toV]; split_ifs <;> omega
  · let invV : ℕ → ℕ := fun x ↦ if x < m then x else x - m
    have hinv_lt : ∀ x < 2 * m, invV x < m := fun x hx ↦ by dsimp [invV]; split_ifs <;> omega
    let inv : Fin (∑ i, k i) → Fin m := fun p ↦ ⟨invV p.val, hinv_lt p.val (hsum ▸ p.isLt)⟩
    have hinv : ∀ p, inv (π p) = inv p := fun p ↦ Fin.ext <| by
      have hp : p.val < 2 * m := hsum ▸ p.isLt
      change invV (toV p.val) = invV p.val; dsimp [invV, toV]; split_ifs <;> omega
    let eQ : Fin m ≃ Quotient (SameCycle.setoid π) :=
      _root_.Equiv.ofBijective (fun j ↦ Quotient.mk _ ⟨j.val, by omega⟩)
        ⟨fun j₁ j₂ hj ↦ Fin.ext <| by
          have h := congrArg Fin.val ((Quotient.exact hj).apply_eq_of_apply_eq hinv)
          change invV j₁.val = invV j₂.val at h
          dsimp [invV] at h; rw [ite_eq_left j₁.isLt, ite_eq_left j₂.isLt] at h; exact h,
        fun q ↦ by
          induction q using Quotient.ind with | _ p =>
          have hp : p.val < 2 * m := hsum ▸ p.isLt
          by_cases hlt : p.val < m
          · exact ⟨⟨p.val, hlt⟩, rfl⟩
          · refine ⟨⟨p.val - m, by omega⟩, Quotient.sound ⟨1, Fin.ext ?_⟩⟩
            change toV (p.val - m) = p.val; dsimp [toV]
            split_ifs
            · omega
            · omega⟩
    rw [TauCeti.orbitCount_def, ← Nat.card_congr eQ, Nat.card_fin]

private lemma exists_perm_odd_half {r m : ℕ} (hm_pos : 1 ≤ m) {k : Fin r → ℕ}
    (hsum : ∑ i, k i = 2 * m + 1) (hk : ∀ i, k i ≤ m) :
    ∃ π : Perm (Fin (∑ i, k i)),
      (∀ p, ((sigmaFinFlat k).symm (π p)).1 ≠ ((sigmaFinFlat k).symm p).1) ∧
        TauCeti.orbitCount π = m := by
  let toV : ℕ → ℕ := fun x ↦
    if x = 0 then m else if x = m then 2 * m else if x = 2 * m then 0
    else if x < m then x + m else x - m
  let invV : ℕ → ℕ := fun x ↦
    if x = 0 then 2 * m else if x = m then 0 else if x = 2 * m then m
    else if x < m then x + m else x - m
  have htoV_lt : ∀ x < 2 * m + 1, toV x < 2 * m + 1 := fun x hx ↦ by
    dsimp [toV]; split_ifs <;> omega
  have hinvV_lt : ∀ x < 2 * m + 1, invV x < 2 * m + 1 := fun x hx ↦ by
    dsimp [invV]; split_ifs <;> omega
  let π : Perm (Fin (∑ i, k i)) :=
    { toFun := fun p ↦ ⟨toV p.val, Nat.lt_of_lt_of_eq (htoV_lt p.val
        (Nat.lt_of_lt_of_eq p.isLt hsum)) hsum.symm⟩
      invFun := fun p ↦ ⟨invV p.val, Nat.lt_of_lt_of_eq (hinvV_lt p.val
        (Nat.lt_of_lt_of_eq p.isLt hsum)) hsum.symm⟩
      left_inv := fun p ↦ Fin.ext <| by
        have hp : p.val < 2 * m + 1 := hsum ▸ p.isLt
        dsimp [toV, invV]; split_ifs <;> omega
      right_inv := fun p ↦ Fin.ext <| by
        have hp : p.val < 2 * m + 1 := hsum ▸ p.isLt
        dsimp [toV, invV]; split_ifs <;> omega }
  refine ⟨π, fun p ↦ sigmaFinFlat_fst_ne_of_dist_ge hk ?_, ?_⟩
  · have hp : p.val < 2 * m + 1 := hsum ▸ p.isLt
    have hval : (π p).val = toV p.val := rfl
    rw [hval]; dsimp [toV]; split_ifs <;> omega
  · let qV : ℕ → ℕ := fun x ↦
      if x = 0 ∨ x = m ∨ x = 2 * m then 0 else if x < m then x else x - m
    have hqV_lt : ∀ x < 2 * m + 1, qV x < m := fun x hx ↦ by dsimp [qV]; split_ifs <;> omega
    let inv : Fin (∑ i, k i) → Fin m := fun p ↦ ⟨qV p.val, hqV_lt p.val (hsum ▸ p.isLt)⟩
    have hinv : ∀ p, inv (π p) = inv p := fun p ↦ Fin.ext <| by
      have hp : p.val < 2 * m + 1 := hsum ▸ p.isLt
      change qV (toV p.val) = qV p.val; dsimp [qV, toV]; split_ifs <;> omega
    let eQ : Fin m ≃ Quotient (SameCycle.setoid π) :=
      _root_.Equiv.ofBijective (fun j ↦ Quotient.mk _ ⟨j.val, by omega⟩)
        ⟨fun j₁ j₂ hj ↦ Fin.ext <| by
          have h := congrArg Fin.val ((Quotient.exact hj).apply_eq_of_apply_eq hinv)
          change qV j₁.val = qV j₂.val at h
          have hj1 := j₁.isLt; have hj2 := j₂.isLt; dsimp [qV] at h
          split_ifs at h; all_goals omega,
        fun q ↦ by
          induction q using Quotient.ind with | _ p =>
          have hp : p.val < 2 * m + 1 := hsum ▸ p.isLt
          by_cases h0 : p.val = 0
          · exact ⟨⟨0, hm_pos⟩, Quotient.sound (by rw [show (⟨0, by omega⟩ : Fin (∑ i, k i)) = p
              from Fin.ext h0.symm])⟩
          · by_cases hm : p.val = m
            · refine ⟨⟨0, hm_pos⟩, Quotient.sound ⟨1, Fin.ext ?_⟩⟩
              change toV 0 = p.val; dsimp [toV]; omega
            · by_cases h2m : p.val = 2 * m
              · refine ⟨⟨0, hm_pos⟩, Quotient.sound ⟨2, Fin.ext ?_⟩⟩
                change toV (toV 0) = p.val; dsimp [toV]; split_ifs <;> omega
              · by_cases hlt : p.val < m
                · exact ⟨⟨p.val, hlt⟩, rfl⟩
                · refine ⟨⟨p.val - m, by omega⟩, Quotient.sound ⟨1, Fin.ext ?_⟩⟩
                  change toV (p.val - m) = p.val; dsimp [toV]; split_ifs <;> omega⟩
    rw [TauCeti.orbitCount_def, ← Nat.card_congr eQ, Nat.card_fin]

/-- Under the majority condition `∀ i, 2 * k i ≤ ∑ j, k j`, there exists a multiset derangement
attaining the maximum possible orbit count `(∑ i, k i) / 2`. -/
theorem exists_orbitCount_eq_half_sum_of_forall_two_mul_le {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (hk : ∀ i, 2 * k i ≤ ∑ j, k j) :
    ∃ σ ∈ multisetDerangements k, TauCeti.orbitCount σ = (∑ i, k i) / 2 := by
  classical
  let eι := Fintype.equivFin ι
  let k' : Fin (Fintype.card ι) → ℕ := fun i ↦ k (eι.symm i)
  have hk' : ∀ i, 2 * k' i ≤ ∑ j, k' j := fun i ↦ by
    simpa [k', _root_.Equiv.sum_comp eι.symm k] using hk (eι.symm i)
  have hsum_eq : ∑ j, k' j = ∑ j, k j := _root_.Equiv.sum_comp eι.symm k
  let eAll : (Σ i : ι, Fin (k i)) ≃ Fin (∑ j, k' j) :=
    (_root_.Equiv.sigmaCongr eι fun i ↦ finCongr (by simp [k'])).trans (sigmaFinFlat k')
  have hfst : ∀ p : Fin (∑ j, k' j), (eAll.symm p).1 = eι.symm ((sigmaFinFlat k').symm p).1 :=
    fun _ ↦ rfl
  have hfin : ∃ π : Perm (Fin (∑ j, k' j)),
      (∀ p, ((sigmaFinFlat k').symm (π p)).1 ≠ ((sigmaFinFlat k').symm p).1) ∧
        TauCeti.orbitCount π = (∑ j, k' j) / 2 := by
    rcases Nat.even_or_odd (∑ j, k' j) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hsum2 : ∑ j, k' j = 2 * m := by omega
      have hm_div : (∑ j, k' j) / 2 = m := by omega
      rw [hm_div]
      exact exists_perm_even_half hsum2 fun i ↦ by have := hk' i; omega
    · have hsum2 : ∑ j, k' j = 2 * m + 1 := by omega
      have hm_div : (∑ j, k' j) / 2 = m := by omega
      have hle : ∀ i, k' i ≤ m := fun i ↦ by have := hk' i; omega
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hk0 : ∀ i, k' i = 0 := fun i ↦ by have := hle i; omega
        simp [hk0] at hsum2
      rw [hm_div]
      exact exists_perm_odd_half hm_pos hsum2 hle
  obtain ⟨π, hπc, hπo⟩ := hfin
  refine ⟨eAll.symm.permCongr π, fun x ↦ ?_, ?_⟩
  · have hx : x.1 = eι.symm ((sigmaFinFlat k').symm (eAll x)).1 := by
      rw [← hfst, eAll.symm_apply_apply]
    simp only [_root_.Equiv.permCongr_apply, _root_.Equiv.symm_symm]
    rw [hfst, hx]
    exact fun h ↦ hπc (eAll x) (eι.symm.injective h)
  · rw [_root_.Equiv.orbitCount_permCongr, hπo, hsum_eq]

/-- **Multiset derangement nonemptiness criterion**: `(multisetDerangements k).Nonempty` holds if
and only if no single color exceeds half the total count (`∀ i, 2 * k i ≤ ∑ j, k j`). -/
theorem nonempty_multisetDerangements_iff {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    (multisetDerangements k).Nonempty ↔ ∀ i, 2 * k i ≤ ∑ j, k j := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ i
    have hinj : Function.Injective (fun a : Fin (k i) ↦
        (⟨σ ⟨i, a⟩, by simpa using hσ ⟨i, a⟩⟩ : {v : Σ j, Fin (k j) // v.1 ≠ i})) := fun _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (σ.injective (congrArg Subtype.val h))).2
    have hle := Fintype.card_le_of_injective _ hinj
    let eFib : {v : Σ j, Fin (k j) // v.1 = i} ≃ Fin (k i) :=
      { toFun := fun ⟨⟨_, b⟩, hj⟩ ↦ Fin.cast (congrArg k hj) b
        invFun := fun b ↦ ⟨⟨i, b⟩, rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hj⟩ ↦ by subst hj; rfl
        right_inv := fun _ ↦ rfl }
    have hpart : Fintype.card {v : Σ j, Fin (k j) // v.1 ≠ i} = (∑ j, k j) - k i := by
      rw [Fintype.card_subtype_compl, Fintype.card_sigma, Fintype.card_congr eFib,
        Fintype.card_fin]
      simp_rw [Fintype.card_fin]
    rw [Fintype.card_fin, hpart] at hle; omega
  · intro hk
    obtain ⟨σ, hσ, _⟩ := exists_orbitCount_eq_half_sum_of_forall_two_mul_le k hk
    exact ⟨σ, hσ⟩

/-- Under `∀ i, 2 * k i ≤ ∑ j, k j`, `multisetDerangementPoly k` has exact degree
`(∑ i, k i) / 2`, is nonzero, and has strictly positive leading coefficient. -/
theorem natDegree_multisetDerangementPoly_of_forall_two_mul_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (k : ι → ℕ) (hk : ∀ i, 2 * k i ≤ ∑ j, k j) :
    (multisetDerangementPoly k).natDegree = (∑ i, k i) / 2 ∧
      multisetDerangementPoly k ≠ 0 ∧ 0 < (multisetDerangementPoly k).leadingCoeff := by
  obtain ⟨σ₀, hσ₀, horb⟩ := exists_orbitCount_eq_half_sum_of_forall_two_mul_le k hk
  have hcoeff : 1 ≤ (multisetDerangementPoly k).coeff ((∑ i, k i) / 2) := by
    rw [multisetDerangementPoly_def, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    have hge := Finset.single_le_sum (s := (multisetDerangements k).toFinset)
      (f := fun σ ↦ if (∑ i, k i) / 2 = TauCeti.orbitCount σ then (1 : ℤ) else 0)
      (fun σ _ ↦ by by_cases h : (∑ i, k i) / 2 = TauCeti.orbitCount σ <;> simp [h])
      (Set.mem_toFinset.mpr hσ₀)
    simpa [horb] using hge
  have hne_coeff : (multisetDerangementPoly k).coeff ((∑ i, k i) / 2) ≠ 0 := by omega
  have hne : multisetDerangementPoly k ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hne_coeff; exact hne_coeff rfl
  have hdeg : (multisetDerangementPoly k).natDegree = (∑ i, k i) / 2 :=
    le_antisymm (natDegree_multisetDerangementPoly_le k)
      (Polynomial.le_natDegree_of_ne_zero hne_coeff)
  refine ⟨hdeg, hne, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]; omega

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness at `k = ![2, 2]`: nonempty, exact degree `2`, and exact cycle-weight
enumerator `2 * X ^ 2 + 2 * X` (`4` derangements). -/
private theorem multisetDerangements_two_two_witness :
    (multisetDerangements ![2, 2]).Nonempty ∧ (multisetDerangementPoly ![2, 2]).natDegree = 2 ∧
      multisetDerangementPoly ![2, 2] = 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ∧
      (multisetDerangements ![2, 2]).toFinset.card = 4 := by
  have hk : ∀ i : Fin 2, 2 * ![2, 2] i ≤ ∑ j, ![2, 2] j := by decide
  have hne := (nonempty_multisetDerangements_iff ![2, 2]).mpr hk
  have hdeg := (natDegree_multisetDerangementPoly_of_forall_two_mul_le ![2, 2] hk).1
  have hsum_div : (∑ i : Fin 2, ![2, 2] i) / 2 = 2 := by decide
  have hpoly : multisetDerangementPoly ![2, 2] = 2 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
    rw [multisetDerangementPoly_eq_pochhammerEval]
    let x : ℤ[X] := Polynomial.X
    have hsum : (∑ i : Fin 2, ![2, 2] i) = 4 := by decide
    have hprod : (∏ i : Fin 2, Polynomial.clearedGenLaguerre ℤ[X] (x - 1) (![2, 2] i)) =
        (Polynomial.clearedGenLaguerre ℤ[X] (x - 1) 2) ^ 2 := by rw [Fin.prod_univ_two, sq]; rfl
    have hc2 : Polynomial.clearedGenLaguerre ℤ[X] (x - 1) 2 =
        Polynomial.C (x * (x + 1)) - Polynomial.C (2 * (x + 1)) * Polynomial.X +
          Polynomial.X ^ 2 := by
      rw [Polynomial.clearedGenLaguerre_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [ascPochhammer_succ_right, ascPochhammer_zero]; ring
    have hexp : (Polynomial.C (x * (x + 1)) - Polynomial.C (2 * (x + 1)) * Polynomial.X +
          Polynomial.X ^ 2) ^ 2 =
        Polynomial.C ((x * (x + 1)) ^ 2) + Polynomial.C (-4 * x * (x + 1) ^ 2) * Polynomial.X +
          Polynomial.C (6 * x ^ 2 + 10 * x + 4) * Polynomial.X ^ 2 +
          Polynomial.C (-4 * (x + 1)) * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      simp only [map_mul, map_add, map_pow, map_neg, map_one, map_ofNat]; ring
    rw [hsum, hprod, hc2, hexp]
    simp only [Polynomial.pochhammerEval_add, Polynomial.pochhammerEval_C,
      Polynomial.pochhammerEval_C_mul, Polynomial.pochhammerEval_X, Polynomial.pochhammerEval_X_pow]
    simp [ascPochhammer_succ_right]; ring
  have hcard : (multisetDerangements ![2, 2]).toFinset.card = 4 := by
    have hev := eval_one_multisetDerangementPoly ![2, 2]; rw [hpoly] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X] at hev
    norm_num at hev; exact_mod_cast hev.symm
  exact ⟨hne, hdeg.trans hsum_div, hpoly, hcard⟩

/-- Sharpness witness at `k = ![4, 1, 1]`: `2 * 4 > 4 + 1 + 1`, so there are no multiset
derangements and `multisetDerangementPoly ![4, 1, 1] = 0`. -/
private theorem multisetDerangements_four_one_one_empty :
    multisetDerangements ![4, 1, 1] = ∅ ∧ multisetDerangementPoly ![4, 1, 1] = 0 := by
  have hnot : ¬ ∀ i : Fin 3, 2 * ![4, 1, 1] i ≤ ∑ j, ![4, 1, 1] j := by decide
  have hemp : multisetDerangements ![4, 1, 1] = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (mt (nonempty_multisetDerangements_iff ![4, 1, 1]).mp hnot)
  have hto : (multisetDerangements ![4, 1, 1]).toFinset = ∅ := Set.toFinset_eq_empty.mpr hemp
  exact ⟨hemp, by rw [multisetDerangementPoly_def, hto, Finset.sum_empty]⟩

/-- Odd-sum sharpness witness at `k = ![1, 1, 1]`: total size `3`, exact degree `1`, and exact
cycle-weight enumerator `2 * X`. -/
private theorem multisetDerangements_one_one_one_witness :
    (multisetDerangements ![1, 1, 1]).Nonempty ∧
      (multisetDerangementPoly ![1, 1, 1]).natDegree = 1 ∧
      multisetDerangementPoly ![1, 1, 1] = 2 * Polynomial.X := by
  have hk : ∀ i : Fin 3, 2 * ![1, 1, 1] i ≤ ∑ j, ![1, 1, 1] j := by decide
  have hne := (nonempty_multisetDerangements_iff ![1, 1, 1]).mpr hk
  have hdeg := (natDegree_multisetDerangementPoly_of_forall_two_mul_le ![1, 1, 1] hk).1
  have hsum_div : (∑ i : Fin 3, ![1, 1, 1] i) / 2 = 1 := by decide
  have hpoly : multisetDerangementPoly ![1, 1, 1] = 2 * Polynomial.X := by
    rw [multisetDerangementPoly_eq_pochhammerEval]; let x : ℤ[X] := Polynomial.X
    have hsum : (∑ i : Fin 3, ![1, 1, 1] i) = 3 := by decide
    have hprod : (∏ i : Fin 3, Polynomial.clearedGenLaguerre ℤ[X] (x - 1) (![1, 1, 1] i)) =
        (Polynomial.C x - Polynomial.X) ^ 3 := by
      rw [Fin.prod_univ_three]; simp [Polynomial.clearedGenLaguerre_one]; ring
    have hexp : (Polynomial.C x - Polynomial.X) ^ 3 = Polynomial.C (x ^ 3) +
        Polynomial.C (-3 * x ^ 2) * Polynomial.X + Polynomial.C (3 * x) * Polynomial.X ^ 2 +
        Polynomial.C (-1 : ℤ[X]) * Polynomial.X ^ 3 := by
      simp only [map_pow, map_mul, map_neg, map_one, map_ofNat]; ring
    rw [hsum, hprod, hexp]
    simp only [Polynomial.pochhammerEval_add, Polynomial.pochhammerEval_C,
      Polynomial.pochhammerEval_C_mul, Polynomial.pochhammerEval_X, Polynomial.pochhammerEval_X_pow]
    simp [ascPochhammer_succ_right]; ring
  exact ⟨hne, hdeg.trans hsum_div, hpoly⟩

end DegreeAndNonemptiness

end PaperLib.Equiv.Perm
