/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Grade
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Involutions under Bruhat Order, Cycle Pairs, and Visible Inversions

This module develops basic combinatorial and order-theoretic infrastructure for involutions and
fixed-point-free (FPF) involutions in finite symmetric groups under strong Bruhat order.

## Main declarations

* `Equiv.Perm.cycPairs`, `Equiv.Perm.cycCount`, `Equiv.Perm.visibleInversions`: two-cycle rising
  pairs `{(i, j) | i < j = σ i}` and visible inversions `{(i, j) ∈ Inv(σ) | σ j ≤ min i (σ i)}`
  for permutations on any finite linear order.
* `Equiv.Perm.two_mul_card_visibleInversions_of_involutive`,
  `Equiv.Perm.two_mul_card_visibleInversions_sdiff_cycPairs_of_involutive`,
  `Equiv.Perm.cycCount_le_card_inversions_of_involutive`,
  `Equiv.Perm.even_card_inversions_add_cycCount_of_involutive`: the Hamaker–Marberg–Pawlowski
  visible-inversion identity `2 * |InvHat(σ)| = |Inv(σ)| + |Cyc(σ)|` for involutions.
* `Equiv.Perm.ellHat`, `Equiv.Perm.ellHatFPF`, `Equiv.Perm.ellHat_eq_card_visibleInversions`,
  `Equiv.Perm.ellHatFPF_eq_card_visibleInversions_sdiff`: involution rank functions
  `(ℓ(σ) + c(σ)) / 2` and `(ℓ(σ) - c(σ)) / 2` on `Equiv.Perm (Fin n)`.
* `Equiv.Perm.InvolutionBruhat`, `Equiv.Perm.FPFInvolutionBruhat`: induced Bruhat posets on
  involutions of `Fin n` and FPF involutions of `Fin (2 * n)`, together with
  `Equiv.Perm.FPFInvolutionBruhat.equivPerfectMatching`,
  `Equiv.Perm.FPFInvolutionBruhat.card_eq_doubleFactorial`,
  `Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_strictMono`, and `Order.rankGenPoly`.

## References

* Michael Coopman, Zachary Hamaker, *Involutions under Bruhat order and labeled Motzkin paths*,
  arXiv:2106.06021 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace Equiv.Perm

section VisibleInversions

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Rising 2-cycle pairs `{(i, j) | i < j ∧ σ i = j}` of a permutation `σ`. -/
def cycPairs (σ : Perm α) : Finset (α × α) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.1 = p.2

theorem cycPairs_def (σ : Perm α) :
    σ.cycPairs = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ σ p.1 = p.2 := by
  rfl

@[simp, grind =]
theorem mem_cycPairs_iff {σ : Perm α} {p : α × α} :
    p ∈ σ.cycPairs ↔ p.1 < p.2 ∧ σ p.1 = p.2 := by
  rw [cycPairs_def]
  simp

/-- Number of rising 2-cycle pairs of `σ`. -/
def cycCount (σ : Perm α) : ℕ := σ.cycPairs.card

theorem cycCount_def (σ : Perm α) : σ.cycCount = σ.cycPairs.card := by rfl

/-- Visible inversions of a permutation `π`: inversions `(i, j)` satisfying `π j ≤ min i (π i)`. -/
def visibleInversions (π : Perm α) : Finset (α × α) :=
  (Finset.univ.inversions π).filter fun p ↦ π p.2 ≤ min p.1 (π p.1)

theorem visibleInversions_def (π : Perm α) :
    π.visibleInversions =
      (Finset.univ.inversions π).filter fun p ↦ π p.2 ≤ min p.1 (π p.1) := by
  rfl

@[simp, grind =]
theorem mem_visibleInversions_iff {π : Perm α} {p : α × α} :
    p ∈ π.visibleInversions ↔ p.1 < p.2 ∧ π p.2 < π p.1 ∧ π p.2 ≤ p.1 := by
  rw [visibleInversions_def, Finset.mem_filter, Finset.mem_inversions]
  simp only [Finset.mem_univ, true_and, le_min_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3, h2.le⟩⟩

theorem visibleInversions_subset_inversions (π : Perm α) :
    π.visibleInversions ⊆ Finset.univ.inversions π := by
  rw [visibleInversions_def]
  exact Finset.filter_subset _ _

theorem cycPairs_subset_inversions_of_involutive {σ : Perm α} (hσ : Function.Involutive σ) :
    σ.cycPairs ⊆ Finset.univ.inversions σ := by
  intro ⟨i, j⟩ hp
  rw [mem_cycPairs_iff] at hp
  rw [Finset.mem_inversions]
  refine ⟨Finset.mem_univ i, Finset.mem_univ j, hp.1, ?_⟩
  calc
    σ j = σ (σ i) := by rw [hp.2]
    _ = i := hσ i
    _ < j := hp.1
    _ = σ i := hp.2.symm

theorem cycPairs_subset_visibleInversions_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) : σ.cycPairs ⊆ σ.visibleInversions := by
  intro ⟨i, j⟩ hp
  rw [mem_cycPairs_iff] at hp
  dsimp only at hp
  rw [mem_visibleInversions_iff]
  have hσj : σ j = i := by rw [← hp.2, hσ i]
  refine ⟨hp.1, ?_, hσj.le⟩
  calc
    σ j = i := hσj
    _ < j := hp.1
    _ = σ i := hp.2.symm

@[simp]
theorem cycPairs_one : (1 : Perm α).cycPairs = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_cycPairs_iff, one_apply, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  exact h1.ne h2

@[simp]
theorem cycCount_one : (1 : Perm α).cycCount = 0 := by
  simp [cycCount_def]

@[simp]
theorem visibleInversions_one : (1 : Perm α).visibleInversions = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_visibleInversions_iff, one_apply, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  exact (lt_asymm h1 h2).elim

private lemma card_sdiff_cycPairs_eq_two_mul {σ : Perm α} (hσ : Function.Involutive σ) :
    (Finset.univ.inversions σ \ σ.cycPairs).card =
      2 * (σ.visibleInversions \ σ.cycPairs).card := by
  classical
  let A := σ.visibleInversions \ σ.cycPairs
  let B := Finset.univ.inversions σ \ σ.visibleInversions
  have hAB : _root_.Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    exact (Finset.mem_sdiff.mp hpB).2 (Finset.mem_sdiff.mp hpA).1
  have hUnion : Finset.univ.inversions σ \ σ.cycPairs = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro ⟨hinv, hncyc⟩
      by_cases hvis : p ∈ σ.visibleInversions
      · exact Or.inl ⟨hvis, hncyc⟩
      · exact Or.inr ⟨hinv, hvis⟩
    · rintro (⟨hvis, hncyc⟩ | ⟨hinv, hvis⟩)
      · exact ⟨visibleInversions_subset_inversions σ hvis, hncyc⟩
      · exact ⟨hinv, fun hcyc ↦ hvis (cycPairs_subset_visibleInversions_of_involutive hσ hcyc)⟩
  have hBA : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ (σ p.2, σ p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hpB
      rw [Finset.mem_sdiff, Finset.mem_inversions, mem_visibleInversions_iff] at hpB
      obtain ⟨⟨_, _, hij, hσji⟩, hnvis⟩ := hpB
      have hlt : i < σ j := by
        by_contra hle
        exact hnvis ⟨hij, hσji, not_lt.mp hle⟩
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [mem_visibleInversions_iff, hσ i, hσ j]
        exact ⟨hσji, hij, hlt.le⟩
      · rw [mem_cycPairs_iff]
        dsimp only
        intro ⟨_, hji⟩
        have hEq : σ j = i := hσ.injective (by simpa [hσ] using hji)
        exact hlt.ne' hEq
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      obtain ⟨hj, hi⟩ := Prod.mk.inj heq
      exact Prod.ext (hσ.injective hi) (hσ.injective hj)
    · intro ⟨i, j⟩ hpA
      rw [Finset.mem_sdiff, mem_visibleInversions_iff, mem_cycPairs_iff] at hpA
      obtain ⟨⟨hij, hσji, hσj_le⟩, hncyc⟩ := hpA
      have hσj_lt : σ j < i := lt_of_le_of_ne hσj_le fun hEq ↦ by
        apply hncyc
        refine ⟨hij, ?_⟩
        rw [← hEq, hσ]
      refine ⟨(σ j, σ i), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.mem_inversions, hσ j, hσ i]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hσji, hij⟩
      · rw [mem_visibleInversions_iff, hσ i]
        intro ⟨_, _, hij'⟩
        exact absurd (hσj_lt.trans_le hij') (lt_irrefl _)
      · exact Prod.ext (hσ i) (hσ j)
  rw [hUnion, Finset.card_union_of_disjoint hAB, hBA, two_mul]

/-- The Hamaker–Marberg–Pawlowski visible-inversion identity for involutions on a finite linear
order: `2 * |InvHat(σ)| = |Inv(σ)| + |Cyc(σ)|`. -/
theorem two_mul_card_visibleInversions_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) :
    2 * σ.visibleInversions.card = (Finset.univ.inversions σ).card + σ.cycCount := by
  have h1 : (σ.visibleInversions \ σ.cycPairs).card + σ.cycPairs.card =
      σ.visibleInversions.card :=
    Finset.card_sdiff_add_card_eq_card (cycPairs_subset_visibleInversions_of_involutive hσ)
  have h2 : (Finset.univ.inversions σ \ σ.cycPairs).card + σ.cycPairs.card =
      (Finset.univ.inversions σ).card :=
    Finset.card_sdiff_add_card_eq_card (cycPairs_subset_inversions_of_involutive hσ)
  have h3 := card_sdiff_cycPairs_eq_two_mul hσ
  rw [cycCount_def]
  omega

/-- Twice the non-cycle visible inversions equals `|Inv(σ)| - |Cyc(σ)|` for any involution `σ`. -/
theorem two_mul_card_visibleInversions_sdiff_cycPairs_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) :
    2 * (σ.visibleInversions \ σ.cycPairs).card =
      (Finset.univ.inversions σ).card - σ.cycCount := by
  have h2 : (Finset.univ.inversions σ \ σ.cycPairs).card + σ.cycPairs.card =
      (Finset.univ.inversions σ).card :=
    Finset.card_sdiff_add_card_eq_card (cycPairs_subset_inversions_of_involutive hσ)
  have h3 := card_sdiff_cycPairs_eq_two_mul hσ
  rw [cycCount_def]
  omega

/-- For any involution `σ`, `|Cyc(σ)| ≤ |Inv(σ)|`. -/
theorem cycCount_le_card_inversions_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) : σ.cycCount ≤ (Finset.univ.inversions σ).card := by
  rw [cycCount_def]
  exact Finset.card_le_card (cycPairs_subset_inversions_of_involutive hσ)

/-- For any involution `σ`, `|Inv(σ)| + |Cyc(σ)|` is even. -/
theorem even_card_inversions_add_cycCount_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) : Even ((Finset.univ.inversions σ).card + σ.cycCount) := by
  rw [← two_mul_card_visibleInversions_of_involutive hσ]
  exact even_two_mul _

/-- For any involution `σ`, `|Inv(σ)| - |Cyc(σ)|` is even. -/
theorem even_card_inversions_sub_cycCount_of_involutive {σ : Perm α}
    (hσ : Function.Involutive σ) : Even ((Finset.univ.inversions σ).card - σ.cycCount) := by
  rw [← two_mul_card_visibleInversions_sdiff_cycPairs_of_involutive hσ]
  exact even_two_mul _

end VisibleInversions

section FinRank

/-- The involution Bruhat rank statistic `ellHat(σ) = (ℓ(σ) + c(σ)) / 2`. -/
noncomputable def ellHat {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ((TauCeti.permCoxeterSystem n).length σ + σ.cycCount) / 2

theorem ellHat_def {n : ℕ} (σ : Perm (Fin n)) :
    ellHat σ = ((TauCeti.permCoxeterSystem n).length σ + σ.cycCount) / 2 := by rfl

/-- The fixed-point-free involution Bruhat rank statistic
`ellHatFPF(σ) = (ℓ(σ) - c(σ)) / 2`. -/
noncomputable def ellHatFPF {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ((TauCeti.permCoxeterSystem n).length σ - σ.cycCount) / 2

theorem ellHatFPF_def {n : ℕ} (σ : Perm (Fin n)) :
    ellHatFPF σ = ((TauCeti.permCoxeterSystem n).length σ - σ.cycCount) / 2 := by rfl

@[simp]
theorem ellHat_one (n : ℕ) : ellHat (1 : Perm (Fin n)) = 0 := by
  simp [ellHat_def]

@[simp]
theorem ellHatFPF_one (n : ℕ) : ellHatFPF (1 : Perm (Fin n)) = 0 := by
  simp [ellHatFPF_def]

private theorem length_eq_card_inversions {n : ℕ} (σ : Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length σ = (Finset.univ.inversions σ).card := by
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ]

/-- For an involution `σ ∈ S_n`, `ellHat(σ) = |InvHat(σ)|` (Hamaker–Marberg–Pawlowski
Lemma 4.11). -/
theorem ellHat_eq_card_visibleInversions {n : ℕ} {σ : Perm (Fin n)}
    (hσ : Function.Involutive σ) : ellHat σ = σ.visibleInversions.card := by
  rw [ellHat_def, length_eq_card_inversions, ← two_mul_card_visibleInversions_of_involutive hσ]
  exact Nat.mul_div_right _ (by decide)

/-- For an involution `σ ∈ S_n`, `ellHatFPF(σ) = |InvHat(σ) \ Cyc(σ)|`. -/
theorem ellHatFPF_eq_card_visibleInversions_sdiff {n : ℕ} {σ : Perm (Fin n)}
    (hσ : Function.Involutive σ) : ellHatFPF σ = (σ.visibleInversions \ σ.cycPairs).card := by
  rw [ellHatFPF_def, length_eq_card_inversions,
    ← two_mul_card_visibleInversions_sdiff_cycPairs_of_involutive hσ]
  exact Nat.mul_div_right _ (by decide)

theorem ellHatFPF_add_cycCount_eq_ellHat {n : ℕ} {σ : Perm (Fin n)}
    (hσ : Function.Involutive σ) : ellHatFPF σ + σ.cycCount = ellHat σ := by
  rw [ellHatFPF_eq_card_visibleInversions_sdiff hσ, ellHat_eq_card_visibleInversions hσ,
    cycCount_def]
  exact Finset.card_sdiff_add_card_eq_card (cycPairs_subset_visibleInversions_of_involutive hσ)

theorem ellHat_sub_cycCount_eq_ellHatFPF {n : ℕ} {σ : Perm (Fin n)}
    (hσ : Function.Involutive σ) : ellHat σ - σ.cycCount = ellHatFPF σ := by
  have h := ellHatFPF_add_cycCount_eq_ellHat hσ
  omega

theorem cycCount_eq_of_isPerfectMatching {n : ℕ} {σ : Perm (Fin (2 * n))}
    (hσ : TauCeti.IsPerfectMatching σ) : σ.cycCount = n := by
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ i < σ i
  have hbij : σ.cycPairs.card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rw [mem_cycPairs_iff] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ h1
      rw [mem_cycPairs_iff] at hp₁ hp₂
      exact Prod.ext h1 (by rw [← hp₁.2, ← hp₂.2, h1])
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(i, σ i), mem_cycPairs_iff.mpr ⟨hi.2, rfl⟩, rfl⟩
  let S' : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ σ i < i
  have hdisj : _root_.Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_filter] at hi hi'
    exact lt_asymm hi.2 hi'.2
  have hunion : S ∪ S' = Finset.univ := by
    ext i
    simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hσ.apply_ne i).symm
  have hcardSS' : S.card = S'.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hσ.apply_apply] using hi.2
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ.apply_apply j⟩
      simpa [hσ.apply_apply] using hj.2
  have hsum : S.card + S'.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [cycCount_def, hbij]
  omega

theorem ellHatFPF_eq_of_isPerfectMatching {n : ℕ} {σ : Perm (Fin (2 * n))}
    (hσ : TauCeti.IsPerfectMatching σ) :
    ellHatFPF σ = ((TauCeti.permCoxeterSystem (2 * n)).length σ - n) / 2 := by
  rw [ellHatFPF_def, cycCount_eq_of_isPerfectMatching hσ]

theorem ellHat_sub_eq_ellHatFPF_of_isPerfectMatching {n : ℕ} {σ : Perm (Fin (2 * n))}
    (hσ : TauCeti.IsPerfectMatching σ) : ellHat σ - n = ellHatFPF σ := by
  rw [← ellHat_sub_cycCount_eq_ellHatFPF hσ.involutive, cycCount_eq_of_isPerfectMatching hσ]

theorem two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching {n : ℕ} {σ : Perm (Fin (2 * n))}
    (hσ : TauCeti.IsPerfectMatching σ) :
    2 * ellHatFPF σ + n = (TauCeti.permCoxeterSystem (2 * n)).length σ := by
  rw [ellHatFPF_eq_card_visibleInversions_sdiff hσ.involutive]
  have h2 := two_mul_card_visibleInversions_sdiff_cycPairs_of_involutive hσ.involutive
  have hcyc := cycCount_eq_of_isPerfectMatching hσ
  have hle := cycCount_le_card_inversions_of_involutive hσ.involutive
  rw [length_eq_card_inversions]
  omega

end FinRank

section Posets

/-- The induced strong Bruhat poset on involutions `σ ∈ S_n` (`σ * σ = 1`). -/
@[ext]
structure InvolutionBruhat (n : ℕ) where
  /-- Underlying permutation in `S_n`. -/
  val : Perm (Fin n)
  /-- Involution property `val * val = 1`. -/
  mul_self : val * val = 1
  deriving DecidableEq

namespace InvolutionBruhat

theorem val_injective {n : ℕ} : Function.Injective (@val n) := by
  intro a b h
  exact InvolutionBruhat.ext h

theorem involutive {n : ℕ} (σ : InvolutionBruhat n) : Function.Involutive σ.val := by
  intro x
  have := DFunLike.congr_fun σ.mul_self x
  simpa [Perm.mul_apply] using this

theorem inv_eq_self {n : ℕ} (σ : InvolutionBruhat n) : σ.val⁻¹ = σ.val :=
  inv_eq_of_mul_eq_one_right σ.mul_self

instance instFintype (n : ℕ) : Fintype (InvolutionBruhat n) :=
  Fintype.ofEquiv { σ : Perm (Fin n) // σ * σ = 1 }
    { toFun := fun ⟨σ, h⟩ ↦ ⟨σ, h⟩
      invFun := fun σ ↦ ⟨σ.val, σ.mul_self⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[instance_reducible]
noncomputable instance instPartialOrder (n : ℕ) : PartialOrder (InvolutionBruhat n) :=
  @PartialOrder.lift (InvolutionBruhat n) (Perm (Fin n))
    (TauCeti.permCoxeterSystem n).bruhatPartialOrder val val_injective

theorem le_iff {n : ℕ} (σ τ : InvolutionBruhat n) :
    σ ≤ τ ↔ (TauCeti.permCoxeterSystem n).BruhatLE σ.val τ.val := by
  change (TauCeti.permCoxeterSystem n).bruhatPartialOrder.le σ.val τ.val ↔ _
  rw [CoxeterSystem.bruhatPartialOrder_le]

theorem lt_iff {n : ℕ} (σ τ : InvolutionBruhat n) :
    σ < τ ↔ (TauCeti.permCoxeterSystem n).BruhatLE σ.val τ.val ∧ σ.val ≠ τ.val := by
  change (TauCeti.permCoxeterSystem n).bruhatPartialOrder.lt σ.val τ.val ↔ _
  rw [CoxeterSystem.bruhatPartialOrder_lt]

instance instOne (n : ℕ) : One (InvolutionBruhat n) := ⟨⟨1, mul_one 1⟩⟩

@[simp] theorem val_one (n : ℕ) : (1 : InvolutionBruhat n).val = 1 := rfl

instance instOrderBot (n : ℕ) : OrderBot (InvolutionBruhat n) where
  bot := 1
  bot_le σ := by
    rw [le_iff, val_one]
    exact (TauCeti.permCoxeterSystem n).one_bruhatLE σ.val

@[simp] theorem bot_eq_one (n : ℕ) : (⊥ : InvolutionBruhat n) = 1 := rfl

/-- The involution rank function `ellHat` on `InvolutionBruhat n`. -/
noncomputable def ellHat {n : ℕ} (σ : InvolutionBruhat n) : ℕ := Equiv.Perm.ellHat σ.val

theorem ellHat_def {n : ℕ} (σ : InvolutionBruhat n) : σ.ellHat = Equiv.Perm.ellHat σ.val := by
  rfl

/-- The FPF rank function `ellHatFPF` on `InvolutionBruhat n`. -/
noncomputable def ellHatFPF {n : ℕ} (σ : InvolutionBruhat n) : ℕ := Equiv.Perm.ellHatFPF σ.val

theorem ellHatFPF_def {n : ℕ} (σ : InvolutionBruhat n) :
    σ.ellHatFPF = Equiv.Perm.ellHatFPF σ.val := by
  rfl

/-- The number of rising 2-cycle pairs of `σ : InvolutionBruhat n`. -/
def cycCount {n : ℕ} (σ : InvolutionBruhat n) : ℕ := σ.val.cycCount

theorem cycCount_def {n : ℕ} (σ : InvolutionBruhat n) : σ.cycCount = σ.val.cycCount := by rfl

@[simp]
theorem ellHat_one (n : ℕ) : (1 : InvolutionBruhat n).ellHat = 0 := by
  rw [ellHat_def, val_one]
  exact Equiv.Perm.ellHat_one n

@[simp]
theorem ellHatFPF_one (n : ℕ) : (1 : InvolutionBruhat n).ellHatFPF = 0 := by
  rw [ellHatFPF_def, val_one]
  exact Equiv.Perm.ellHatFPF_one n

theorem ellHat_eq_card_visibleInversions {n : ℕ} (σ : InvolutionBruhat n) :
    σ.ellHat = σ.val.visibleInversions.card := by
  rw [ellHat_def]
  exact Equiv.Perm.ellHat_eq_card_visibleInversions σ.involutive

theorem ellHatFPF_eq_card_visibleInversions_sdiff {n : ℕ} (σ : InvolutionBruhat n) :
    σ.ellHatFPF = (σ.val.visibleInversions \ σ.val.cycPairs).card := by
  rw [ellHatFPF_def]
  exact Equiv.Perm.ellHatFPF_eq_card_visibleInversions_sdiff σ.involutive

end InvolutionBruhat

/-- The induced strong Bruhat poset on fixed-point-free involutions of `Fin (2 * n)`. -/
@[ext]
structure FPFInvolutionBruhat (n : ℕ) where
  /-- Underlying permutation in `S_{2n}`. -/
  val : Perm (Fin (2 * n))
  /-- Fixed-point-free involution proof. -/
  isPerfectMatching : TauCeti.IsPerfectMatching val
  deriving DecidableEq

namespace FPFInvolutionBruhat

theorem val_injective {n : ℕ} : Function.Injective (@val n) := by
  intro a b h
  exact FPFInvolutionBruhat.ext h

theorem involutive {n : ℕ} (τ : FPFInvolutionBruhat n) : Function.Involutive τ.val :=
  τ.isPerfectMatching.involutive

theorem mul_self {n : ℕ} (τ : FPFInvolutionBruhat n) : τ.val * τ.val = 1 := by
  ext x
  simp [Perm.mul_apply, τ.isPerfectMatching.apply_apply]

/-- Equivalence between `FPFInvolutionBruhat n` and `TauCeti.PerfectMatching (Fin (2 * n))`. -/
def equivPerfectMatching (n : ℕ) :
    FPFInvolutionBruhat n ≃ TauCeti.PerfectMatching (Fin (2 * n)) where
  toFun τ := TauCeti.PerfectMatching.mk τ.val τ.isPerfectMatching.apply_apply
    τ.isPerfectMatching.apply_ne
  invFun M := ⟨M.val, TauCeti.isPerfectMatching_iff.mpr ⟨M.apply_apply, M.apply_ne⟩⟩
  left_inv τ := by
    ext x
    simp [TauCeti.PerfectMatching.val_mk]
  right_inv M := by
    refine TauCeti.PerfectMatching.ext_of_eqOn (s := (_root_.Set.univ : _root_.Set (Fin (2 * n))))
      (fun _ h ↦ absurd (_root_.Set.mem_univ _) h) fun x _ ↦ ?_
    simp [TauCeti.PerfectMatching.val_mk]

@[simp]
theorem equivPerfectMatching_apply_val {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (equivPerfectMatching n τ).val = τ.val := by
  change (TauCeti.PerfectMatching.mk τ.val _ _).val = τ.val
  rw [TauCeti.PerfectMatching.val_mk]

@[simp]
theorem equivPerfectMatching_symm_apply_val {n : ℕ}
    (M : TauCeti.PerfectMatching (Fin (2 * n))) :
    ((equivPerfectMatching n).symm M).val = M.val := by
  rfl

instance instFintype (n : ℕ) : Fintype (FPFInvolutionBruhat n) :=
  Fintype.ofEquiv (TauCeti.PerfectMatching (Fin (2 * n))) (equivPerfectMatching n).symm

/-- The cardinality of `FPFInvolutionBruhat n` equals `(2 * n - 1)‼`. -/
theorem card_eq_doubleFactorial (n : ℕ) :
    Fintype.card (FPFInvolutionBruhat n) = (2 * n - 1)‼ := by
  rw [Fintype.card_congr (equivPerfectMatching n),
    TauCeti.card_perfectMatching (Fin (2 * n)) (Fintype.card_fin (2 * n))]

@[instance_reducible]
noncomputable instance instPartialOrder (n : ℕ) : PartialOrder (FPFInvolutionBruhat n) :=
  @PartialOrder.lift (FPFInvolutionBruhat n) (Perm (Fin (2 * n)))
    (TauCeti.permCoxeterSystem (2 * n)).bruhatPartialOrder val val_injective

theorem le_iff {n : ℕ} (σ τ : FPFInvolutionBruhat n) :
    σ ≤ τ ↔ (TauCeti.permCoxeterSystem (2 * n)).BruhatLE σ.val τ.val := by
  change (TauCeti.permCoxeterSystem (2 * n)).bruhatPartialOrder.le σ.val τ.val ↔ _
  rw [CoxeterSystem.bruhatPartialOrder_le]

theorem lt_iff {n : ℕ} (σ τ : FPFInvolutionBruhat n) :
    σ < τ ↔ (TauCeti.permCoxeterSystem (2 * n)).BruhatLE σ.val τ.val ∧ σ.val ≠ τ.val := by
  change (TauCeti.permCoxeterSystem (2 * n)).bruhatPartialOrder.lt σ.val τ.val ↔ _
  rw [CoxeterSystem.bruhatPartialOrder_lt]

/-- Canonical order embedding `FPFInvolutionBruhat n ↪o InvolutionBruhat (2 * n)`. -/
def toInvolutionBruhat (n : ℕ) : FPFInvolutionBruhat n ↪o InvolutionBruhat (2 * n) where
  toFun τ := ⟨τ.val, τ.mul_self⟩
  inj' a b h := FPFInvolutionBruhat.ext (congrArg InvolutionBruhat.val h)
  map_rel_iff' := by
    intro a b
    rw [InvolutionBruhat.le_iff, FPFInvolutionBruhat.le_iff]
    rfl

@[simp]
theorem toInvolutionBruhat_apply_val {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (toInvolutionBruhat n τ).val = τ.val := by
  rfl

/-- The FPF involution rank function `ellHatFPF` on `FPFInvolutionBruhat n`. -/
noncomputable def ellHatFPF {n : ℕ} (τ : FPFInvolutionBruhat n) : ℕ := Equiv.Perm.ellHatFPF τ.val

theorem ellHatFPF_def {n : ℕ} (τ : FPFInvolutionBruhat n) :
    τ.ellHatFPF = Equiv.Perm.ellHatFPF τ.val := by
  rfl

theorem ellHatFPF_eq {n : ℕ} (τ : FPFInvolutionBruhat n) :
    τ.ellHatFPF = ((TauCeti.permCoxeterSystem (2 * n)).length τ.val - n) / 2 := by
  rw [ellHatFPF_def]
  exact Equiv.Perm.ellHatFPF_eq_of_isPerfectMatching τ.isPerfectMatching

theorem ellHat_sub_n_eq_ellHatFPF {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (toInvolutionBruhat n τ).ellHat - n = τ.ellHatFPF := by
  rw [InvolutionBruhat.ellHat_def, ellHatFPF_def, toInvolutionBruhat_apply_val]
  exact ellHat_sub_eq_ellHatFPF_of_isPerfectMatching τ.isPerfectMatching

theorem ellHatFPF_strictMono (n : ℕ) :
    StrictMono (fun τ : FPFInvolutionBruhat n ↦ τ.ellHatFPF) := by
  intro σ τ hlt
  rw [lt_iff] at hlt
  have hlen := CoxeterSystem.BruhatLE.length_lt_of_ne hlt.1 hlt.2
  have hσ := two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching σ.isPerfectMatching
  have hτ := two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching τ.isPerfectMatching
  rw [← ellHatFPF_def] at hσ hτ
  dsimp only
  omega

end FPFInvolutionBruhat

end Posets

end Equiv.Perm

namespace Order

/-- The rank generating function `R_P(q) = ∑ p ∈ P, q^{rank(p)}` of a finite `ℕ`-graded
poset `P`. -/
def rankGenPoly (P : Type*) [Fintype P] [PartialOrder P] [GradeMinOrder ℕ P]
    {R : Type*} [CommSemiring R] (q : R) : R :=
  ∑ p : P, q ^ grade ℕ p

theorem rankGenPoly_def (P : Type*) [Fintype P] [PartialOrder P] [GradeMinOrder ℕ P]
    {R : Type*} [CommSemiring R] (q : R) :
    rankGenPoly P q = ∑ p : P, q ^ grade ℕ p := by
  rfl

end Order
