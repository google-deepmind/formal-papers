/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Game.MisereExpansion

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# $\mathcal{U}$-Simplest Forms in Misère Game Theory

This module formalizes A. N. Siegel's canonical-form theory of $\mathcal{U}$-simplest forms for
augmented short game forms (`SetTheory.AugGame`) modulo a misère universe
`SetTheory.MisereUniverse`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **$\mathcal{U}$-simplest forms (`SetTheory.AugGame.IsSimplestForm`)**: augmented forms with no
   $\mathcal{U}$-reversible options, no $\mathcal{U}$-dominated options, no unnecessary Left or
   Right tombstones, and all ordinary options recursively in $\mathcal{U}$-simplest form.
2. **Uniqueness (`SetTheory.AugGame.IsSimplestForm.eq_of_misereEquiv`)**: any two
   $\mathcal{U}$-simplest forms that are equivalent modulo $\mathcal{U}$ are equal as augmented
   forms.
3. **Constructive existence (`SetTheory.AugGame.exists_isSimplestForm`,
   `SetTheory.AugGame.simplestForm`)**: every augmented form admits a unique $\mathcal{U}$-simplest
   form `simplestForm U G ≡[U] G` of formal birthday at most `G.formalBirthday`, commuting with
   conjugation (`simplestForm_conj`) and preserving membership in $\hat{\mathcal{U}}$
   (`simplestForm_hasExpansion_of_hasExpansion`, `simplestForm_hasExpansion`).

## Main definitions

* `SetTheory.AugGame.IsSimplestForm`: $\mathcal{U}$-simplest form predicate on `AugGame`.
* `SetTheory.AugGame.simplestForm`: canonical $\mathcal{U}$-simplest form representative of an
  augmented game form.

## Main results

* `SetTheory.AugGame.IsSimplestForm.eq_of_misereEquiv`: uniqueness of $\mathcal{U}$-simplest
  forms up to `MisereEquiv U`.
* `SetTheory.AugGame.exists_isSimplestForm`: existence of a $\mathcal{U}$-simplest form
  equivalent modulo `U`, with non-increasing formal birthday and $\hat{\mathcal{U}}$-preservation.
* `SetTheory.AugGame.simplestForm_eq_iff`: characterization of `MisereEquiv U` via equality of
  $\mathcal{U}$-simplest forms.
* `SetTheory.AugGame.simplestForm_conj`: commutation of `simplestForm` with conjugation.
* `SetTheory.AugGame.simplestForm_hasExpansion_of_hasExpansion`,
  `SetTheory.AugGame.simplestForm_hasExpansion`: $\hat{\mathcal{U}}$ membership of simplest forms.

## References

* A. N. Siegel, *On the general dead-ending universe of partizan games*, in *Games of No Chance 6*,
  Cambridge University Press, 2025, DOI `10.1017/9781009565486.008`, `arXiv:2312.16259`.
* A. N. Siegel, *Misère canonical forms of partizan games*, `arXiv:math/0703565`, 2007.
* Alfie Davies, Vishal Yadav, *Invertibility in the Misère Multiverse*, arXiv:2410.06924 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory

namespace AugGame

/-! ### 1. $\mathcal{U}$-Simplest Forms and Uniqueness -/

/-- An augmented form `G` is in `U`-simplest form if `G` has no `U`-reversible options, no
`U`-dominated options, no unnecessary Left or Right tombstones, and every ordinary option of `G` is
recursively in `U`-simplest form. -/
def IsSimplestForm (U : MisereUniverse) (G : AugGame) : Prop :=
  (∀ x ∈ G.leftOpts, ¬ IsLeftReversible U G x) ∧
  (∀ y ∈ G.rightOpts, ¬ IsRightReversible U G y) ∧
  (∀ x ∈ G.leftOpts, ¬ IsLeftDominated U G x) ∧
  (∀ y ∈ G.rightOpts, ¬ IsRightDominated U G y) ∧
  ¬ HasUnnecessaryLeftTomb U G ∧
  ¬ HasUnnecessaryRightTomb U G ∧
  (∀ x ∈ G.leftOpts, IsSimplestForm U x) ∧
  (∀ y ∈ G.rightOpts, IsSimplestForm U y)
termination_by G.formalBirthday
decreasing_by
  all_goals
    first
    | exact formalBirthday_lt_of_mem_left ‹_›
    | exact formalBirthday_lt_of_mem_right ‹_›

/-- Unfolding characterization of `IsSimplestForm U G`. -/
theorem isSimplestForm_iff {U : MisereUniverse} {G : AugGame} :
    IsSimplestForm U G ↔
      (∀ x ∈ G.leftOpts, ¬ IsLeftReversible U G x) ∧
      (∀ y ∈ G.rightOpts, ¬ IsRightReversible U G y) ∧
      (∀ x ∈ G.leftOpts, ¬ IsLeftDominated U G x) ∧
      (∀ y ∈ G.rightOpts, ¬ IsRightDominated U G y) ∧
      ¬ HasUnnecessaryLeftTomb U G ∧
      ¬ HasUnnecessaryRightTomb U G ∧
      (∀ x ∈ G.leftOpts, IsSimplestForm U x) ∧
      (∀ y ∈ G.rightOpts, IsSimplestForm U y) := by
  rw [IsSimplestForm]

/-- The zero game `0` is in `U`-simplest form for every misère universe `U`. -/
@[simp] theorem isSimplestForm_zero (U : MisereUniverse) : IsSimplestForm U 0 := by
  rw [isSimplestForm_iff]
  simp

/-- Every Left option of a `U`-simplest form is in `U`-simplest form. -/
theorem IsSimplestForm.of_mem_left {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {x : AugGame} (hx : x ∈ G.leftOpts) : IsSimplestForm U x :=
  (isSimplestForm_iff.mp hG).2.2.2.2.2.2.1 x hx

/-- Every Right option of a `U`-simplest form is in `U`-simplest form. -/
theorem IsSimplestForm.of_mem_right {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {y : AugGame} (hy : y ∈ G.rightOpts) : IsSimplestForm U y :=
  (isSimplestForm_iff.mp hG).2.2.2.2.2.2.2 y hy

/-- No Left option of a `U`-simplest form is `U`-reversible. -/
theorem IsSimplestForm.not_leftReversible {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {x : AugGame} (hx : x ∈ G.leftOpts) :
    ¬ IsLeftReversible U G x :=
  (isSimplestForm_iff.mp hG).1 x hx

/-- No Right option of a `U`-simplest form is `U`-reversible. -/
theorem IsSimplestForm.not_rightReversible {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {y : AugGame} (hy : y ∈ G.rightOpts) :
    ¬ IsRightReversible U G y :=
  (isSimplestForm_iff.mp hG).2.1 y hy

/-- No Left option of a `U`-simplest form is `U`-dominated. -/
theorem IsSimplestForm.not_leftDominated {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {x : AugGame} (hx : x ∈ G.leftOpts) :
    ¬ IsLeftDominated U G x :=
  (isSimplestForm_iff.mp hG).2.2.1 x hx

/-- No Right option of a `U`-simplest form is `U`-dominated. -/
theorem IsSimplestForm.not_rightDominated {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) {y : AugGame} (hy : y ∈ G.rightOpts) :
    ¬ IsRightDominated U G y :=
  (isSimplestForm_iff.mp hG).2.2.2.1 y hy

/-- Conjugation preserves $\mathcal{U}$-simplest forms. -/
theorem IsSimplestForm.conj {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) : IsSimplestForm U (AugGame.conj G) := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [isSimplestForm_iff] at hG ⊢
    rcases hG with ⟨hLR, hRR, hLD, hRD, hTL, hTR, hSL, hSR⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [isLeftReversible_conj_iff]; exact hRR y hy
    · intro y hy
      rw [rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [isRightReversible_conj_iff]; exact hLR x hx
    · intro x hx
      rw [leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [isLeftDominated_conj_iff]; exact hRD y hy
    · intro y hy
      rw [rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [isRightDominated_conj_iff]; exact hLD x hx
    · rw [hasUnnecessaryLeftTomb_conj_iff]; exact hTR
    · rw [hasUnnecessaryRightTomb_conj_iff]; exact hTL
    · intro x hx
      rw [leftOpts_conj, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ihR y hy (hSR y hy)
    · intro y hy
      rw [rightOpts_conj, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ihL x hx (hSL x hx)

private theorem leftOpts_subset_of_misereEquiv {U : MisereUniverse} {A B : AugGame}
    (hA : IsSimplestForm U A) (hB : IsSimplestForm U B) (hAB : MisereEquiv U A B)
    (ih : ∀ aL ∈ A.leftOpts, ∀ bL ∈ B.leftOpts, MisereEquiv U aL bL → aL = bL) :
    A.leftOpts ⊆ B.leftOpts := by
  intro aL haL
  have hCompAB := misereLE_iff.mp hAB.1
  have hCompBA := misereLE_iff.mp hAB.2
  rcases hCompBA.2.1 aL haL with ⟨bL, hbL, hle1⟩ | ⟨aLR, haLR, hle1⟩
  · rcases hCompAB.2.1 bL hbL with ⟨aL', haL', hle2⟩ | ⟨bLR, hbLR, hle2⟩
    · by_cases heqOpt : aL' = aL
      · subst aL'
        have hEq := ih aL haL bL hbL ⟨hle2, hle1⟩
        rwa [hEq]
      · exfalso
        exact hA.not_leftDominated haL ⟨haL, aL', haL', heqOpt, misereLE_trans hle2 hle1⟩
    · exfalso
      exact hB.not_leftReversible hbL ⟨hbL, bLR, hbLR, misereLE_trans hAB.2 hle2⟩
  · exfalso
    exact hA.not_leftReversible haL ⟨haL, aLR, haLR, misereLE_trans hAB.1 hle1⟩

private theorem rightOpts_subset_of_misereEquiv {U : MisereUniverse} {A B : AugGame}
    (hA : IsSimplestForm U A) (hB : IsSimplestForm U B) (hAB : MisereEquiv U A B)
    (ih : ∀ aR ∈ A.rightOpts, ∀ bR ∈ B.rightOpts, MisereEquiv U aR bR → aR = bR) :
    A.rightOpts ⊆ B.rightOpts := by
  intro aR haR
  have hCompAB := misereLE_iff.mp hAB.1
  have hCompBA := misereLE_iff.mp hAB.2
  rcases hCompAB.1 aR haR with ⟨bR, hbR, hle1⟩ | ⟨aRL, haRL, hle1⟩
  · rcases hCompBA.1 bR hbR with ⟨aR', haR', hle2⟩ | ⟨bRL, hbRL, hle2⟩
    · by_cases heqOpt : aR' = aR
      · subst aR'
        have hEq := ih aR haR bR hbR ⟨hle1, hle2⟩
        rwa [hEq]
      · exfalso
        exact hA.not_rightDominated haR ⟨haR, aR', haR', heqOpt, misereLE_trans hle1 hle2⟩
    · exfalso
      exact hB.not_rightReversible hbR ⟨hbR, bRL, hbRL, misereLE_trans hle2 hAB.1⟩
  · exfalso
    exact hA.not_rightReversible haR ⟨haR, aRL, haRL, misereLE_trans hle1 hAB.2⟩

private theorem false_of_hasLeftTomb_false_true {U : MisereUniverse} {A B : AugGame}
    (hB : IsSimplestForm U B) (hAB : MisereEquiv U A B)
    (hLEq : A.leftOpts = B.leftOpts) (hREq : A.rightOpts = B.rightOpts)
    (htA : A.hasLeftTomb = false) (htB : B.hasLeftTomb = true) : False := by
  have hBEnd : B.IsLeftEndLike := by
    rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr htB
  have hSLA : IsLeftStrong U A := (misereLE_iff.mp hAB.1).2.2.1 hBEnd
  rw [← mk_eta A, htA] at hSLA
  have hSLmk : IsLeftStrong U (mk B.leftOpts B.rightOpts false B.hasRightTomb) := by
    rw [← hLEq, ← hREq]
    exact isLeftStrong_mk_iff.mp hSLA
  exact (isSimplestForm_iff.mp hB).2.2.2.2.1 ⟨htB, hSLmk⟩

private theorem false_of_hasRightTomb_false_true {U : MisereUniverse} {A B : AugGame}
    (hB : IsSimplestForm U B) (hAB : MisereEquiv U A B)
    (hLEq : A.leftOpts = B.leftOpts) (hREq : A.rightOpts = B.rightOpts)
    (htA : A.hasRightTomb = false) (htB : B.hasRightTomb = true) : False := by
  have hBEnd : B.IsRightEndLike := by
    rw [isRightEndLike_iff_empty_or_tomb]; exact Or.inr htB
  have hSRA : IsRightStrong U A := (misereLE_iff.mp hAB.2).2.2.2 hBEnd
  rw [← mk_eta A, htA] at hSRA
  have hSRmk : IsRightStrong U (mk B.leftOpts B.rightOpts B.hasLeftTomb false) := by
    rw [← hLEq, ← hREq]
    exact isRightStrong_mk_iff.mp hSRA
  exact (isSimplestForm_iff.mp hB).2.2.2.2.2.1 ⟨htB, hSRmk⟩

/-- **Uniqueness of $\mathcal{U}$-Simplest Forms**: if `G` and `H` are both in `U`-simplest form
and `G ≡[U] H`, then `G = H`. -/
theorem IsSimplestForm.eq_of_misereEquiv {U : MisereUniverse} {G H : AugGame}
    (hG : IsSimplestForm U G) (hH : IsSimplestForm U H) (heq : MisereEquiv U G H) :
    G = H := by
  have hAux : ∀ (N : ℕ) (A B : AugGame),
      A.formalBirthday + B.formalBirthday ≤ N →
      IsSimplestForm U A → IsSimplestForm U B → MisereEquiv U A B → A = B := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro A B hN hA hB hAB
      -- Step 1: Identify Left option sets via the induction hypothesis and non-domination.
      have ihL : ∀ aL ∈ A.leftOpts, ∀ bL ∈ B.leftOpts, MisereEquiv U aL bL → aL = bL := by
        intro aL haL bL hbL heqL
        have hbaL := formalBirthday_lt_of_mem_left haL
        have hbbL := formalBirthday_lt_of_mem_left hbL
        exact ih (aL.formalBirthday + bL.formalBirthday) (by omega) aL bL (le_refl _)
          (hA.of_mem_left haL) (hB.of_mem_left hbL) heqL
      have hLEq : A.leftOpts = B.leftOpts := Finset.Subset.antisymm
        (leftOpts_subset_of_misereEquiv hA hB hAB ihL)
        (leftOpts_subset_of_misereEquiv hB hA (misereEquiv_symm hAB)
          (fun b hb a ha heq' ↦ (ihL a ha b hb (misereEquiv_symm heq')).symm))
      -- Step 2: Identify Right option sets symmetrically.
      have ihR : ∀ aR ∈ A.rightOpts, ∀ bR ∈ B.rightOpts, MisereEquiv U aR bR → aR = bR := by
        intro aR haR bR hbR heqR
        have hbaR := formalBirthday_lt_of_mem_right haR
        have hbbR := formalBirthday_lt_of_mem_right hbR
        exact ih (aR.formalBirthday + bR.formalBirthday) (by omega) aR bR (le_refl _)
          (hA.of_mem_right haR) (hB.of_mem_right hbR) heqR
      have hREq : A.rightOpts = B.rightOpts := Finset.Subset.antisymm
        (rightOpts_subset_of_misereEquiv hA hB hAB ihR)
        (rightOpts_subset_of_misereEquiv hB hA (misereEquiv_symm hAB)
          (fun b hb a ha heq' ↦ (ihR a ha b hb (misereEquiv_symm heq')).symm))
      -- Step 3: Match Left and Right tombstones via absence of unnecessary tombstones.
      have htLEq : A.hasLeftTomb = B.hasLeftTomb := by
        cases htA : A.hasLeftTomb <;> cases htB : B.hasLeftTomb
        · rfl
        · exact absurd (false_of_hasLeftTomb_false_true hB hAB hLEq hREq htA htB) id
        · exact absurd (false_of_hasLeftTomb_false_true hA (misereEquiv_symm hAB)
            hLEq.symm hREq.symm htB htA) id
        · rfl
      have htREq : A.hasRightTomb = B.hasRightTomb := by
        cases htA : A.hasRightTomb <;> cases htB : B.hasRightTomb
        · rfl
        · exact absurd (false_of_hasRightTomb_false_true hB hAB hLEq hREq htA htB) id
        · exact absurd (false_of_hasRightTomb_false_true hA (misereEquiv_symm hAB)
            hLEq.symm hREq.symm htB htA) id
        · rfl
      ext <;> simp [hLEq, hREq, htLEq, htREq]
  exact hAux (G.formalBirthday + H.formalBirthday) G H (le_refl _) hG hH heq

/-! ### 2. Constructive Existence of $\mathcal{U}$-Simplest Forms -/

private theorem formalBirthday_mk_le {L R : Finset AugGame} {tL tR : Bool} {n : ℕ}
    (hL : ∀ x ∈ L, x.formalBirthday < n)
    (hR : ∀ y ∈ R, y.formalBirthday < n)
    (ht : (tL || tR) = true → 1 ≤ n) :
    (mk L R tL tR).formalBirthday ≤ n := by
  rw [formalBirthday_mk]
  apply max_le
  · apply max_le <;> rw [Finset.sup_le_iff]
    · exact fun x hx ↦ hL x hx
    · exact fun y hy ↦ hR y hy
  · split_ifs with h
    · exact ht h
    · exact Nat.zero_le n

private theorem isRightStrong_of_same_right {A : Set AugGame} {G : AugGame}
    {L : Finset AugGame} {tL : Bool}
    (hEnd : (mk L G.rightOpts tL G.hasRightTomb).IsRightEndLike) :
    IsRightStrong A G := by
  rw [isRightEndLike_mk] at hEnd
  exact isRightStrong_of_isRightEndLike (by rwa [isRightEndLike_iff_empty_or_tomb])

private theorem right_end_bound_of_same_right {U : MisereUniverse} {G H : AugGame}
    {L : Finset AugGame} {tL : Bool}
    (hExp : HasExpansion U G) (hle : MisereLE U G H)
    (hEnd : (mk L G.rightOpts tL G.hasRightTomb).IsRightEndLike) :
    ∃ E ∈ U, E.rightOpts = ∅ ∧ MisereLE U E H := by
  rw [isRightEndLike_mk] at hEnd
  obtain ⟨E, hEU, hE0, hEG⟩ := (hasExpansion_iff.mp hExp).2.2.1
    (by rwa [isRightEndLike_iff_empty_or_tomb])
  exact ⟨E, hEU, hE0, misereLE_trans hEG hle⟩

private theorem misereLE_mk_congr {U : MisereUniverse}
    {L₁ L₂ R₁ R₂ : Finset AugGame} {tL tR : Bool}
    (hL₁ : ∀ x ∈ L₁, ∃ x' ∈ L₂, MisereLE U x' x)
    (hL₂ : ∀ x' ∈ L₂, ∃ x ∈ L₁, MisereLE U x x')
    (hR₁ : ∀ y ∈ R₁, ∃ y' ∈ R₂, MisereLE U y y')
    (hR₂ : ∀ y' ∈ R₂, ∃ y ∈ R₁, MisereLE U y' y) :
    MisereLE U (mk L₁ R₁ tL tR) (mk L₂ R₂ tL tR) := by
  refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
  · intro g' hg'
    rw [rightOpts_mk] at hg'
    obtain ⟨y', hy', hle⟩ := hR₁ g' hg'
    exact Or.inl ⟨y', by rw [rightOpts_mk]; exact hy', hle⟩
  · intro h' hh'
    rw [leftOpts_mk] at hh'
    obtain ⟨x, hx, hle⟩ := hL₂ h' hh'
    exact Or.inl ⟨x, by rw [leftOpts_mk]; exact hx, hle⟩
  · intro hEnd
    apply isLeftStrong_of_isLeftEndLike
    simp only [isLeftEndLike_mk] at hEnd ⊢
    rcases hEnd with h0 | ht
    · left
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      obtain ⟨x', hx', _⟩ := hL₁ x hx
      simp [h0] at hx'
    · exact Or.inr ht
  · intro gEnd
    apply isRightStrong_of_isRightEndLike
    simp only [isRightEndLike_mk] at gEnd ⊢
    rcases gEnd with h0 | ht
    · left
      ext y'
      simp only [Finset.notMem_empty, iff_false]
      intro hy'
      obtain ⟨y, hy, _⟩ := hR₂ y' hy'
      simp [h0] at hy
    · exact Or.inr ht

private theorem misereEquiv_mk_congr {U : MisereUniverse}
    {L₁ L₂ R₁ R₂ : Finset AugGame} {tL tR : Bool}
    (hL₁ : ∀ x ∈ L₁, ∃ x' ∈ L₂, MisereEquiv U x x')
    (hL₂ : ∀ x' ∈ L₂, ∃ x ∈ L₁, MisereEquiv U x x')
    (hR₁ : ∀ y ∈ R₁, ∃ y' ∈ R₂, MisereEquiv U y y')
    (hR₂ : ∀ y' ∈ R₂, ∃ y ∈ R₁, MisereEquiv U y y') :
    MisereEquiv U (mk L₁ R₁ tL tR) (mk L₂ R₂ tL tR) :=
  ⟨misereLE_mk_congr
      (fun x hx ↦ let ⟨x', hx', h⟩ := hL₁ x hx; ⟨x', hx', h.2⟩)
      (fun x' hx' ↦ let ⟨x, hx, h⟩ := hL₂ x' hx'; ⟨x, hx, h.1⟩)
      (fun y hy ↦ let ⟨y', hy', h⟩ := hR₁ y hy; ⟨y', hy', h.1⟩)
      (fun y' hy' ↦ let ⟨y, hy, h⟩ := hR₂ y' hy'; ⟨y, hy, h.2⟩),
    misereLE_mk_congr
      (fun x' hx' ↦ let ⟨x, hx, h⟩ := hL₂ x' hx'; ⟨x, hx, h.1⟩)
      (fun x hx ↦ let ⟨x', hx', h⟩ := hL₁ x hx; ⟨x', hx', h.2⟩)
      (fun y' hy' ↦ let ⟨y, hy, h⟩ := hR₂ y' hy'; ⟨y, hy, h.2⟩)
      (fun y hy ↦ let ⟨y', hy', h⟩ := hR₁ y hy; ⟨y', hy', h.1⟩)⟩

private noncomputable def subposFinset (G : AugGame) : Finset AugGame :=
  insert G
    ((G.leftOpts.attach.biUnion fun x ↦ subposFinset x.val) ∪
      (G.rightOpts.attach.biUnion fun y ↦ subposFinset y.val))
termination_by G.formalBirthday
decreasing_by
  · exact formalBirthday_lt_of_mem_left x.property
  · exact formalBirthday_lt_of_mem_right y.property

private theorem self_mem_subposFinset (G : AugGame) : G ∈ subposFinset G := by
  rw [subposFinset]
  exact Finset.mem_insert_self G _

private theorem subposFinset_closed_of_mem (G : AugGame) :
    ∀ u ∈ subposFinset G, u.leftOpts ⊆ subposFinset G ∧ u.rightOpts ⊆ subposFinset G := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    intro u hu
    rw [subposFinset] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · rw [subposFinset]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, self_mem_subposFinset x⟩
      · rw [subposFinset]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, self_mem_subposFinset y⟩
    · rcases Finset.mem_union.mp hu with huL | huR
      · obtain ⟨x, _, hux⟩ := Finset.mem_biUnion.mp huL
        have ⟨hcL, hcR⟩ := ihL x.val x.property u hux
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rw [subposFinset]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, hcL hz⟩))
        · rw [subposFinset]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, hcR hz⟩))
      · obtain ⟨y, _, huy⟩ := Finset.mem_biUnion.mp huR
        have ⟨hcL, hcR⟩ := ihR y.val y.property u huy
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rw [subposFinset]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, Finset.mem_attach _ _, hcL hz⟩))
        · rw [subposFinset]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, Finset.mem_attach _ _, hcR hz⟩))

private theorem bypass_left_step {U : MisereUniverse} {G x xR : AugGame}
    (hx : x ∈ G.leftOpts) (hxR : xR ∈ x.rightOpts) (hle : MisereLE U G xR) :
    let G' := mk ((G.leftOpts.erase x) ∪ xR.leftOpts) G.rightOpts
      (G.hasLeftTomb || decide xR.IsLeftEndLike) G.hasRightTomb
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hle1 : MisereLE U G G' := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR
      exact Or.inl ⟨gR, by simpa [G'] using hgR, misereLE_refl _ _⟩
    · intro u hu
      simp only [G', leftOpts_mk, Finset.mem_union, Finset.mem_erase] at hu
      rcases hu with ⟨_, huL⟩ | huR
      · exact Or.inl ⟨u, huL, misereLE_refl _ _⟩
      · exact (misereLE_iff.mp hle).2.1 u huR
    · intro hEnd
      simp only [G', isLeftEndLike_mk, Finset.union_eq_empty, Bool.or_eq_true,
        decide_eq_true_eq] at hEnd
      rcases hEnd with ⟨_, hxR0⟩ | (htG | hxREnd)
      · exact isLeftStrong_of_misereLE hle
          (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inl hxR0)
      · exact isLeftStrong_of_isLeftEndLike
          (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr htG)
      · exact isLeftStrong_of_misereLE hle hxREnd
    · intro hGEnd
      apply isRightStrong_of_isRightEndLike
      rw [isRightEndLike_iff_empty_or_tomb] at hGEnd
      simpa [G'] using hGEnd
  have hG'xR : MisereLE U G' xR := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR
      simp only [G', rightOpts_mk] at hgR
      exact (misereLE_iff.mp hle).1 gR hgR
    · intro u hu
      left
      refine ⟨u, ?_, misereLE_refl _ _⟩
      simp only [G', leftOpts_mk, Finset.mem_union]
      exact Or.inr hu
    · intro hxREnd
      apply isLeftStrong_of_isLeftEndLike
      simp [G', hxREnd]
    · intro hG'End
      simp only [G', isRightEndLike_mk] at hG'End
      exact (misereLE_iff.mp hle).2.2.2
        (by rw [isRightEndLike_iff_empty_or_tomb]; exact hG'End)
  have hle2 : MisereLE U G' G := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR
      simp only [G', rightOpts_mk] at hgR
      exact Or.inl ⟨gR, hgR, misereLE_refl _ _⟩
    · intro u hu
      by_cases hux : u = x
      · subst u
        exact Or.inr ⟨xR, hxR, hG'xR⟩
      · left
        refine ⟨u, ?_, misereLE_refl _ _⟩
        simp only [G', leftOpts_mk, Finset.mem_union, Finset.mem_erase]
        exact Or.inl ⟨hux, hu⟩
    · intro hGEnd
      apply isLeftStrong_of_isLeftEndLike
      rw [isLeftEndLike_iff_empty_or_tomb] at hGEnd
      rcases hGEnd with h0 | ht
      · exfalso; simp [h0] at hx
      · simp [G', ht]
    · exact isRightStrong_of_same_right
  have heq : MisereEquiv U G G' := ⟨hle1, hle2⟩
  have hb : G'.formalBirthday ≤ G.formalBirthday := by
    have hbx := formalBirthday_lt_of_mem_left hx
    refine formalBirthday_mk_le ?_ ?_ (fun _ ↦ by omega)
    · intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact formalBirthday_lt_of_mem_left (Finset.mem_of_mem_erase hz1)
      · have h1 := formalBirthday_lt_of_mem_left hz2
        have h2 := formalBirthday_lt_of_mem_right hxR
        omega
    · intro y hy
      exact formalBirthday_lt_of_mem_right hy
  refine ⟨heq, hb, fun hExp ↦ ?_⟩
  rw [hasExpansion_iff]
  obtain ⟨G₁, hG₁U, heq₁⟩ := equiv_mem_of_hasExpansion hExp
  have hxExp := hasExpansion_of_mem_left hExp hx
  have hxRExp := hasExpansion_of_mem_right hxExp hxR
  refine ⟨⟨G₁, hG₁U, misereEquiv_trans (misereEquiv_symm heq) heq₁⟩, ?_, ?_, ?_, ?_⟩
  · intro hEnd
    simp only [G', isLeftEndLike_mk, Finset.union_eq_empty, Bool.or_eq_true,
      decide_eq_true_eq] at hEnd
    rcases hEnd with ⟨_, hxR0⟩ | (htG | hxREnd)
    · obtain ⟨E, hEU, hE0, hxRE⟩ := (hasExpansion_iff.mp hxRExp).2.1
        (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inl hxR0)
      exact ⟨E, hEU, hE0, misereLE_trans hG'xR hxRE⟩
    · obtain ⟨E, hEU, hE0, hGE⟩ := (hasExpansion_iff.mp hExp).2.1
        (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr htG)
      exact ⟨E, hEU, hE0, misereLE_trans hle2 hGE⟩
    · obtain ⟨E, hEU, hE0, hxRE⟩ := (hasExpansion_iff.mp hxRExp).2.1 hxREnd
      exact ⟨E, hEU, hE0, misereLE_trans hG'xR hxRE⟩
  · exact right_end_bound_of_same_right hExp hle1
  · intro z hz
    simp only [G', leftOpts_mk, Finset.mem_union, Finset.mem_erase] at hz
    rcases hz with ⟨_, hzL⟩ | hzR
    · exact hasExpansion_of_mem_left hExp hzL
    · exact hasExpansion_of_mem_left hxRExp hzR
  · intro z hz
    simp only [G', rightOpts_mk] at hz
    exact hasExpansion_of_mem_right hExp hz

private theorem conj_step_transfer {U : MisereUniverse} {G C G' : AugGame}
    (hstep : MisereEquiv U (AugGame.conj G) C ∧ C.formalBirthday ≤ (AugGame.conj G).formalBirthday ∧
      (HasExpansion U (AugGame.conj G) → HasExpansion U C))
    (hConjEq : AugGame.conj C = G') :
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  rcases hstep with ⟨heqC, hbC, hexpC⟩
  refine ⟨?_, ?_, ?_⟩
  · have := (misereEquiv_conj_iff U.conjClosed).mpr heqC
    rwa [conj_conj, hConjEq] at this
  · rw [← hConjEq, formalBirthday_conj]
    simpa [formalBirthday_conj] using hbC
  · intro hExp
    have := (hexpC hExp.conj).conj
    rwa [hConjEq] at this

private theorem bypass_right_step {U : MisereUniverse} {G y yL : AugGame}
    (hy : y ∈ G.rightOpts) (hyL : yL ∈ y.leftOpts) (hle : MisereLE U yL G) :
    let G' := mk G.leftOpts ((G.rightOpts.erase y) ∪ yL.rightOpts)
      G.hasLeftTomb (G.hasRightTomb || decide yL.IsRightEndLike)
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hcy : AugGame.conj y ∈ (AugGame.conj G).leftOpts := by
    rw [leftOpts_conj]; exact Finset.mem_image_of_mem _ hy
  have hcyL : AugGame.conj yL ∈ (AugGame.conj y).rightOpts := by
    rw [rightOpts_conj]; exact Finset.mem_image_of_mem _ hyL
  have hcle : MisereLE U (AugGame.conj G) (AugGame.conj yL) :=
    (misereLE_conj_iff U.conjClosed).mpr hle
  refine conj_step_transfer (bypass_left_step hcy hcyL hcle) ?_
  apply AugGame.ext
  · ext z
    simp [G', leftOpts_conj, rightOpts_conj, conj_conj]
  · ext z
    simp only [G', rightOpts_conj, leftOpts_mk, rightOpts_mk, leftOpts_conj, Finset.mem_image,
      Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨w, ⟨hwne, ⟨u, hu, rfl⟩⟩ | ⟨u, hu, rfl⟩, rfl⟩
      · rw [conj_conj]
        exact Or.inl ⟨fun huy ↦ hwne (congrArg AugGame.conj huy), hu⟩
      · rw [conj_conj]
        exact Or.inr hu
    · rintro (⟨hzne, hz⟩ | hz)
      · refine ⟨AugGame.conj z, Or.inl ⟨fun hcz ↦ hzne ?_, ⟨z, hz, rfl⟩⟩, conj_conj z⟩
        have := congrArg AugGame.conj hcz; simpa [conj_conj] using this
      · exact ⟨AugGame.conj z, Or.inr ⟨z, hz, rfl⟩, conj_conj z⟩
  · simp [G']
  · simp [G']

private theorem dom_left_step {U : MisereUniverse} {G x x' : AugGame}
    (hx : x ∈ G.leftOpts) (hx' : x' ∈ G.leftOpts) (hne : x' ≠ x) (hle : MisereLE U x' x) :
    let G' := mk (G.leftOpts.erase x) G.rightOpts G.hasLeftTomb G.hasRightTomb
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hx'mem : x' ∈ G.leftOpts.erase x := Finset.mem_erase.mpr ⟨hne, hx'⟩
  have hle1 : MisereLE U G G' := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR
      exact Or.inl ⟨gR, by simpa [G'] using hgR, misereLE_refl _ _⟩
    · intro u hu
      simp only [G', leftOpts_mk, Finset.mem_erase] at hu
      exact Or.inl ⟨u, hu.2, misereLE_refl _ _⟩
    · intro hEnd
      simp only [G', isLeftEndLike_mk] at hEnd
      rcases hEnd with h0 | ht
      · exfalso; simp [h0] at hx'mem
      · exact isLeftStrong_of_isLeftEndLike
          (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr ht)
    · intro hGEnd
      apply isRightStrong_of_isRightEndLike
      rw [isRightEndLike_iff_empty_or_tomb] at hGEnd
      simpa [G'] using hGEnd
  have hle2 : MisereLE U G' G := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR
      simp only [G', rightOpts_mk] at hgR
      exact Or.inl ⟨gR, hgR, misereLE_refl _ _⟩
    · intro u hu
      by_cases hux : u = x
      · subst u
        exact Or.inl ⟨x', by simpa [G'] using hx'mem, hle⟩
      · exact Or.inl ⟨u, by simp [G', hux, hu], misereLE_refl _ _⟩
    · intro hGEnd
      apply isLeftStrong_of_isLeftEndLike
      rw [isLeftEndLike_iff_empty_or_tomb] at hGEnd
      rcases hGEnd with h0 | ht
      · exfalso; simp [h0] at hx
      · simp [G', ht]
    · exact isRightStrong_of_same_right
  have heq : MisereEquiv U G G' := ⟨hle1, hle2⟩
  have hb : G'.formalBirthday ≤ G.formalBirthday := by
    have hbx := formalBirthday_lt_of_mem_left hx
    refine formalBirthday_mk_le ?_ ?_ (fun _ ↦ by omega)
    · intro z hz
      exact formalBirthday_lt_of_mem_left (Finset.mem_of_mem_erase hz)
    · intro y hy
      exact formalBirthday_lt_of_mem_right hy
  refine ⟨heq, hb, fun hExp ↦ ?_⟩
  rw [hasExpansion_iff]
  obtain ⟨G₁, hG₁U, heq₁⟩ := equiv_mem_of_hasExpansion hExp
  refine ⟨⟨G₁, hG₁U, misereEquiv_trans (misereEquiv_symm heq) heq₁⟩, ?_, ?_, ?_, ?_⟩
  · intro hEnd
    simp only [G', isLeftEndLike_mk] at hEnd
    rcases hEnd with h0 | ht
    · exfalso; simp [h0] at hx'mem
    · obtain ⟨E, hEU, hE0, hGE⟩ := (hasExpansion_iff.mp hExp).2.1
        (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr ht)
      exact ⟨E, hEU, hE0, misereLE_trans hle2 hGE⟩
  · exact right_end_bound_of_same_right hExp hle1
  · intro z hz
    simp only [G', leftOpts_mk, Finset.mem_erase] at hz
    exact hasExpansion_of_mem_left hExp hz.2
  · intro z hz
    simp only [G', rightOpts_mk] at hz
    exact hasExpansion_of_mem_right hExp hz

private theorem dom_right_step {U : MisereUniverse} {G y y' : AugGame}
    (hy : y ∈ G.rightOpts) (hy' : y' ∈ G.rightOpts) (hne : y' ≠ y) (hle : MisereLE U y y') :
    let G' := mk G.leftOpts (G.rightOpts.erase y) G.hasLeftTomb G.hasRightTomb
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hcy : AugGame.conj y ∈ (AugGame.conj G).leftOpts := by
    rw [leftOpts_conj]; exact Finset.mem_image_of_mem _ hy
  have hcy' : AugGame.conj y' ∈ (AugGame.conj G).leftOpts := by
    rw [leftOpts_conj]; exact Finset.mem_image_of_mem _ hy'
  have hcne : AugGame.conj y' ≠ AugGame.conj y := by
    intro hc
    apply hne
    have := congrArg AugGame.conj hc; simpa [conj_conj] using this
  have hcle : MisereLE U (AugGame.conj y') (AugGame.conj y) :=
    (misereLE_conj_iff U.conjClosed).mpr hle
  refine conj_step_transfer (dom_left_step hcy hcy' hcne hcle) ?_
  apply AugGame.ext
  · ext z
    simp [G', leftOpts_conj, rightOpts_conj, conj_conj]
  · ext z
    simp only [G', rightOpts_conj, leftOpts_mk, rightOpts_mk, leftOpts_conj, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · rintro ⟨w, ⟨hwne, ⟨u, hu, rfl⟩⟩, rfl⟩
      rw [conj_conj]
      exact ⟨fun huy ↦ hwne (congrArg AugGame.conj huy), hu⟩
    · rintro ⟨hzne, hz⟩
      refine ⟨AugGame.conj z, ⟨fun hcz ↦ hzne ?_, ⟨z, hz, rfl⟩⟩, conj_conj z⟩
      have := congrArg AugGame.conj hcz; simpa [conj_conj] using this
  · simp [G']
  · simp [G']

private theorem tomb_left_step {U : MisereUniverse} {G : AugGame}
    (ht : HasUnnecessaryLeftTomb U G) :
    let G' := mk G.leftOpts G.rightOpts false G.hasRightTomb
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hle1 : MisereLE U G G' := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR; exact Or.inl ⟨gR, by simpa [G'] using hgR, misereLE_refl _ _⟩
    · intro u hu; simp only [G', leftOpts_mk] at hu; exact Or.inl ⟨u, hu, misereLE_refl _ _⟩
    · intro _; exact isLeftStrong_of_isLeftEndLike
        (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inr ht.1)
    · intro hGEnd
      apply isRightStrong_of_isRightEndLike
      rw [isRightEndLike_iff_empty_or_tomb] at hGEnd
      simpa [G'] using hGEnd
  have hle2 : MisereLE U G' G := by
    refine misereLE_of_maintained_and_strong U.hereditary ?_ ?_ ?_ ?_
    · intro gR hgR; simp only [G', rightOpts_mk] at hgR; exact Or.inl ⟨gR, hgR, misereLE_refl _ _⟩
    · intro u hu; exact Or.inl ⟨u, by simpa [G'] using hu, misereLE_refl _ _⟩
    · intro _; exact ht.2
    · exact isRightStrong_of_same_right
  have heq : MisereEquiv U G G' := ⟨hle1, hle2⟩
  have hb : G'.formalBirthday ≤ G.formalBirthday := by
    refine formalBirthday_mk_le (fun x hx ↦ formalBirthday_lt_of_mem_left hx)
      (fun y hy ↦ formalBirthday_lt_of_mem_right hy) (fun h ↦ ?_)
    simp only [Bool.false_or] at h
    rw [← mk_eta G, formalBirthday_mk]
    exact le_max_of_le_right (by simp [h])
  refine ⟨heq, hb, fun hExp ↦ ?_⟩
  rw [hasExpansion_iff]
  obtain ⟨G₁, hG₁U, heq₁⟩ := equiv_mem_of_hasExpansion hExp
  refine ⟨⟨G₁, hG₁U, misereEquiv_trans (misereEquiv_symm heq) heq₁⟩, ?_, ?_, ?_, ?_⟩
  · intro hEnd
    simp only [G', isLeftEndLike_mk, Bool.false_eq_true, or_false] at hEnd
    obtain ⟨E, hEU, hE0, hGE⟩ := (hasExpansion_iff.mp hExp).2.1
      (by rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inl hEnd)
    exact ⟨E, hEU, hE0, misereLE_trans hle2 hGE⟩
  · exact right_end_bound_of_same_right hExp hle1
  · intro z hz; simp only [G', leftOpts_mk] at hz; exact hasExpansion_of_mem_left hExp hz
  · intro z hz; simp only [G', rightOpts_mk] at hz; exact hasExpansion_of_mem_right hExp hz

private theorem tomb_right_step {U : MisereUniverse} {G : AugGame}
    (ht : HasUnnecessaryRightTomb U G) :
    let G' := mk G.leftOpts G.rightOpts G.hasLeftTomb false
    MisereEquiv U G G' ∧ G'.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U G') := by
  intro G'
  have hcTR : HasUnnecessaryLeftTomb U (AugGame.conj G) :=
    hasUnnecessaryLeftTomb_conj_iff.mpr ht
  refine conj_step_transfer (tomb_left_step hcTR) ?_
  apply AugGame.ext
  · ext z; simp [G', leftOpts_conj, rightOpts_conj, conj_conj]
  · ext z; simp [G', leftOpts_conj, rightOpts_conj, conj_conj]
  · simp [G']
  · simp [G']

private noncomputable def redWeight (B : ℕ) (G : AugGame) : ℕ :=
  3 * (∑ x ∈ G.leftOpts, (B ^ x.formalBirthday : ℕ) +
    ∑ y ∈ G.rightOpts, (B ^ y.formalBirthday : ℕ)) +
    (if G.hasLeftTomb then 1 else 0) + (if G.hasRightTomb then 1 else 0)

@[simp] private theorem redWeight_mk (B : ℕ) (L R : Finset AugGame) (tL tR : Bool) :
    redWeight B (mk L R tL tR) =
      3 * (∑ x ∈ L, (B ^ x.formalBirthday : ℕ) + ∑ y ∈ R, (B ^ y.formalBirthday : ℕ)) +
        (if tL then 1 else 0) + (if tR then 1 else 0) := by
  simp [redWeight]

private theorem sum_union_nat_le (A B : Finset AugGame) (f : AugGame → ℕ) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  classical
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _

private theorem pow_sum_sub_lt {S T : Finset AugGame} {n : ℕ}
    (hpos : 1 ≤ n)
    (hSub : T ⊆ S)
    (hb : ∀ z ∈ T, z.formalBirthday < n) :
    let B := S.card + 1
    ∑ z ∈ T, (B ^ z.formalBirthday : ℕ) < B ^ n := by
  intro B
  have hBpos : 0 < B := Nat.succ_pos S.card
  by_cases hne : T.Nonempty
  · have hcard : T.card ≤ S.card := Finset.card_le_card hSub
    have hle : ∀ z ∈ T, (B ^ z.formalBirthday : ℕ) ≤ B ^ (n - 1) := by
      intro z hz
      have h1 := hb z hz
      exact Nat.pow_le_pow_right hBpos (by omega)
    have hsum : ∑ z ∈ T, (B ^ z.formalBirthday : ℕ) ≤ T.card * B ^ (n - 1) := by
      simpa using Finset.sum_le_card_nsmul T (fun z ↦ (B ^ z.formalBirthday : ℕ)) (B ^ (n - 1)) hle
    have hmul : T.card * B ^ (n - 1) < B * B ^ (n - 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hcard) (Nat.pow_pos hBpos)
    have hpow : B * B ^ (n - 1) = B ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.pow_pos hBpos

private theorem redWeight_bypass_left_lt {S : Finset AugGame} {G x xR : AugGame}
    (hx : x ∈ G.leftOpts) (hxR : xR ∈ x.rightOpts) (hxRLS : xR.leftOpts ⊆ S) :
    redWeight (S.card + 1)
      (mk ((G.leftOpts.erase x) ∪ xR.leftOpts) G.rightOpts
        (G.hasLeftTomb || decide xR.IsLeftEndLike) G.hasRightTomb) <
      redWeight (S.card + 1) G := by
  set B := S.card + 1
  have hltSum : ∑ z ∈ xR.leftOpts, (B ^ z.formalBirthday : ℕ) < B ^ x.formalBirthday := by
    have hb_pos : 1 ≤ x.formalBirthday := by
      have := formalBirthday_lt_of_mem_right hxR; omega
    exact pow_sum_sub_lt hb_pos hxRLS (fun z hz ↦
      lt_trans (formalBirthday_lt_of_mem_left hz) (formalBirthday_lt_of_mem_right hxR))
  have hUnionLe : ∑ z ∈ (G.leftOpts.erase x) ∪ xR.leftOpts, (B ^ z.formalBirthday : ℕ) ≤
      ∑ z ∈ G.leftOpts.erase x, (B ^ z.formalBirthday : ℕ) +
        ∑ z ∈ xR.leftOpts, (B ^ z.formalBirthday : ℕ) :=
    sum_union_nat_le _ _ _
  have hErase : ∑ z ∈ G.leftOpts.erase x, (B ^ z.formalBirthday : ℕ) + B ^ x.formalBirthday =
      ∑ z ∈ G.leftOpts, (B ^ z.formalBirthday : ℕ) :=
    Finset.sum_erase_add _ _ hx
  have htLe : (if (G.hasLeftTomb || decide xR.IsLeftEndLike) then 1 else 0) ≤
      (if G.hasLeftTomb then 1 else 0) + 1 := by
    cases G.hasLeftTomb <;> cases decide xR.IsLeftEndLike <;> decide
  rw [redWeight_mk, redWeight]
  omega

private theorem redWeight_bypass_right_lt {S : Finset AugGame} {G y yL : AugGame}
    (hy : y ∈ G.rightOpts) (hyL : yL ∈ y.leftOpts) (hyLRS : yL.rightOpts ⊆ S) :
    redWeight (S.card + 1)
      (mk G.leftOpts ((G.rightOpts.erase y) ∪ yL.rightOpts)
        G.hasLeftTomb (G.hasRightTomb || decide yL.IsRightEndLike)) <
      redWeight (S.card + 1) G := by
  set B := S.card + 1
  have hltSum : ∑ z ∈ yL.rightOpts, (B ^ z.formalBirthday : ℕ) < B ^ y.formalBirthday := by
    have hb_pos : 1 ≤ y.formalBirthday := by
      have := formalBirthday_lt_of_mem_left hyL; omega
    exact pow_sum_sub_lt hb_pos hyLRS (fun z hz ↦
      lt_trans (formalBirthday_lt_of_mem_right hz) (formalBirthday_lt_of_mem_left hyL))
  have hUnionLe : ∑ z ∈ (G.rightOpts.erase y) ∪ yL.rightOpts, (B ^ z.formalBirthday : ℕ) ≤
      ∑ z ∈ G.rightOpts.erase y, (B ^ z.formalBirthday : ℕ) +
        ∑ z ∈ yL.rightOpts, (B ^ z.formalBirthday : ℕ) :=
    sum_union_nat_le _ _ _
  have hErase : ∑ z ∈ G.rightOpts.erase y, (B ^ z.formalBirthday : ℕ) + B ^ y.formalBirthday =
      ∑ z ∈ G.rightOpts, (B ^ z.formalBirthday : ℕ) :=
    Finset.sum_erase_add _ _ hy
  have htLe : (if (G.hasRightTomb || decide yL.IsRightEndLike) then 1 else 0) ≤
      (if G.hasRightTomb then 1 else 0) + 1 := by
    cases G.hasRightTomb <;> cases decide yL.IsRightEndLike <;> decide
  rw [redWeight_mk, redWeight]
  omega

private theorem root_reduce_exists (U : MisereUniverse) (G₀ : AugGame)
    (hOptsL : ∀ x ∈ G₀.leftOpts, IsSimplestForm U x)
    (hOptsR : ∀ y ∈ G₀.rightOpts, IsSimplestForm U y) :
    ∃ H : AugGame, IsSimplestForm U H ∧ MisereEquiv U G₀ H ∧
      H.formalBirthday ≤ G₀.formalBirthday ∧
      (HasExpansion U G₀ → HasExpansion U H) := by
  let S := subposFinset G₀
  have hClosed : ∀ u ∈ S, u.leftOpts ⊆ S ∧ u.rightOpts ⊆ S :=
    subposFinset_closed_of_mem G₀
  let B := S.card + 1
  have hBpos : 0 < B := Nat.succ_pos S.card
  have hInv0 : G₀.leftOpts ⊆ S ∧ G₀.rightOpts ⊆ S :=
    hClosed G₀ (self_mem_subposFinset G₀)
  have hLoop : ∀ (W : ℕ) (G : AugGame),
      redWeight B G ≤ W →
      G.leftOpts ⊆ S → G.rightOpts ⊆ S →
      (∀ x ∈ G.leftOpts, IsSimplestForm U x) →
      (∀ y ∈ G.rightOpts, IsSimplestForm U y) →
      ∃ H : AugGame, IsSimplestForm U H ∧ MisereEquiv U G H ∧
        H.formalBirthday ≤ G.formalBirthday ∧
        (HasExpansion U G → HasExpansion U H) := by
    intro W
    induction W using Nat.strong_induction_on with
    | ind W ih =>
      intro G hW hLS hRS hSL hSR
      have step : ∀ (G' : AugGame),
          redWeight B G' < redWeight B G →
          MisereEquiv U G G' →
          G'.formalBirthday ≤ G.formalBirthday →
          (HasExpansion U G → HasExpansion U G') →
          G'.leftOpts ⊆ S → G'.rightOpts ⊆ S →
          (∀ x ∈ G'.leftOpts, IsSimplestForm U x) →
          (∀ y ∈ G'.rightOpts, IsSimplestForm U y) →
          ∃ H : AugGame, IsSimplestForm U H ∧ MisereEquiv U G H ∧
            H.formalBirthday ≤ G.formalBirthday ∧
            (HasExpansion U G → HasExpansion U H) := by
        intro G' hwtLt heq hb hexp hG'LS hG'RS hG'SL hG'SR
        obtain ⟨H, hHS, heqH, hbH, hexpH⟩ :=
          ih (redWeight B G') (by omega) G' (le_refl _) hG'LS hG'RS hG'SL hG'SR
        exact ⟨H, hHS, misereEquiv_trans heq heqH, le_trans hbH hb, fun hE ↦ hexpH (hexp hE)⟩
      -- Step 1: Bypass a U-reversible Left option if one exists.
      by_cases hRevL : ∃ x ∈ G.leftOpts, IsLeftReversible U G x
      · obtain ⟨x, hx, _, xR, hxR, hle⟩ := hRevL
        obtain ⟨heq, hb, hexp⟩ := bypass_left_step hx hxR hle
        set G' := mk ((G.leftOpts.erase x) ∪ xR.leftOpts) G.rightOpts
          (G.hasLeftTomb || decide xR.IsLeftEndLike) G.hasRightTomb
        have hxRLS : xR.leftOpts ⊆ S := (hClosed xR ((hClosed x (hLS hx)).2 hxR)).1
        refine step G' (redWeight_bypass_left_lt hx hxR hxRLS) heq hb hexp ?_
          (by rw [rightOpts_mk]; exact hRS) ?_ (by rw [rightOpts_mk]; exact hSR)
        · intro z hz
          rw [leftOpts_mk, Finset.mem_union, Finset.mem_erase] at hz
          exact hz.elim (fun h ↦ hLS h.2) (fun h ↦ hxRLS h)
        · intro z hz
          rw [leftOpts_mk, Finset.mem_union, Finset.mem_erase] at hz
          exact hz.elim (fun h ↦ hSL z h.2)
            (fun h ↦ ((hSL x hx).of_mem_right hxR).of_mem_left h)
      -- Step 2: Bypass a U-reversible Right option if one exists.
      · by_cases hRevR : ∃ y ∈ G.rightOpts, IsRightReversible U G y
        · obtain ⟨y, hy, _, yL, hyL, hle⟩ := hRevR
          obtain ⟨heq, hb, hexp⟩ := bypass_right_step hy hyL hle
          set G' := mk G.leftOpts ((G.rightOpts.erase y) ∪ yL.rightOpts)
            G.hasLeftTomb (G.hasRightTomb || decide yL.IsRightEndLike)
          have hyLRS : yL.rightOpts ⊆ S := (hClosed yL ((hClosed y (hRS hy)).1 hyL)).2
          refine step G' (redWeight_bypass_right_lt hy hyL hyLRS) heq hb hexp
            (by rw [leftOpts_mk]; exact hLS) ?_ (by rw [leftOpts_mk]; exact hSL) ?_
          · intro z hz
            rw [rightOpts_mk, Finset.mem_union, Finset.mem_erase] at hz
            exact hz.elim (fun h ↦ hRS h.2) (fun h ↦ hyLRS h)
          · intro z hz
            rw [rightOpts_mk, Finset.mem_union, Finset.mem_erase] at hz
            exact hz.elim (fun h ↦ hSR z h.2)
              (fun h ↦ ((hSR y hy).of_mem_left hyL).of_mem_right h)
        -- Step 3: Remove a U-dominated Left option if one exists.
        · by_cases hDomL : ∃ x ∈ G.leftOpts, IsLeftDominated U G x
          · obtain ⟨x, hx, _, x', hx', hne, hle⟩ := hDomL
            obtain ⟨heq, hb, hexp⟩ := dom_left_step hx hx' hne hle
            set G' := mk (G.leftOpts.erase x) G.rightOpts G.hasLeftTomb G.hasRightTomb
            have hErase : ∑ z ∈ G.leftOpts.erase x, (B ^ z.formalBirthday : ℕ) +
                B ^ x.formalBirthday = ∑ z ∈ G.leftOpts, (B ^ z.formalBirthday : ℕ) :=
              Finset.sum_erase_add _ _ hx
            have hpos : 0 < (B ^ x.formalBirthday : ℕ) := Nat.pow_pos hBpos
            have hwtLt : redWeight B G' < redWeight B G := by
              rw [redWeight_mk, redWeight]; omega
            exact step G' hwtLt heq hb hexp
              (fun z hz ↦ hLS (Finset.mem_of_mem_erase (by rwa [leftOpts_mk] at hz)))
              (by rw [rightOpts_mk]; exact hRS)
              (fun z hz ↦ hSL z (Finset.mem_of_mem_erase (by rwa [leftOpts_mk] at hz)))
              (by rw [rightOpts_mk]; exact hSR)
          -- Step 4: Remove a U-dominated Right option if one exists.
          · by_cases hDomR : ∃ y ∈ G.rightOpts, IsRightDominated U G y
            · obtain ⟨y, hy, _, y', hy', hne, hle⟩ := hDomR
              obtain ⟨heq, hb, hexp⟩ := dom_right_step hy hy' hne hle
              set G' := mk G.leftOpts (G.rightOpts.erase y) G.hasLeftTomb G.hasRightTomb
              have hErase : ∑ z ∈ G.rightOpts.erase y, (B ^ z.formalBirthday : ℕ) +
                  B ^ y.formalBirthday = ∑ z ∈ G.rightOpts, (B ^ z.formalBirthday : ℕ) :=
                Finset.sum_erase_add _ _ hy
              have hpos : 0 < (B ^ y.formalBirthday : ℕ) := Nat.pow_pos hBpos
              have hwtLt : redWeight B G' < redWeight B G := by
                rw [redWeight_mk, redWeight]; omega
              exact step G' hwtLt heq hb hexp
                (by rw [leftOpts_mk]; exact hLS)
                (fun z hz ↦ hRS (Finset.mem_of_mem_erase (by rwa [rightOpts_mk] at hz)))
                (by rw [leftOpts_mk]; exact hSL)
                (fun z hz ↦ hSR z (Finset.mem_of_mem_erase (by rwa [rightOpts_mk] at hz)))
            -- Step 5: Remove an unnecessary Left tombstone if present.
            · by_cases hTL : HasUnnecessaryLeftTomb U G
              · obtain ⟨heq, hb, hexp⟩ := tomb_left_step hTL
                set G' := mk G.leftOpts G.rightOpts false G.hasRightTomb
                have hwtLt : redWeight B G' < redWeight B G := by
                  rw [redWeight_mk, redWeight, hTL.1]; simp
                exact step G' hwtLt heq hb hexp
                  (by rw [leftOpts_mk]; exact hLS) (by rw [rightOpts_mk]; exact hRS)
                  (by rw [leftOpts_mk]; exact hSL) (by rw [rightOpts_mk]; exact hSR)
              -- Step 6: Remove an unnecessary Right tombstone if present.
              · by_cases hTR : HasUnnecessaryRightTomb U G
                · obtain ⟨heq, hb, hexp⟩ := tomb_right_step hTR
                  set G' := mk G.leftOpts G.rightOpts G.hasLeftTomb false
                  have hwtLt : redWeight B G' < redWeight B G := by
                    rw [redWeight_mk, redWeight, hTR.1]; simp
                  exact step G' hwtLt heq hb hexp
                    (by rw [leftOpts_mk]; exact hLS) (by rw [rightOpts_mk]; exact hRS)
                    (by rw [leftOpts_mk]; exact hSL) (by rw [rightOpts_mk]; exact hSR)
                -- Step 7: No root reductions remain, so G is in U-simplest form.
                · push Not at hRevL hRevR hDomL hDomR
                  refine ⟨G, ?_, misereEquiv_refl _ _, le_refl _, id⟩
                  rw [isSimplestForm_iff]
                  exact ⟨hRevL, hRevR, hDomL, hDomR, hTL, hTR, hSL, hSR⟩
  exact hLoop (redWeight B G₀) G₀ (le_refl _) hInv0.1 hInv0.2 hOptsL hOptsR

/-- **Existence of $\mathcal{U}$-Simplest Forms**: every augmented form `G` admits a
`U`-simplest form `H ≡[U] G` of formal birthday `≤ G.formalBirthday`, preserving
`HasExpansion U`. -/
theorem exists_isSimplestForm (U : MisereUniverse) (G : AugGame) :
    ∃ H : AugGame, IsSimplestForm U H ∧ MisereEquiv U G H ∧
      H.formalBirthday ≤ G.formalBirthday ∧
      (HasExpansion U G → HasExpansion U H) := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    -- Step 1: Replace every ordinary option by an equivalent U-simplest form.
    choose fL hfLS hfLeq hfLb hfLexp using fun (x : {x // x ∈ G.leftOpts}) ↦ ihL x.val x.property
    choose fR hfRS hfReq hfRb hfRexp using fun (y : {y // y ∈ G.rightOpts}) ↦ ihR y.val y.property
    let L' : Finset AugGame := G.leftOpts.attach.image fL
    let R' : Finset AugGame := G.rightOpts.attach.image fR
    let G₁ := mk L' R' G.hasLeftTomb G.hasRightTomb
    have heq₁ : MisereEquiv U G G₁ := by
      rw [← mk_eta G]
      refine misereEquiv_mk_congr ?_ ?_ ?_ ?_
      · intro x hx
        exact ⟨fL ⟨x, hx⟩, Finset.mem_image_of_mem fL (Finset.mem_attach _ ⟨x, hx⟩), hfLeq ⟨x, hx⟩⟩
      · intro x' hx'
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx'
        exact ⟨x.val, x.property, hfLeq x⟩
      · intro y hy
        exact ⟨fR ⟨y, hy⟩, Finset.mem_image_of_mem fR (Finset.mem_attach _ ⟨y, hy⟩), hfReq ⟨y, hy⟩⟩
      · intro y' hy'
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy'
        exact ⟨y.val, y.property, hfReq y⟩
    have hb₁ : G₁.formalBirthday ≤ G.formalBirthday := by
      refine formalBirthday_mk_le ?_ ?_ ?_
      · intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact lt_of_le_of_lt (hfLb x) (formalBirthday_lt_of_mem_left x.property)
      · intro z hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
        exact lt_of_le_of_lt (hfRb y) (formalBirthday_lt_of_mem_right y.property)
      · intro ht
        rw [← mk_eta G, formalBirthday_mk]
        exact le_max_of_le_right (by simp [ht])
    have hexp₁ : HasExpansion U G → HasExpansion U G₁ := by
      intro hExp
      rw [hasExpansion_iff]
      obtain ⟨G', hG'U, heq'⟩ := equiv_mem_of_hasExpansion hExp
      refine ⟨⟨G', hG'U, misereEquiv_trans (misereEquiv_symm heq₁) heq'⟩, ?_, ?_, ?_, ?_⟩
      · intro hEnd
        have hGEnd : G.IsLeftEndLike := by
          simp only [G₁, isLeftEndLike_mk] at hEnd
          rw [isLeftEndLike_iff_empty_or_tomb]
          rcases hEnd with h0 | ht
          · left
            ext x
            simp only [Finset.notMem_empty, iff_false]
            intro hx
            have : fL ⟨x, hx⟩ ∈ L' := Finset.mem_image_of_mem fL (Finset.mem_attach _ ⟨x, hx⟩)
            simp [h0] at this
          · exact Or.inr ht
        obtain ⟨E, hEU, hE0, hGE⟩ := (hasExpansion_iff.mp hExp).2.1 hGEnd
        exact ⟨E, hEU, hE0, misereLE_trans heq₁.2 hGE⟩
      · intro hEnd
        have hGEnd : G.IsRightEndLike := by
          simp only [G₁, isRightEndLike_mk] at hEnd
          rw [isRightEndLike_iff_empty_or_tomb]
          rcases hEnd with h0 | ht
          · left
            ext y
            simp only [Finset.notMem_empty, iff_false]
            intro hy
            have : fR ⟨y, hy⟩ ∈ R' := Finset.mem_image_of_mem fR (Finset.mem_attach _ ⟨y, hy⟩)
            simp [h0] at this
          · exact Or.inr ht
        obtain ⟨E, hEU, hE0, hEG⟩ := (hasExpansion_iff.mp hExp).2.2.1 hGEnd
        exact ⟨E, hEU, hE0, misereLE_trans hEG heq₁.1⟩
      · intro z hz
        simp only [G₁, leftOpts_mk] at hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        exact hfLexp x (hasExpansion_of_mem_left hExp x.property)
      · intro z hz
        simp only [G₁, rightOpts_mk] at hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
        exact hfRexp y (hasExpansion_of_mem_right hExp y.property)
    -- Step 2: Reduce at the root via `root_reduce_exists`.
    have hSL₁ : ∀ z ∈ G₁.leftOpts, IsSimplestForm U z := by
      intro z hz
      simp only [G₁, leftOpts_mk] at hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact hfLS x
    have hSR₁ : ∀ z ∈ G₁.rightOpts, IsSimplestForm U z := by
      intro z hz
      simp only [G₁, rightOpts_mk] at hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      exact hfRS y
    obtain ⟨H, hHS, heqH, hbH, hexpH⟩ := root_reduce_exists U G₁ hSL₁ hSR₁
    exact ⟨H, hHS, misereEquiv_trans heq₁ heqH, le_trans hbH hb₁, fun hE ↦ hexpH (hexp₁ hE)⟩

/-- The unique canonical `U`-simplest form of `G : AugGame`. -/
noncomputable def simplestForm (U : MisereUniverse) (G : AugGame) : AugGame :=
  (exists_isSimplestForm U G).choose

/-- `simplestForm U G` is in `U`-simplest form. -/
theorem simplestForm_isSimplestForm (U : MisereUniverse) (G : AugGame) :
    IsSimplestForm U (simplestForm U G) :=
  (exists_isSimplestForm U G).choose_spec.1

/-- Every augmented form `G` is equivalent modulo `U` to `simplestForm U G`. -/
theorem misereEquiv_simplestForm (U : MisereUniverse) (G : AugGame) :
    MisereEquiv U G (simplestForm U G) :=
  (exists_isSimplestForm U G).choose_spec.2.1

/-- The formal birthday of `simplestForm U G` is at most that of `G`. -/
theorem formalBirthday_simplestForm_le (U : MisereUniverse) (G : AugGame) :
    (simplestForm U G).formalBirthday ≤ G.formalBirthday :=
  (exists_isSimplestForm U G).choose_spec.2.2.1

/-- If $G \in \hat{\mathcal{U}}$, then its `U`-simplest form also belongs to
$\hat{\mathcal{U}}$. -/
theorem simplestForm_hasExpansion_of_hasExpansion {U : MisereUniverse} {G : AugGame}
    (hG : HasExpansion U G) : HasExpansion U (simplestForm U G) :=
  (exists_isSimplestForm U G).choose_spec.2.2.2 hG

/-- For every `G ∈ U`, the `U`-simplest form of `G` belongs to $\hat{\mathcal{U}}$. -/
theorem simplestForm_hasExpansion {U : MisereUniverse} {G : AugGame} (hG : G ∈ U) :
    HasExpansion U (simplestForm U G) :=
  simplestForm_hasExpansion_of_hasExpansion (hasExpansion_of_mem hG)

/-- A `U`-simplest form equals its own canonical `U`-simplest form. -/
@[simp] theorem simplestForm_eq_self {U : MisereUniverse} {G : AugGame}
    (hG : IsSimplestForm U G) : simplestForm U G = G :=
  (simplestForm_isSimplestForm U G).eq_of_misereEquiv hG
    (misereEquiv_symm (misereEquiv_simplestForm U G))

/-- The canonical `U`-simplest form of `0` is `0`. -/
theorem simplestForm_zero (U : MisereUniverse) : simplestForm U 0 = 0 :=
  simplestForm_eq_self (isSimplestForm_zero U)

/-- Two augmented forms are equivalent modulo `U` iff their `U`-simplest forms are equal. -/
theorem simplestForm_eq_iff {U : MisereUniverse} {G H : AugGame} :
    simplestForm U G = simplestForm U H ↔ MisereEquiv U G H := by
  constructor
  · intro h
    exact misereEquiv_trans (misereEquiv_simplestForm U G)
      (h ▸ misereEquiv_symm (misereEquiv_simplestForm U H))
  · intro heq
    exact (simplestForm_isSimplestForm U G).eq_of_misereEquiv (simplestForm_isSimplestForm U H)
      (misereEquiv_trans (misereEquiv_symm (misereEquiv_simplestForm U G))
        (misereEquiv_trans heq (misereEquiv_simplestForm U H)))

/-- Conjugation commutes with taking the canonical `U`-simplest form. -/
@[simp] theorem simplestForm_conj (U : MisereUniverse) (G : AugGame) :
    simplestForm U (AugGame.conj G) = AugGame.conj (simplestForm U G) := by
  apply (simplestForm_isSimplestForm U (AugGame.conj G)).eq_of_misereEquiv
    (simplestForm_isSimplestForm U G).conj
  exact misereEquiv_trans
    (misereEquiv_symm (misereEquiv_simplestForm U (AugGame.conj G)))
    ((misereEquiv_conj_iff U.conjClosed).mpr (misereEquiv_simplestForm U G))

end AugGame

end SetTheory
