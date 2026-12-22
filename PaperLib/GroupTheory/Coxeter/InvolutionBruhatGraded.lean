/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.InvolutionBruhat

import Mathlib.Tactic.FinCases
import PaperLib.GroupTheory.Coxeter.InvolutionBruhatDescent
import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Grading of Involution and Fixed-Point-Free Involution Bruhat Posets

Establishes `GradeMinOrder ℕ` on `Equiv.Perm.InvolutionBruhat n` and
`Equiv.Perm.FPFInvolutionBruhat n`, and `OrderBot` on `Equiv.Perm.FPFInvolutionBruhat n`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Equiv.Perm.InvolutionBruhat.instGradeMinOrder`: `ℕ`-graded poset structure on
  `Equiv.Perm.InvolutionBruhat n` graded by `ellHat`.
* `PaperLib.Equiv.Perm.FPFInvolutionBruhat.fpfBot`: minimum element `(0 1)(2 3)...(2n-2 2n-1)`
  of `Equiv.Perm.FPFInvolutionBruhat n`.
* `PaperLib.Equiv.Perm.FPFInvolutionBruhat.instOrderBot`: `OrderBot` instance on
  `Equiv.Perm.FPFInvolutionBruhat n`.
* `PaperLib.Equiv.Perm.FPFInvolutionBruhat.instGradeMinOrder`: `ℕ`-graded poset structure on
  `Equiv.Perm.FPFInvolutionBruhat n` graded by `ellHatFPF`.

## Main results

* `PaperLib.Equiv.Perm.InvolutionBruhat.exists_step_of_lt`,
  `PaperLib.Equiv.Perm.InvolutionBruhat.grade_eq_ellHat`: Incitti's covering-step and grading
  theorem for `Equiv.Perm.InvolutionBruhat n`.
* `PaperLib.Equiv.Perm.FPFInvolutionBruhat.fpfBot_val_apply`,
  `PaperLib.Equiv.Perm.FPFInvolutionBruhat.fpfBot_le`,
  `PaperLib.Equiv.Perm.FPFInvolutionBruhat.bot_eq_fpfBot`,
  `PaperLib.Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_fpfBot`: evaluation, Bruhat minimality, and
  zero rank of `fpfBot`.
* `PaperLib.Equiv.Perm.FPFInvolutionBruhat.exists_noncomm_rightDescent`,
  `PaperLib.Equiv.Perm.FPFInvolutionBruhat.exists_step_of_lt`,
  `PaperLib.Equiv.Perm.FPFInvolutionBruhat.grade_eq_ellHatFPF`: non-commuting right descent and
  Deodhar–Srinivasan covering-step and grading theorem for `Equiv.Perm.FPFInvolutionBruhat n`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, 2005, ISBN 978-3-540-44238-7.
* F. Incitti, *The Bruhat Order on the Involutions of the Symmetric Group*, J. Algebraic Combin.
  20 (2004), 243–261, doi:10.1023/b:jaco.0000048514.62391.f4.
* E. M. Rains and M. J. Vazirani, *Deformations of permutation representations of Coxeter groups*,
  J. Algebraic Combin. 37 (2013), 455–502, doi:10.1007/s10801-012-0371-3.
* Michael Coopman, Zachary Hamaker, *Involutions under Bruhat order and labeled Motzkin paths*,
  arXiv:2106.06021 (2021) (source licensed under CC BY 4.0).

## Tags

Coxeter group, Bruhat order, involution, fixed-point-free involution, graded poset
-/

public section

open Equiv Equiv.Perm TauCeti TauCeti.BraidGroup

namespace PaperLib.Equiv.Perm

private theorem transposition_apply_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    transposition i (transposition i x) = x := by
  rw [← mul_apply, transposition_mul_self, one_apply]

private theorem involutive_conj_transposition {n : ℕ} {w : Perm (Fin n)}
    (hw : Function.Involutive w) (i : Fin (n - 1)) :
    Function.Involutive (transposition i * w * transposition i) := fun x ↦ by
  simp only [mul_apply, transposition_apply_apply]
  rw [hw (transposition i x), transposition_apply_apply]

private theorem ne_comm_conj_of_ne {n : ℕ} {w : Perm (Fin n)} {i : Fin (n - 1)}
    (h : transposition i * w ≠ w * transposition i) :
    transposition i * (transposition i * w * transposition i) ≠
      (transposition i * w * transposition i) * transposition i := fun heq ↦ h <| by
  have h1 : transposition i * (transposition i * w * transposition i) = w * transposition i := by
    simp only [← mul_assoc, transposition_mul_self, one_mul]
  have h2 : transposition i * w * transposition i * transposition i = transposition i * w := by
    rw [mul_assoc, transposition_mul_self, mul_one]
  rw [h1, h2] at heq; exact heq.symm

namespace InvolutionBruhat

/-- Incitti's covering-step property for `InvolutionBruhat n`: every strict relation `σ < τ`
admits an intermediate involution `ρ` covering `σ` in `ellHat`-rank (`ρ.ellHat = σ.ellHat + 1`)
and satisfying `σ < ρ ≤ τ`. -/
theorem exists_step_of_lt {n : ℕ} {σ τ : InvolutionBruhat n} (h : σ < τ) :
    σ.ellHat < τ.ellHat ∧
      ∃ ρ : InvolutionBruhat n, σ < ρ ∧ ρ ≤ τ ∧ ρ.ellHat = σ.ellHat + 1 := by
  -- Step 1: Induct strongly on the Coxeter length of `τ`.
  suffices H : ∀ k : ℕ, ∀ σ τ : InvolutionBruhat n,
      (permCoxeterSystem n).length τ.val ≤ k → σ < τ →
      σ.ellHat < τ.ellHat ∧
        ∃ ρ : InvolutionBruhat n, σ < ρ ∧ ρ ≤ τ ∧ ρ.ellHat = σ.ellHat + 1 from
    H ((permCoxeterSystem n).length τ.val) σ τ le_rfl h
  intro k; induction k with
  | zero =>
    intro σ τ hlen hlt
    have h1 : τ.val = 1 :=
      (permCoxeterSystem n).length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    rw [Equiv.Perm.InvolutionBruhat.lt_iff, h1, CoxeterSystem.bruhatLE_one_iff] at hlt
    exact absurd hlt.1 hlt.2
  | succ k ih =>
    intro σ τ hlen hlt
    have hτne : τ.val ≠ 1 := fun h1 ↦ by
      rw [Equiv.Perm.InvolutionBruhat.lt_iff, h1, CoxeterSystem.bruhatLE_one_iff] at hlt
      exact hlt.2 hlt.1
    obtain ⟨i, hτdesc⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hτne
    let τ' := Equiv.Perm.InvolutionBruhat.reflStep τ i
    have hτ'len : (permCoxeterSystem n).length τ'.val ≤ k := by
      have := Equiv.Perm.InvolutionBruhat.reflStep_length_lt hτdesc
      dsimp only [τ']; omega
    have hτ'lt : τ' < τ := Equiv.Perm.InvolutionBruhat.reflStep_lt hτdesc
    have hτ'hat : τ'.ellHat + 1 = τ.ellHat :=
      Equiv.Perm.InvolutionBruhat.reflStep_ellHat_add_one hτdesc
    -- Step 2: Split on whether `i` is a right descent or right ascent of `σ`.
    by_cases hσdesc : (permCoxeterSystem n).IsRightDescent σ.val i
    · let σ' := Equiv.Perm.InvolutionBruhat.reflStep σ i
      have hσ'hat : σ'.ellHat + 1 = σ.ellHat :=
        Equiv.Perm.InvolutionBruhat.reflStep_ellHat_add_one hσdesc
      obtain ⟨_, ρ', hσ'ρ', hρ'τ', hρ'hat⟩ :=
        ih σ' τ' hτ'len (Equiv.Perm.InvolutionBruhat.reflStep_lt_reflStep hlt hσdesc hτdesc)
      refine ⟨by omega, ?_⟩
      -- Step 2a: If `i` is a right descent of `ρ'`, then `σ = ρ' < τ'` and IH on `(σ, τ')` applies.
      by_cases hρ'desc : (permCoxeterSystem n).IsRightDescent ρ'.val i
      · have hσleρ' : σ ≤ ρ' := by
          have hle' := (Equiv.Perm.InvolutionBruhat.le_iff σ' ρ').mp hσ'ρ'.le
          by_cases hcσ : transposition i * σ.val = σ.val * transposition i
          · rw [Equiv.Perm.InvolutionBruhat.reflStep_val_of_comm σ i hcσ] at hle'
            rw [Equiv.Perm.InvolutionBruhat.le_iff]
            simpa [permCoxeterSystem_simple, mul_transposition_mul_self] using
              hle'.mul_simple_of_isRightDescent i hρ'desc
          · rw [Equiv.Perm.InvolutionBruhat.reflStep_val_of_ne σ i hcσ] at hle'
            exact Equiv.Perm.InvolutionBruhat.le_of_conj_le_of_isRightDescent hρ'desc hle'
        have hσeqρ' : σ = ρ' := by
          by_contra hne
          have hρ'len : (permCoxeterSystem n).length ρ'.val ≤ k :=
            ((Equiv.Perm.InvolutionBruhat.le_iff ρ' τ').mp hρ'τ').length_le.trans hτ'len
          have := (ih σ ρ' hρ'len (lt_of_le_of_ne hσleρ' hne)).1; omega
        have hστ' : σ < τ' := lt_of_le_of_ne (hσeqρ' ▸ hρ'τ')
          fun heq ↦ absurd hσdesc
            (heq ▸ Equiv.Perm.InvolutionBruhat.not_isRightDescent_reflStep hτdesc)
        obtain ⟨_, ρ, hσρ, hρτ', hρhat⟩ := ih σ τ' hτ'len hστ'
        exact ⟨ρ, hσρ, hρτ'.trans hτ'lt.le, hρhat⟩
      -- Step 2b: If `i` is a right ascent of `ρ'`, lift `ρ := reflStep ρ' i`.
      · let ρ := Equiv.Perm.InvolutionBruhat.reflStep ρ' i
        have hρdesc := Equiv.Perm.InvolutionBruhat.isRightDescent_reflStep_of_not hρ'desc
        have hstep_ρ : Equiv.Perm.InvolutionBruhat.reflStep ρ i = ρ' :=
          Equiv.Perm.InvolutionBruhat.reflStep_invol ρ' i
        have hρhat : ρ.ellHat = σ.ellHat + 1 := by
          have := Equiv.Perm.InvolutionBruhat.reflStep_ellHat_add_one hρdesc
          rw [hstep_ρ] at this; dsimp only [ρ] at this ⊢; omega
        have hσleρ := Equiv.Perm.InvolutionBruhat.le_of_reflStep_le (u := σ) hρdesc
          (by rw [hstep_ρ]; exact hσ'ρ'.le)
        exact ⟨ρ, lt_of_le_of_ne hσleρ (fun heq ↦ by rw [heq] at hρhat; omega),
          Equiv.Perm.InvolutionBruhat.le_of_reflStep_le (u := ρ) hτdesc
            (by rw [hstep_ρ]; exact hρ'τ'), hρhat⟩
    · -- Step 3: When `i` is a right ascent of `σ`, subword lifting gives `σ ≤ τ'`.
      have hστ' := Equiv.Perm.InvolutionBruhat.le_reflStep_of_not_isRightDescent
        hlt.le hσdesc hτdesc
      rcases eq_or_lt_of_le hστ' with rfl | hlt'
      · exact ⟨by dsimp only [τ'] at hτ'hat; omega, τ, hlt, le_rfl, hτ'hat.symm⟩
      · obtain ⟨hσlt', ρ, hσρ, hρτ', hρhat⟩ := ih σ τ' hτ'len hlt'
        exact ⟨by omega, ρ, hσρ, hρτ'.trans hτ'lt.le, hρhat⟩

/-- `InvolutionBruhat n` is an `ℕ`-graded poset with minimum element graded by `ellHat`. -/
noncomputable instance instGradeMinOrder (n : ℕ) : GradeMinOrder ℕ (InvolutionBruhat n) where
  grade := Equiv.Perm.InvolutionBruhat.ellHat
  grade_strictMono _ _ h := (exists_step_of_lt h).1
  covBy_grade _ _ h := by
    rw [Nat.covBy_iff_add_one_eq]
    obtain ⟨_, ρ, hσρ, hρτ, hρhat⟩ := exists_step_of_lt h.lt
    rcases eq_or_lt_of_le hρτ with rfl | hlt
    · exact hρhat.symm
    · exact absurd hlt (fun h1 ↦ h.2 hσρ h1)
  isMin_grade σ h := by
    rw [h.eq_bot, Equiv.Perm.InvolutionBruhat.bot_eq_one,
      Equiv.Perm.InvolutionBruhat.ellHat_one]
    exact isMin_bot

@[simp]
theorem grade_eq_ellHat {n : ℕ} (σ : InvolutionBruhat n) : grade ℕ σ = σ.ellHat := rfl

end InvolutionBruhat

namespace FPFInvolutionBruhat

private def fpfBotFun (n : ℕ) (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩

private theorem involutive_fpfBotFun (n : ℕ) : Function.Involutive (fpfBotFun n) := fun x ↦ by
  have := x.isLt; ext; simp only [fpfBotFun]; split_ifs <;> omega

private theorem fpfBotFun_ne (n : ℕ) (x : Fin (2 * n)) : fpfBotFun n x ≠ x := fun h ↦ by
  have := x.isLt; have := congrArg Fin.val h; simp only [fpfBotFun] at this
  split_ifs at this <;> omega

/-- The minimum element `(0 1)(2 3)...(2n-2 2n-1)` of `FPFInvolutionBruhat n`. -/
def fpfBot (n : ℕ) : FPFInvolutionBruhat n where
  val := (involutive_fpfBotFun n).toPerm (fpfBotFun n)
  isPerfectMatching := isPerfectMatching_iff.mpr
    ⟨fun x ↦ by simp only [Function.Involutive.coe_toPerm]; exact involutive_fpfBotFun n x,
      fun x ↦ by simp only [Function.Involutive.coe_toPerm]; exact fpfBotFun_ne n x⟩

@[simp]
theorem fpfBot_val_apply {n : ℕ} (x : Fin (2 * n)) :
    (fpfBot n).val x =
      ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
        have := x.isLt; split_ifs <;> omega⟩ := by
  change ((involutive_fpfBotFun n).toPerm (fpfBotFun n)) x = _
  rw [Function.Involutive.coe_toPerm]; rfl

private theorem val_fpfBot_apply {n : ℕ} (x : Fin (2 * n)) :
    ((fpfBot n).val x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
  rw [fpfBot_val_apply]

private def rank {m : ℕ} (w : Perm (Fin m)) (a b : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ b ≤ w i).card

private def rankLt {m : ℕ} (w : Perm (Fin m)) (a b : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ i < a ∧ b ≤ w i).card

private theorem card_filter_eq_ite {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x ↦ x = a ∧ P x).card = if P a then 1 else 0 := by
  by_cases h : P a
  · have heq : (Finset.univ.filter fun x ↦ x = a ∧ P x) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.left, fun hx ↦ ⟨hx, hx ▸ h⟩⟩
    simp [heq, h]
  · have hemp : (Finset.univ.filter fun x ↦ x = a ∧ P x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, hp⟩ ↦ h (hx ▸ hp)
    simp [hemp, h]

private theorem card_filter_le_add_one {m : ℕ} (a : Fin m) :
    (Finset.univ.filter fun i : Fin m ↦ i ≤ a).card = a.val + 1 := by
  have h : (Finset.univ.filter fun i : Fin m ↦ i ≤ a) =
      Finset.univ.filter fun i : Fin m ↦ i.val < a.val + 1 := by
    ext i; simp only [Fin.le_def, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  rw [h, Fin.card_filter_val_lt, Nat.min_eq_right a.isLt]

private theorem rank_add_card_lt_eq {m : ℕ} (w : Perm (Fin m)) (a b : Fin m) :
    rank w a b + (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i < b).card = a.val + 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i : Fin m ↦ i ≤ a)
    (p := fun i ↦ b ≤ w i)
  simp only [Finset.filter_filter, not_le] at h; rwa [card_filter_le_add_one] at h

private theorem card_le_sub_le_rank {m : ℕ} (w : Perm (Fin m)) (a b : Fin m) :
    (a.val + 1) - b.val ≤ rank w a b := by
  have hlt : (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i < b).card ≤ b.val := by
    rw [← Finset.card_image_of_injective _ w.injective]
    refine (Finset.card_le_card fun j hj ↦ ?_).trans
      (by rw [Fin.card_filter_val_lt, Nat.min_eq_right b.isLt.le])
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hsum := rank_add_card_lt_eq w a b; omega

/-- Every FPF involution lies above `fpfBot n` in strong Bruhat order. -/
theorem fpfBot_le {n : ℕ} (τ : FPFInvolutionBruhat n) : fpfBot n ≤ τ := by
  rw [Equiv.Perm.FPFInvolutionBruhat.le_iff, bruhatLE_permCoxeterSystem_iff_rank_le]; intro a b
  change rank (fpfBot n).val a b ≤ rank τ.val a b
  by_cases hbig : a.val + 2 ≤ b.val
  · have hemp : (Finset.univ.filter fun i : Fin (2 * n) ↦ i ≤ a ∧ b ≤ (fpfBot n).val i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ⟨hia, hbi⟩ ↦ by
        rw [Fin.le_def] at hia hbi; rw [val_fpfBot_apply] at hbi; split_ifs at hbi <;> omega
    simp only [rank, hemp, Finset.card_empty, Nat.zero_le]
  · by_cases hspec : Even a.val ∧ b.val = a.val + 1
    · have hle1 : rank (fpfBot n).val a b ≤ 1 := by
        have hsub : (Finset.univ.filter fun i : Fin (2 * n) ↦
            i ≤ a ∧ b ≤ (fpfBot n).val i) ⊆ {a} := fun i hi ↦ by
          obtain ⟨hia, hbi⟩ := (Finset.mem_filter.mp hi).2
          rw [Fin.le_def] at hia hbi; rw [val_fpfBot_apply] at hbi
          rw [Finset.mem_singleton, Fin.ext_iff]; obtain ⟨k, hk⟩ := hspec.1
          split_ifs at hbi <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hpos : 0 < rank τ.val a b := by
        by_contra h0
        have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
        have heven := τ.isPerfectMatching.even_card_of_mapsTo
          (S := Finset.univ.filter fun i : Fin (2 * n) ↦ i ≤ a) fun x hx ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have hmem : x ∈ Finset.univ.filter fun i : Fin (2 * n) ↦ i ≤ a ∧ b ≤ τ.val i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2,
              Fin.le_def.mpr (by have : a.val < (τ.val x).val := not_le.mp hnot; omega)⟩
          simp [hemp] at hmem
        rw [card_filter_le_add_one] at heven; obtain ⟨k, hk⟩ := hspec.1
        obtain ⟨m, hm⟩ := heven; omega
      omega
    · have hsub : (Finset.univ.filter fun j : Fin (2 * n) ↦ j.val < b.val).image
          (fpfBot n).val ⊆ Finset.univ.filter fun i : Fin (2 * n) ↦
            i ≤ a ∧ (fpfBot n).val i < b := by
        intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hjb : j.val < b.val := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by
          rw [(fpfBot n).involutive j]; exact hjb⟩
        rw [Fin.le_def, val_fpfBot_apply]; split_ifs
        · by_contra hgt; exact hspec ⟨⟨j.val / 2, by omega⟩, by omega⟩
        · omega
      have hb_le : b.val ≤ (Finset.univ.filter fun i : Fin (2 * n) ↦
          i ≤ a ∧ (fpfBot n).val i < b).card := by
        calc b.val = (Finset.univ.filter fun j : Fin (2 * n) ↦ j.val < b.val).card := by
              rw [Fin.card_filter_val_lt, Nat.min_eq_right b.isLt.le]
          _ = ((Finset.univ.filter fun j : Fin (2 * n) ↦ j.val < b.val).image
                (fpfBot n).val).card :=
              (Finset.card_image_of_injective _ (fpfBot n).val.injective).symm
          _ ≤ _ := Finset.card_le_card hsub
      have h1 := rank_add_card_lt_eq (fpfBot n).val a b
      have h2 := card_le_sub_le_rank τ.val a b; omega

/-- `FPFInvolutionBruhat n` is a bounded-below poset with minimum element `fpfBot n`. -/
noncomputable instance instOrderBot (n : ℕ) : OrderBot (FPFInvolutionBruhat n) where
  bot := fpfBot n
  bot_le := fpfBot_le

/-- Characterization of the bottom element `⊥` of `FPFInvolutionBruhat n` as `fpfBot n`. -/
@[simp]
theorem bot_eq_fpfBot (n : ℕ) : (⊥ : FPFInvolutionBruhat n) = fpfBot n := rfl

/-- The minimum FPF involution `fpfBot n` has FPF rank `0`. -/
@[simp]
theorem ellHatFPF_fpfBot (n : ℕ) : (fpfBot n).ellHatFPF = 0 := by
  have h2 := two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching (fpfBot n).isPerfectMatching
  rw [← Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_def,
    permCoxeterSystem_length_eq_card_inversion] at h2
  have hinv : (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
      p.1 < p.2 ∧ (fpfBot n).val p.2 < (fpfBot n).val p.1) =
      Finset.univ.image fun m : Fin n ↦
        ((⟨2 * m.val, by omega⟩ : Fin (2 * n)), (⟨2 * m.val + 1, by omega⟩ : Fin (2 * n))) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
      Fin.ext_iff, Fin.lt_def, val_fpfBot_apply]
    constructor
    · rintro ⟨hpq, hfpq⟩; split_ifs at hfpq; all_goals try omega
      refine ⟨⟨p.val / 2, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega
    · rintro ⟨m, hp, hq⟩
      have hm1 : p.val % 2 = 0 := by omega
      have hm2 : q.val % 2 ≠ 0 := by omega
      simp only [hm1, ↓reduceIte, hm2]; omega
  have hinj : Function.Injective fun m : Fin n ↦
      ((⟨2 * m.val, by omega⟩ : Fin (2 * n)), (⟨2 * m.val + 1, by omega⟩ : Fin (2 * n))) :=
    fun m₁ m₂ h ↦ Fin.ext <| by
      have := congrArg (fun p : Fin (2 * n) × Fin (2 * n) ↦ p.1.val) h; dsimp only at this; omega
  rw [hinv, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- Every non-minimum FPF involution `τ ≠ fpfBot n` admits a right descent `i` whose simple
reflection `s_i` does not commute with `τ`. -/
theorem exists_noncomm_rightDescent {n : ℕ} {τ : FPFInvolutionBruhat n} (hτ : τ ≠ fpfBot n) :
    ∃ i : Fin (2 * n - 1),
      (permCoxeterSystem (2 * n)).IsRightDescent τ.val i ∧
        transposition i * τ.val ≠ τ.val * transposition i := by
  have hblock : ∀ k (hk : k ≤ n),
      (∀ r (_ : r < k),
        τ.val ⟨2 * r, by have := hk; omega⟩ = ⟨2 * r + 1, by have := hk; omega⟩) →
      ∀ y : Fin (2 * n), y.val < 2 * k →
        (τ.val y).val = if y.val % 2 = 0 then y.val + 1 else y.val - 1 := by
    intro k hk hpair y hy; let r := y.val / 2; have hr : r < k := by omega
    have hpr := hpair r hr
    split_ifs with hyv
    · have h := congrArg Fin.val ((congrArg τ.val (Fin.ext (by omega : y.val = 2 * r))).trans hpr)
      dsimp only at h; omega
    · have h : (τ.val y).val = 2 * r := by
        rw [show y = ⟨2 * r + 1, by omega⟩ from Fin.ext (by dsimp only; omega), ← hpr,
          τ.involutive]
      omega
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < n, τ.val ⟨2 * m, by omega⟩ ≠ ⟨2 * m + 1, by omega⟩
  have hex : ∃ m, P m := by
    by_contra hall; push Not at hall; apply hτ; ext x; rw [val_fpfBot_apply]
    exact hblock n le_rfl (fun r hr ↦ by by_contra hno; exact hall r ⟨hr, hno⟩) x x.isLt
  classical
  let m := Nat.find hex; obtain ⟨hm, hm_ne⟩ := Nat.find_spec hex
  have hlt_lt : ∀ y : Fin (2 * n), y.val < 2 * m → (τ.val y).val < 2 * m := fun y hy ↦ by
    have h := hblock m hm.le
      (fun r hr ↦ by by_contra hno; exact Nat.find_min hex hr ⟨hr.trans hm, hno⟩) y hy
    split_ifs at h <;> omega
  let v := τ.val ⟨2 * m, by omega⟩
  have hv_ge : 2 * m ≤ v.val := by
    by_contra hlt; have hv_lt := hlt_lt v (not_le.mp hlt)
    rw [τ.involutive] at hv_lt; dsimp only at hv_lt; omega
  have hv_ne0 : v.val ≠ 2 * m := fun h ↦ τ.isPerfectMatching.apply_ne ⟨2 * m, by omega⟩ (Fin.ext h)
  have hv_ne1 : v.val ≠ 2 * m + 1 := fun h ↦ hm_ne (Fin.ext h)
  let i : Fin (2 * n - 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
  have hsucc : strandSucc i = v := Fin.ext (by simp only [val_strandSucc, i]; omega)
  have hτsucc : τ.val (strandSucc i) = ⟨2 * m, by omega⟩ := by rw [hsucc]; exact τ.involutive _
  have hτstrand_ge : 2 * m ≤ (τ.val (strand i)).val := by
    by_contra hlt; have hinv_lt := hlt_lt (τ.val (strand i)) (not_le.mp hlt)
    rw [τ.involutive, val_strand] at hinv_lt; simp only [i] at hinv_lt; omega
  have hτstrand_ne : τ.val (strand i) ≠ ⟨2 * m, by omega⟩ := fun heq ↦
    strand_ne_strandSucc i (τ.val.injective (heq.trans hτsucc.symm))
  have hdesc : (permCoxeterSystem (2 * n)).IsRightDescent τ.val i := by
    rw [isRightDescent_permCoxeterSystem_iff, hτsucc, Fin.lt_def]
    have := Fin.ext_iff.not.mp hτstrand_ne; dsimp only at this ⊢; omega
  refine ⟨i, hdesc, fun hcomm ↦ ?_⟩
  rw [transposition_mul_eq_mul_transposition_iff_of_involutive τ.involutive hdesc] at hcomm
  have := congrArg Fin.val hcomm.2; rw [hτsucc, val_strand] at this; simp only [i] at this; omega

private def conjTransposition {n : ℕ} (τ : FPFInvolutionBruhat n) (i : Fin (2 * n - 1)) :
    FPFInvolutionBruhat n where
  val := transposition i * τ.val * transposition i
  isPerfectMatching := isPerfectMatching_iff.mpr
    ⟨fun x ↦ by simpa [mul_apply] using involutive_conj_transposition τ.involutive i x,
      fun x hfix ↦ by
        have h := congrArg (transposition i) hfix
        simp only [mul_apply, transposition_apply_apply] at h
        exact τ.isPerfectMatching.apply_ne (transposition i x) h⟩

@[simp]
private theorem conjTransposition_val {n : ℕ} (τ : FPFInvolutionBruhat n) (i : Fin (2 * n - 1)) :
    (conjTransposition τ i).val = transposition i * τ.val * transposition i := rfl

private theorem conjTransposition_ellHatFPF_add_one {n : ℕ} {τ : FPFInvolutionBruhat n}
    {i : Fin (2 * n - 1)} (hdesc : (permCoxeterSystem (2 * n)).IsRightDescent τ.val i)
    (hnc : transposition i * τ.val ≠ τ.val * transposition i) :
    (conjTransposition τ i).ellHatFPF + 1 = τ.ellHatFPF := by
  have h := ellHat_conj_transposition_of_ne τ.involutive hdesc hnc
  have h1 := two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching τ.isPerfectMatching
  have h2 := two_mul_ellHatFPF_add_eq_length_of_isPerfectMatching
    (conjTransposition τ i).isPerfectMatching
  have h3 := two_mul_ellHat_eq_length_add_cycCount τ.involutive
  have h4 := two_mul_ellHat_eq_length_add_cycCount (conjTransposition τ i).involutive
  rw [cycCount_eq_of_isPerfectMatching τ.isPerfectMatching] at h3
  rw [cycCount_eq_of_isPerfectMatching (conjTransposition τ i).isPerfectMatching] at h4
  rw [conjTransposition_val] at h2 h4
  rw [Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_def, conjTransposition_val,
    Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_def]
  omega

private theorem conjTransposition_toInvolutionBruhat {n : ℕ} {τ : FPFInvolutionBruhat n}
    {i : Fin (2 * n - 1)} (hnc : transposition i * τ.val ≠ τ.val * transposition i) :
    Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n (conjTransposition τ i) =
      Equiv.Perm.InvolutionBruhat.reflStep
        (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n τ) i := by
  ext x; rw [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val, conjTransposition_val,
    Equiv.Perm.InvolutionBruhat.reflStep_val_of_ne _ i
      (by rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val]),
    Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val]

private theorem transposition_le_iff_of_ne {n : ℕ} {i : Fin (n - 1)} {a x : Fin n}
    (ha : a ≠ strand i) : transposition i x ≤ a ↔ x ≤ a := by
  have ha' : a.val ≠ i.val := fun h ↦ ha (Fin.ext (by simpa [val_strand] using h))
  rw [Fin.le_def, Fin.le_def, val_transposition_apply]; split_ifs <;> omega

private theorem le_transposition_iff_of_ne {n : ℕ} {i : Fin (n - 1)} {b y : Fin n}
    (hb : b ≠ strandSucc i) : b ≤ transposition i y ↔ b ≤ y := by
  have hb' : b.val ≠ i.val + 1 := fun h ↦ hb (Fin.ext (by simpa [val_strandSucc] using h))
  rw [Fin.le_def, Fin.le_def, val_transposition_apply]; split_ifs <;> omega

private theorem rank_conj_eq_of_ne {n : ℕ} (w : Perm (Fin n)) {i : Fin (n - 1)} {a b : Fin n}
    (ha : a ≠ strand i) (hb : b ≠ strandSucc i) :
    rank (transposition i * w * transposition i) a b = rank w a b := by
  refine Finset.card_bij (fun x _ ↦ transposition i x) ?_
    (fun _ _ _ _ h ↦ (transposition i).injective h) ?_
  · intro x hx; obtain ⟨hxa, hbx⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (transposition_le_iff_of_ne ha).mpr hxa, ?_⟩
    simpa [mul_apply, le_transposition_iff_of_ne hb] using hbx
  · intro y hy; obtain ⟨hya, hby⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨transposition i y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (transposition_le_iff_of_ne ha).mpr hya, ?_⟩, transposition_apply_apply i y⟩
    simpa [mul_apply, transposition_apply_apply, le_transposition_iff_of_ne hb] using hby

private theorem rank_involutive_symm {m : ℕ} {w : Perm (Fin m)} (hw : Function.Involutive w)
    {a b : Fin m} (ha : a.val + 1 < m) (hb : 0 < b.val) :
    rank w a b + b.val = rank w ⟨b.val - 1, by omega⟩ ⟨a.val + 1, ha⟩ + (a.val + 1) := by
  let a' : Fin m := ⟨a.val + 1, ha⟩; let b' : Fin m := ⟨b.val - 1, by omega⟩
  have h1 : rank w a b + (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i ≤ b').card =
      a.val + 1 := by
    have heq : (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i < b) =
        Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i ≤ b' := Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, b']; omega
    rw [← heq]; exact rank_add_card_lt_eq w a b
  have h2 : (Finset.univ.filter fun i : Fin m ↦ i ≤ a ∧ w i ≤ b').card =
      (Finset.univ.filter fun j : Fin m ↦ j ≤ b' ∧ w j ≤ a).card := by
    refine Finset.card_bij (fun i _ ↦ w i) ?_ (fun _ _ _ _ h ↦ hw.injective h) ?_
    · intro i hi; obtain ⟨_, hwi⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi, by rwa [hw i]⟩
    · intro j hj; obtain ⟨_, hwj⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨w j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj, by rwa [hw j]⟩, hw j⟩
  have h3 : rank w b' a' + (Finset.univ.filter fun j : Fin m ↦ j ≤ b' ∧ w j ≤ a).card = b.val := by
    have heq : (Finset.univ.filter fun j : Fin m ↦ j ≤ b' ∧ w j < a') =
        Finset.univ.filter fun j : Fin m ↦ j ≤ b' ∧ w j ≤ a := Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, a']; omega
    have hsum := rank_add_card_lt_eq w b' a'; rw [heq] at hsum
    have : b'.val + 1 = b.val := by simp [b']; omega
    change rank w b' a' + _ = b'.val + 1 at hsum; omega
  change rank w a b + b.val = rank w b' a' + (a.val + 1); omega

private theorem rank_at_eq_lt_add {m : ℕ} (w : Perm (Fin m)) (a b : Fin m) :
    rank w a b = rankLt w a b + if b ≤ w a then 1 else 0 := by
  have hdisj : _root_.Disjoint (Finset.univ.filter fun x : Fin m ↦ x < a ∧ b ≤ w x)
      (Finset.univ.filter fun x : Fin m ↦ x = a ∧ b ≤ w x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_irrefl a (h2.1 ▸ h1.1)
  have hu : (Finset.univ.filter fun x : Fin m ↦ x ≤ a ∧ b ≤ w x) =
      (Finset.univ.filter fun x : Fin m ↦ x < a ∧ b ≤ w x) ∪
        (Finset.univ.filter fun x : Fin m ↦ x = a ∧ b ≤ w x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨hxa, hwx⟩ ↦ hxa.lt_or_eq.imp (fun h ↦ ⟨h, hwx⟩) (fun h ↦ ⟨h, hwx⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
  rw [rank, hu, Finset.card_union_of_disjoint hdisj, rankLt, card_filter_eq_ite]

private theorem rank_at_strandSucc_eq {m : ℕ} (w : Perm (Fin m)) {i : Fin (m - 1)} (b : Fin m) :
    rank w (strandSucc i) b =
      rankLt w (strand i) b + (if b ≤ w (strand i) then 1 else 0) +
        (if b ≤ w (strandSucc i) then 1 else 0) := by
  have heq : (Finset.univ.filter fun x : Fin m ↦ x < strandSucc i ∧ b ≤ w x) =
      Finset.univ.filter fun x : Fin m ↦ x ≤ strand i ∧ b ≤ w x := Finset.ext fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
      val_strandSucc, val_strand]; omega
  rw [rank_at_eq_lt_add w (strandSucc i) b]; change rankLt w (strandSucc i) b + _ = _
  rw [rankLt, heq]; change rank w (strand i) b + _ = _; rw [rank_at_eq_lt_add w (strand i) b]

private theorem rankLt_le_rankLt {m : ℕ} {u v : Perm (Fin m)}
    (hle : ∀ a b : Fin m, rank u a b ≤ rank v a b) (a b : Fin m) :
    rankLt u a b ≤ rankLt v a b := by
  rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
  · have hemp : (Finset.univ.filter fun x : Fin m ↦ x < a ∧ b ≤ u x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx, _⟩ ↦ by have : x.val < a.val := hx; omega
    rw [rankLt, hemp, Finset.card_empty]; exact Nat.zero_le _
  · let a' : Fin m := ⟨a.val - 1, by omega⟩
    have hflt : ∀ w : Perm (Fin m), rankLt w a b = rank w a' b := fun w ↦
      congrArg Finset.card (Finset.ext fun x ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, a']
        omega)
    rw [hflt u, hflt v]; exact hle a' b

private theorem rank_le_conj_at_strand_of_ne {n : ℕ} {σ τ : FPFInvolutionBruhat n}
    {i : Fin (2 * n - 1)}
    (hle : ∀ a b : Fin (2 * n), rank σ.val a b ≤ rank τ.val a b)
    (hσ1 : σ.val (strand i) = strandSucc i) (hσ2 : σ.val (strandSucc i) = strand i)
    (hτdesc : τ.val (strandSucc i) < τ.val (strand i))
    {b : Fin (2 * n)} (hb : b ≠ strandSucc i) :
    rank σ.val (strand i) b ≤
      rank (transposition i * τ.val * transposition i) (strand i) b := by
  let τ' := transposition i * τ.val * transposition i
  change rank σ.val (strand i) b ≤ rank τ' (strand i) b
  have hτ'lt : rankLt τ' (strand i) b = rankLt τ.val (strand i) b :=
    congrArg Finset.card (Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
      intro hx
      have hx_eq : transposition i x = x := by
        rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx.ne
          (hx.trans (Fin.lt_def.mpr (by simp))).ne]
      simp [τ', mul_apply, hx_eq, le_transposition_iff_of_ne hb])
  have hτ'a : b ≤ τ' (strand i) ↔ b ≤ τ.val (strandSucc i) := by
    simp [τ', mul_apply, transposition_apply_strand, le_transposition_iff_of_ne hb]
  have hτ'eq : rank τ' (strand i) b =
      rankLt τ.val (strand i) b + if b ≤ τ.val (strandSucc i) then 1 else 0 := by
    rw [rank_at_eq_lt_add τ' (strand i) b, hτ'lt,
      ite_congr (propext hτ'a) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases hblt : b < strandSucc i
  · have hba : b ≤ strand i := Fin.le_def.mpr (by
      have : b.val < (strandSucc i).val := hblt
      simp only [val_strandSucc, val_strand] at this ⊢; omega)
    have hσeq : rank σ.val (strand i) b + 1 = rank σ.val (strandSucc i) b := by
      rw [rank_at_eq_lt_add σ.val (strand i) b, rank_at_strandSucc_eq σ.val b, hσ2,
        ite_eq_left_iff.mpr (fun h ↦ absurd hba h)]
    have hτle : rank τ.val (strandSucc i) b ≤ rank τ' (strand i) b + 1 := by
      rw [rank_at_strandSucc_eq τ.val b, hτ'eq]; split_ifs <;> omega
    have := hle (strandSucc i) b; omega
  · have hbg : strandSucc i < b := lt_of_le_of_ne (not_lt.mp hblt) hb.symm
    by_cases hbτ : b ≤ τ.val (strandSucc i)
    · have hbτa : b ≤ τ.val (strand i) := hbτ.trans hτdesc.le
      have hτeq : rank τ' (strand i) b = rank τ.val (strand i) b := by
        rw [hτ'eq, rank_at_eq_lt_add τ.val (strand i) b,
          ite_eq_left_iff.mpr (fun h ↦ absurd hbτ h), ite_eq_left_iff.mpr (fun h ↦ absurd hbτa h)]
      rw [hτeq]; exact hle (strand i) b
    · have hσeq : rank σ.val (strand i) b = rankLt σ.val (strand i) b := by
        rw [rank_at_eq_lt_add σ.val (strand i) b, hσ1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hbg.not_ge), add_zero]
      rw [hτ'eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hbτ), add_zero, hσeq]
      exact rankLt_le_rankLt hle (strand i) b

private theorem even_rank_at_strand_iff {n : ℕ} (w : FPFInvolutionBruhat n)
    (i : Fin (2 * n - 1)) :
    rank w.val (strand i) (strandSucc i) % 2 = ((strand i).val + 1) % 2 := by
  let S := Finset.univ.filter fun x : Fin (2 * n) ↦ x ≤ strand i
  have hev : Even (S.filter fun x ↦ w.val x ≤ strand i).card :=
    w.isPerfectMatching.even_card_of_mapsTo fun x hx ↦ by
      obtain ⟨_, hwx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩,
        by rw [w.involutive]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ w.val x ≤ strand i)
  have hout : S.filter (fun x ↦ ¬ w.val x ≤ strand i) =
      Finset.univ.filter fun x : Fin (2 * n) ↦ x ≤ strand i ∧ strandSucc i ≤ w.val x := by
    ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.le_def,
      val_strand, val_strandSucc]; omega
  rw [hout, card_filter_le_add_one, add_comm] at hsum; obtain ⟨k, hk⟩ := hev
  change rank w.val (strand i) (strandSucc i) + (S.filter fun x ↦ w.val x ≤ strand i).card =
    (strand i).val + 1 at hsum
  omega

private theorem card_filter_lt_le_eq {n : ℕ} {w : Perm (Fin (2 * n))} (hw : Function.Involutive w)
    (a₀ b₀ : Fin (2 * n)) :
    (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ ≤ w x).card =
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < w x).card +
        if w b₀ < a₀ then 1 else 0 := by
  have hdisj : _root_.Disjoint (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < w x)
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x = w b₀ ∧ x < a₀) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by rw [h2.1, hw] at h1; exact lt_irrefl _ h1.2
  have hu : (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ ≤ w x) =
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < w x) ∪
        (Finset.univ.filter fun x : Fin (2 * n) ↦ x = w b₀ ∧ x < a₀) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨hx, hwx⟩ ↦ (lt_or_eq_of_le hwx).elim (fun h ↦ Or.inl ⟨hx, h⟩)
        fun h ↦ Or.inr ⟨by rw [h, hw], hx⟩,
      fun h ↦ h.elim (fun ⟨hx, h⟩ ↦ ⟨hx, h.le⟩) fun ⟨hx, ha⟩ ↦ ⟨ha, by rw [hx, hw]⟩⟩
  rw [hu, Finset.card_union_of_disjoint hdisj, card_filter_eq_ite]

private theorem rank_le_conj_at_strand_strandSucc {n : ℕ} {σ τ : FPFInvolutionBruhat n}
    {i : Fin (2 * n - 1)}
    (hle : ∀ a b : Fin (2 * n), rank σ.val a b ≤ rank τ.val a b)
    (hσ1 : σ.val (strand i) = strandSucc i)
    (hτdesc : τ.val (strandSucc i) < τ.val (strand i))
    (hτnc : transposition i * τ.val ≠ τ.val * transposition i) :
    rank σ.val (strand i) (strandSucc i) ≤
      rank (transposition i * τ.val * transposition i) (strand i) (strandSucc i) := by
  let a₀ := strand i; let b₀ := strandSucc i; let τ' := transposition i * τ.val * transposition i
  change rank σ.val a₀ b₀ ≤ rank τ' a₀ b₀
  have hlt_ab : a₀ < b₀ := Fin.lt_def.mpr (by simp [a₀, b₀])
  have hx_eq : ∀ x : Fin (2 * n), x < a₀ → transposition i x = x := fun x hx ↦ by
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx.ne (hx.trans hlt_ab).ne]
  have hnp : ¬ (τ.val a₀ = b₀ ∧ τ.val b₀ = a₀) := fun h ↦ hτnc <|
    (transposition_mul_eq_mul_transposition_iff_of_involutive τ.involutive
      (isRightDescent_permCoxeterSystem_iff.mpr hτdesc)).mpr h
  have hτa_nea : τ.val a₀ ≠ a₀ := τ.isPerfectMatching.apply_ne a₀
  have hτa_neb : τ.val a₀ ≠ b₀ := fun h ↦ hnp ⟨h, by rw [← h, τ.involutive]⟩
  have hτb_nea : τ.val b₀ ≠ a₀ := fun h ↦ hnp ⟨by rw [← h, τ.involutive], h⟩
  have hsum_τ : rank τ.val a₀ b₀ =
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < τ.val x).card +
        (if τ.val b₀ < a₀ then 1 else 0) + (if b₀ ≤ τ.val a₀ then 1 else 0) := by
    rw [rank_at_eq_lt_add τ.val a₀ b₀, rankLt, card_filter_lt_le_eq τ.involutive a₀ b₀]
  have hs_ge : ∀ y : Fin (2 * n), b₀ ≤ transposition i y ↔ y = a₀ ∨ b₀ < y := fun y ↦ by
    rw [Fin.le_def, Fin.lt_def, Fin.ext_iff, val_transposition_apply]
    simp only [b₀, a₀, val_strandSucc, val_strand]; split_ifs <;> omega
  have hlt_eq : rankLt τ' a₀ b₀ =
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < τ.val x).card +
        if τ.val a₀ < a₀ then 1 else 0 := by
    have hdisj : _root_.Disjoint (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < τ.val x)
        (Finset.univ.filter fun x : Fin (2 * n) ↦ x = τ.val a₀ ∧ x < a₀) :=
      Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ by
        rw [h2.1, τ.involutive] at h1; exact hlt_ab.not_gt h1.2
    have hu : (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ ≤ τ' x) =
        (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < τ.val x) ∪
          (Finset.univ.filter fun x : Fin (2 * n) ↦ x = τ.val a₀ ∧ x < a₀) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨hx, hτx⟩ ↦ by
          simp only [τ', mul_apply, hx_eq x hx, hs_ge] at hτx
          exact hτx.elim (fun he ↦ Or.inr ⟨by rw [← he, τ.involutive], hx⟩)
            (fun hgt ↦ Or.inl ⟨hx, hgt⟩),
        fun h ↦ h.elim (fun ⟨hx, hgt⟩ ↦ ⟨hx, by
            simp only [τ', mul_apply, hx_eq x hx, hs_ge]; exact Or.inr hgt⟩)
          fun ⟨he, hx⟩ ↦ ⟨hx, by
            simp only [τ', mul_apply, hx_eq x hx, hs_ge]; exact Or.inl (by rw [he, τ.involutive])⟩⟩
    rw [rankLt, hu, Finset.card_union_of_disjoint hdisj, card_filter_eq_ite]
  have hτ'a : b₀ ≤ τ' a₀ ↔ b₀ < τ.val b₀ := by
    have : τ' a₀ = transposition i (τ.val b₀) := by
      simp [τ', a₀, b₀, mul_apply, transposition_apply_strand]
    rw [this, hs_ge]; exact ⟨fun h ↦ h.resolve_left hτb_nea, Or.inr⟩
  have hsum_τ' : rank τ' a₀ b₀ =
      (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ < τ.val x).card +
        (if τ.val a₀ < a₀ then 1 else 0) + (if b₀ < τ.val b₀ then 1 else 0) := by
    rw [rank_at_eq_lt_add τ' a₀ b₀, hlt_eq, ite_congr (propext hτ'a) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases h1 : τ.val a₀ < a₀
  · have h2 : τ.val b₀ < a₀ := hτdesc.trans h1
    have heq : rank τ' a₀ b₀ = rank τ.val a₀ b₀ := by
      rw [hsum_τ', hsum_τ]
      simp [h1, h2, not_le.mpr (h1.trans hlt_ab), not_lt.mpr (h2.le.trans hlt_ab.le)]
    rw [heq]; exact hle a₀ b₀
  · have hτa_gt : b₀ < τ.val a₀ := (lt_or_gt_of_ne hτa_nea).elim (fun h ↦ absurd h h1) fun h ↦
      lt_of_le_of_ne (Fin.le_def.mpr (by
        have : a₀.val < (τ.val a₀).val := h
        dsimp only [a₀, b₀] at this ⊢; rw [val_strand] at this; rw [val_strandSucc]; omega))
        hτa_neb.symm
    by_cases h2 : b₀ < τ.val b₀
    · have heq : rank τ' a₀ b₀ = rank τ.val a₀ b₀ := by
        rw [hsum_τ', hsum_τ]; simp [h1, h2, not_lt.mpr (hlt_ab.le.trans h2.le), hτa_gt.le]
      rw [heq]; exact hle a₀ b₀
    · have hb_lt : b₀.val + 1 < 2 * n := by
        have : b₀.val < (τ.val a₀).val := hτa_gt; have := (τ.val a₀).isLt; omega
      let b_succ : Fin (2 * n) := ⟨b₀.val + 1, hb_lt⟩
      have hτ'_eq : rank τ' a₀ b₀ = rankLt τ.val a₀ b_succ := by
        rw [hsum_τ', ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, add_zero]
        exact congrArg Finset.card (Finset.ext fun x ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, b_succ]
          omega)
      have hσ_eq : rank σ.val a₀ b₀ = rankLt σ.val a₀ b_succ + 1 := by
        have heq : (Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b₀ ≤ σ.val x) =
            Finset.univ.filter fun x : Fin (2 * n) ↦ x < a₀ ∧ b_succ ≤ σ.val x := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
            b_succ]
          refine ⟨fun ⟨hx, hσx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, _⟩ ↦ ⟨hx, by omega⟩⟩
          have hne : (σ.val x).val ≠ b₀.val := fun h ↦ by
            have := σ.val.injective ((Fin.ext h).trans hσ1.symm)
            rw [this] at hx; exact lt_irrefl _ hx
          omega
        rw [rank_at_eq_lt_add σ.val a₀ b₀, rankLt, heq, hσ1,
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; rfl
      have hle_lt := rankLt_le_rankLt hle a₀ b_succ
      have hev_σ := even_rank_at_strand_iff σ i
      have hev_τ' := even_rank_at_strand_iff (conjTransposition τ i) i
      change rank σ.val a₀ b₀ % 2 = (a₀.val + 1) % 2 at hev_σ
      change rank τ' a₀ b₀ % 2 = (a₀.val + 1) % 2 at hev_τ'
      omega

private theorem le_conjTransposition_of_comm_of_noncomm {n : ℕ}
    {σ τ : FPFInvolutionBruhat n} {i : Fin (2 * n - 1)} (hle : σ ≤ τ)
    (hσdesc : (permCoxeterSystem (2 * n)).IsRightDescent σ.val i)
    (hσcomm : transposition i * σ.val = σ.val * transposition i)
    (hτdesc : (permCoxeterSystem (2 * n)).IsRightDescent τ.val i)
    (hτnc : transposition i * τ.val ≠ τ.val * transposition i) :
    σ ≤ conjTransposition τ i := by
  rw [Equiv.Perm.FPFInvolutionBruhat.le_iff, conjTransposition_val,
    bruhatLE_permCoxeterSystem_iff_rank_le]
  rw [Equiv.Perm.FPFInvolutionBruhat.le_iff, bruhatLE_permCoxeterSystem_iff_rank_le] at hle
  obtain ⟨hσ1, hσ2⟩ :=
    (transposition_mul_eq_mul_transposition_iff_of_involutive σ.involutive hσdesc).mp hσcomm
  have hτdesc' := isRightDescent_permCoxeterSystem_iff.mp hτdesc
  intro a b; change rank σ.val a b ≤ rank (transposition i * τ.val * transposition i) a b
  by_cases ha : a = strand i
  · subst ha; by_cases hb : b = strandSucc i
    · subst hb; exact rank_le_conj_at_strand_strandSucc hle hσ1 hτdesc' hτnc
    · exact rank_le_conj_at_strand_of_ne hle hσ1 hσ2 hτdesc' hb
  · by_cases hb : b = strandSucc i
    · subst hb; by_cases halast : a.val + 1 = 2 * n
      · have hfilt : ∀ w : Perm (Fin (2 * n)),
            rank w a (strandSucc i) =
              (Finset.univ.filter fun y : Fin (2 * n) ↦ strandSucc i ≤ y).card := fun w ↦ by
          refine Finset.card_bij (fun x _ ↦ w x) ?_ (fun _ _ _ _ h ↦ w.injective h) ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
          · intro y hy
            refine ⟨w⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.le_def.mpr (by have := (w⁻¹ y).isLt; omega),
              by simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩
        rw [hfilt σ.val, hfilt (transposition i * τ.val * transposition i)]
      · have ha' : a.val + 1 < 2 * n := by have := a.isLt; omega
        have hb' : 0 < (strandSucc i).val := by simp [val_strandSucc]
        have hpred : (⟨(strandSucc i).val - 1, by omega⟩ : Fin (2 * n)) = strand i :=
          Fin.ext (by simp [val_strandSucc, val_strand])
        have hsymσ := rank_involutive_symm σ.involutive ha' hb'
        have hsymτ' := rank_involutive_symm (involutive_conj_transposition τ.involutive i) ha' hb'
        rw [hpred] at hsymσ hsymτ'
        have hsucc_ne : (⟨a.val + 1, ha'⟩ : Fin (2 * n)) ≠ strandSucc i := fun h ↦ by
          have := congrArg Fin.val h; rw [val_strandSucc] at this; dsimp only at this
          exact ha (Fin.ext (by rw [val_strand]; omega))
        have hcase := rank_le_conj_at_strand_of_ne hle hσ1 hσ2 hτdesc' hsucc_ne; omega
    · rw [rank_conj_eq_of_ne τ.val ha hb]; exact hle a b

private theorem ne_comm_of_not_isRightDescent {n : ℕ} {ρ' : FPFInvolutionBruhat n}
    {i : Fin (2 * n - 1)} (hnot : ¬ (permCoxeterSystem (2 * n)).IsRightDescent ρ'.val i) :
    transposition i * ρ'.val ≠ ρ'.val * transposition i := fun hcomm ↦ by
  have happ := DFunLike.congr_fun hcomm (strand i)
  simp only [mul_apply, transposition_apply_strand] at happ
  have hlt : ρ'.val (strand i) < transposition i (ρ'.val (strand i)) := by
    rw [happ]
    exact (lt_or_gt_of_ne (ρ'.val.injective.ne (strand_ne_strandSucc i))).resolve_right
      fun h ↦ hnot (isRightDescent_permCoxeterSystem_iff.mpr h)
  have hfix : ρ'.val (strand i) = strand i := by
    rw [Fin.lt_def, val_transposition_apply] at hlt
    split_ifs at hlt with h1 <;> first | exact Fin.ext (by simpa [val_strand] using h1) | omega
  exact ρ'.isPerfectMatching.apply_ne (strand i) hfix

/-- Deodhar–Srinivasan covering-step property for `FPFInvolutionBruhat n`: every strict
relation `σ < τ` admits an intermediate FPF involution `ρ` covering `σ` in `ellHatFPF`-rank
(`ρ.ellHatFPF = σ.ellHatFPF + 1`) and satisfying `σ < ρ ≤ τ`. -/
theorem exists_step_of_lt {n : ℕ} {σ τ : FPFInvolutionBruhat n} (h : σ < τ) :
    ∃ ρ : FPFInvolutionBruhat n, σ < ρ ∧ ρ ≤ τ ∧ ρ.ellHatFPF = σ.ellHatFPF + 1 := by
  -- Step 1: Induct strongly on the Coxeter length of `τ`.
  suffices H : ∀ k : ℕ, ∀ σ τ : FPFInvolutionBruhat n,
      (permCoxeterSystem (2 * n)).length τ.val ≤ k → σ < τ →
      ∃ ρ : FPFInvolutionBruhat n, σ < ρ ∧ ρ ≤ τ ∧ ρ.ellHatFPF = σ.ellHatFPF + 1 from
    H ((permCoxeterSystem (2 * n)).length τ.val) σ τ le_rfl h
  intro k; induction k with
  | zero =>
    intro σ τ hlen hlt
    have hτne : τ ≠ fpfBot n := fun hbot ↦
      absurd (lt_of_lt_of_le hlt (hbot ▸ fpfBot_le σ)) (lt_irrefl _)
    obtain ⟨i, hdesc, _⟩ := exists_noncomm_rightDescent hτne
    have := (permCoxeterSystem (2 * n)).isRightDescent_iff.mp hdesc; omega
  | succ k ih =>
    intro σ τ hlen hlt
    have hτne : τ ≠ fpfBot n := fun hbot ↦
      absurd (lt_of_lt_of_le hlt (hbot ▸ fpfBot_le σ)) (lt_irrefl _)
    obtain ⟨i, hτdesc, hτnc⟩ := exists_noncomm_rightDescent hτne
    let τ' := conjTransposition τ i
    have hτdesc_to :
        (permCoxeterSystem (2 * n)).IsRightDescent
          (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n τ).val i := by
      rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
    have hτ'len : (permCoxeterSystem (2 * n)).length τ'.val ≤ k := by
      have := Equiv.Perm.InvolutionBruhat.reflStep_length_lt hτdesc_to
      rw [← conjTransposition_toInvolutionBruhat hτnc] at this
      simp only [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val] at this
      dsimp only [τ']; omega
    have hτ'lt : τ' < τ := by
      rw [← (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).lt_iff_lt,
        conjTransposition_toInvolutionBruhat hτnc]
      exact Equiv.Perm.InvolutionBruhat.reflStep_lt hτdesc_to
    have hτ'hat : τ'.ellHatFPF + 1 = τ.ellHatFPF := conjTransposition_ellHatFPF_add_one hτdesc hτnc
    have hτ'not : ¬ (permCoxeterSystem (2 * n)).IsRightDescent τ'.val i := by
      have := Equiv.Perm.InvolutionBruhat.not_isRightDescent_reflStep hτdesc_to
      rwa [← conjTransposition_toInvolutionBruhat hτnc,
        Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val] at this
    -- Step 2: Split on whether `i` is a right descent of `σ` and whether `s_i` commutes with `σ`.
    by_cases hσdesc : (permCoxeterSystem (2 * n)).IsRightDescent σ.val i
    · have hσdesc_to :
          (permCoxeterSystem (2 * n)).IsRightDescent
            (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n σ).val i := by
        rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
      -- Step 2a: If `s_i * σ = σ * s_i`, rank-matrix monotonicity gives `σ < τ'`.
      by_cases hσcomm : transposition i * σ.val = σ.val * transposition i
      · have hστ'le := le_conjTransposition_of_comm_of_noncomm hlt.le hσdesc hσcomm hτdesc hτnc
        have hστ' : σ < τ' := lt_of_le_of_ne hστ'le fun heq ↦ absurd hσdesc (heq ▸ hτ'not)
        obtain ⟨ρ, hσρ, hρτ', hρhat⟩ := ih σ τ' hτ'len hστ'
        exact ⟨ρ, hσρ, hρτ'.trans hτ'lt.le, hρhat⟩
      -- Step 2b: Otherwise conjugate both `σ` and `τ` by `s_i`, apply IH, and lift `ρ'`.
      · let σ' := conjTransposition σ i
        have hσ'τ' : σ' < τ' := by
          rw [← (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).lt_iff_lt,
            conjTransposition_toInvolutionBruhat hσcomm,
            conjTransposition_toInvolutionBruhat hτnc]
          exact Equiv.Perm.InvolutionBruhat.reflStep_lt_reflStep
            ((Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).lt_iff_lt.mpr hlt)
            hσdesc_to hτdesc_to
        have hσ'hat : σ'.ellHatFPF + 1 = σ.ellHatFPF :=
          conjTransposition_ellHatFPF_add_one hσdesc hσcomm
        obtain ⟨ρ', hσ'ρ', hρ'τ', hρ'hat⟩ := ih σ' τ' hτ'len hσ'τ'
        by_cases hρ'desc : (permCoxeterSystem (2 * n)).IsRightDescent ρ'.val i
        · have hσleρ' : σ ≤ ρ' := by
            rw [← (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le]
            have hle' := (Equiv.Perm.FPFInvolutionBruhat.le_iff σ' ρ').mp hσ'ρ'.le
            rw [conjTransposition_val,
              ← Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val σ,
              ← Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val ρ'] at hle'
            exact Equiv.Perm.InvolutionBruhat.le_of_conj_le_of_isRightDescent
              (by rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val]) hle'
          have hσeqρ' : σ = ρ' := by
            by_contra hne
            have := Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_strictMono n
              (lt_of_le_of_ne hσleρ' hne)
            dsimp only at this; omega
          have hστ' : σ < τ' :=
            lt_of_le_of_ne (hσeqρ' ▸ hρ'τ') fun heq ↦ absurd hσdesc (heq ▸ hτ'not)
          obtain ⟨ρ, hσρ, hρτ', hρhat⟩ := ih σ τ' hτ'len hστ'
          exact ⟨ρ, hσρ, hρτ'.trans hτ'lt.le, hρhat⟩
        · let ρ := conjTransposition ρ' i
          have hρ'nc := ne_comm_of_not_isRightDescent hρ'desc
          have hρ_to : Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n ρ =
              Equiv.Perm.InvolutionBruhat.reflStep
                (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n ρ') i :=
            conjTransposition_toInvolutionBruhat hρ'nc
          have hρdesc_to :
              (permCoxeterSystem (2 * n)).IsRightDescent
                (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n ρ).val i := by
            rw [hρ_to]; exact Equiv.Perm.InvolutionBruhat.isRightDescent_reflStep_of_not
              (by rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val])
          have hρdesc : (permCoxeterSystem (2 * n)).IsRightDescent ρ.val i := by
            simpa only [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val] using hρdesc_to
          have hstep_ρ : conjTransposition ρ i = ρ' := by
            ext x; simp [ρ, conjTransposition_val, mul_assoc, transposition_apply_apply]
          have hρhat : ρ.ellHatFPF = σ.ellHatFPF + 1 := by
            have := conjTransposition_ellHatFPF_add_one hρdesc (ne_comm_conj_of_ne hρ'nc)
            rw [hstep_ρ] at this; dsimp only [ρ] at this ⊢; omega
          have hinv : Equiv.Perm.InvolutionBruhat.reflStep
              (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n ρ) i =
              Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n ρ' := by
            rw [hρ_to]; exact Equiv.Perm.InvolutionBruhat.reflStep_invol _ i
          have hσleρ : σ ≤ ρ :=
            (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mp <|
              Equiv.Perm.InvolutionBruhat.le_of_reflStep_le hρdesc_to <| by
                rw [hinv, ← conjTransposition_toInvolutionBruhat hσcomm]
                exact (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mpr hσ'ρ'.le
          have hρleτ : ρ ≤ τ :=
            (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mp <|
              Equiv.Perm.InvolutionBruhat.le_of_reflStep_le hτdesc_to <| by
                rw [hinv, ← conjTransposition_toInvolutionBruhat hτnc]
                exact (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mpr hρ'τ'
          exact ⟨ρ, lt_of_le_of_ne hσleρ (fun heq ↦ by rw [heq] at hρhat; omega), hρleτ, hρhat⟩
    · -- Step 3: When `i` is a right ascent of `σ`, subword lifting gives `σ ≤ τ'`.
      have hστ'le : σ ≤ τ' := (Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mp <|
        by
          rw [conjTransposition_toInvolutionBruhat hτnc]
          exact Equiv.Perm.InvolutionBruhat.le_reflStep_of_not_isRightDescent
            ((Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat n).le_iff_le.mpr hlt.le)
            (by rwa [Equiv.Perm.FPFInvolutionBruhat.toInvolutionBruhat_apply_val])
            hτdesc_to
      rcases eq_or_lt_of_le hστ'le with rfl | hlt'
      · exact ⟨τ, hlt, le_rfl, hτ'hat.symm⟩
      · obtain ⟨ρ, hσρ, hρτ', hρhat⟩ := ih σ τ' hτ'len hlt'
        exact ⟨ρ, hσρ, hρτ'.trans hτ'lt.le, hρhat⟩

/-- `FPFInvolutionBruhat n` is an `ℕ`-graded poset with minimum element graded by
`ellHatFPF`. -/
noncomputable instance instGradeMinOrder (n : ℕ) : GradeMinOrder ℕ (FPFInvolutionBruhat n) where
  grade := Equiv.Perm.FPFInvolutionBruhat.ellHatFPF
  grade_strictMono := Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_strictMono n
  covBy_grade _ _ h := by
    rw [Nat.covBy_iff_add_one_eq]
    obtain ⟨ρ, hσρ, hρτ, hρhat⟩ := exists_step_of_lt h.lt
    rcases eq_or_lt_of_le hρτ with rfl | hlt
    · exact hρhat.symm
    · exact absurd hlt (fun h1 ↦ h.2 hσρ h1)
  isMin_grade σ h := by rw [h.eq_bot, bot_eq_fpfBot, ellHatFPF_fpfBot]; exact isMin_bot

@[simp]
theorem grade_eq_ellHatFPF {n : ℕ} (τ : FPFInvolutionBruhat n) : grade ℕ τ = τ.ellHatFPF := rfl

end FPFInvolutionBruhat

section Witnesses

private theorem card_visibleInversions_eq {n : ℕ} (σ : Perm (Fin n)) :
    σ.visibleInversions.card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ σ p.2 ≤ p.1).card :=
  congrArg Finset.card (Finset.ext fun _ ↦ by
    simp only [mem_visibleInversions_iff, Finset.mem_filter, Finset.mem_univ, true_and])

private theorem card_visibleInversions_sdiff_eq {n : ℕ} (σ : Perm (Fin n)) :
    (σ.visibleInversions \ σ.cycPairs).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        (p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ σ p.2 ≤ p.1) ∧ ¬ (p.1 < p.2 ∧ σ p.1 = p.2)).card :=
  congrArg Finset.card (Finset.ext fun _ ↦ by
    simp only [Finset.mem_sdiff, mem_visibleInversions_iff, mem_cycPairs_iff, Finset.mem_filter,
      Finset.mem_univ, true_and])

private theorem fpfBot_two_val :
    (FPFInvolutionBruhat.fpfBot 2).val = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  ext x; rw [FPFInvolutionBruhat.fpfBot_val_apply]; fin_cases x <;> decide

/-- Covering witness in `InvolutionBruhat 4`: `(0 1) ⋖ (0 2)` despite `ℓ(0 2) - ℓ(0 1) = 2`. -/
private theorem InvolutionBruhat.covBy_swapZeroOne_swapZeroTwo_witness :
    (⟨Equiv.swap 0 1, by ext x; simp⟩ : Equiv.Perm.InvolutionBruhat 4) ⋖
      ⟨Equiv.swap 0 2, by ext x; simp⟩ := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Equiv.Perm.InvolutionBruhat.lt_iff,
    InvolutionBruhat.grade_eq_ellHat, InvolutionBruhat.grade_eq_ellHat, Nat.covBy_iff_add_one_eq,
    Equiv.Perm.InvolutionBruhat.ellHat_eq_card_visibleInversions,
    Equiv.Perm.InvolutionBruhat.ellHat_eq_card_visibleInversions,
    card_visibleInversions_eq, card_visibleInversions_eq]
  decide

/-- Non-covering witness in `InvolutionBruhat 4`: `1` is not covered by `(0 2)`. -/
private theorem InvolutionBruhat.not_covBy_one_swapZeroTwo_witness :
    ¬ ((1 : Equiv.Perm.InvolutionBruhat 4) ⋖ ⟨Equiv.swap 0 2, by ext x; simp⟩) := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Equiv.Perm.InvolutionBruhat.lt_iff,
    InvolutionBruhat.grade_eq_ellHat, InvolutionBruhat.grade_eq_ellHat, Nat.covBy_iff_add_one_eq,
    Equiv.Perm.InvolutionBruhat.ellHat_one,
    Equiv.Perm.InvolutionBruhat.ellHat_eq_card_visibleInversions, card_visibleInversions_eq]
  decide

/-- Covering witness in `FPFInvolutionBruhat 2`: `(0 1)(2 3) ⋖ (0 2)(1 3)`. -/
private theorem FPFInvolutionBruhat.covBy_fpfBot_mid_witness :
    FPFInvolutionBruhat.fpfBot 2 ⋖
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
        (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inl rfl))⟩ := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Equiv.Perm.FPFInvolutionBruhat.lt_iff,
    FPFInvolutionBruhat.grade_eq_ellHatFPF, FPFInvolutionBruhat.grade_eq_ellHatFPF,
    Nat.covBy_iff_add_one_eq, FPFInvolutionBruhat.ellHatFPF_fpfBot,
    Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_def,
    Equiv.Perm.ellHatFPF_eq_card_visibleInversions_sdiff
      (Equiv.Perm.FPFInvolutionBruhat.involutive _),
    card_visibleInversions_sdiff_eq, fpfBot_two_val]
  decide

/-- Non-covering witness in `FPFInvolutionBruhat 2`: `(0 1)(2 3)` is not covered by
`(0 3)(1 2)`. -/
private theorem FPFInvolutionBruhat.not_covBy_fpfBot_top_witness :
    ¬ (FPFInvolutionBruhat.fpfBot 2 ⋖
      ⟨Equiv.swap 0 3 * Equiv.swap 1 2,
        (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inr rfl))⟩) := by
  rw [covBy_iff_lt_covBy_grade (𝕆 := ℕ), Equiv.Perm.FPFInvolutionBruhat.lt_iff,
    FPFInvolutionBruhat.grade_eq_ellHatFPF, FPFInvolutionBruhat.grade_eq_ellHatFPF,
    Nat.covBy_iff_add_one_eq, FPFInvolutionBruhat.ellHatFPF_fpfBot,
    Equiv.Perm.FPFInvolutionBruhat.ellHatFPF_def,
    Equiv.Perm.ellHatFPF_eq_card_visibleInversions_sdiff
      (Equiv.Perm.FPFInvolutionBruhat.involutive _),
    card_visibleInversions_sdiff_eq, fpfBot_two_val]
  decide

end Witnesses

end PaperLib.Equiv.Perm
