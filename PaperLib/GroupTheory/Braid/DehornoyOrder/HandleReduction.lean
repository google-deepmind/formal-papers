/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Word

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Braid.GroupGarside
import PaperLib.KnotTheory.JonesPolynomial.Basic

/-!
# Dehornoy Handle Reduction and Positive-Braid Interval Invariance

This module develops the positive-braid divisibility partial order `PosLe`, prefix-interval bounds
`InInterval` with finite positive-braid intervals (`finite_interval`), Dehornoy handles and
permitted handle reduction (`IsHandleAt`, `HandleFree`, `reduceLetter`, `reduceBody`), and the
interval invariance theorem (`inInterval_reduceBody`, `inInterval_replace_handle`) proving that
every permitted handle reduction preserves all lower and upper bounds in the positive-braid lattice
order on `TauCeti.BraidGroup n`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.BraidGroup.PosLe`: left-invariant positive-braid partial order on `BraidGroup n`.
* `PaperLib.BraidGroup.InInterval`: prefix-vertex containment in a positive-braid interval.
* `PaperLib.BraidGroup.IsHandleAt`, `PaperLib.BraidGroup.HandleFree`: Dehornoy
  `σᵢ`-handles and handle-free braid words.
* `PaperLib.BraidGroup.reduceLetter`, `PaperLib.BraidGroup.reduceBody`: Dehornoy
  handle-reduction substitution on interior letters.

## Main results

* `PaperLib.BraidGroup.posLe_antisymm`, `PaperLib.BraidGroup.exists_inInterval`,
  `PaperLib.BraidGroup.finite_interval`: `PosLe` is a partial order, every braid word lies in a
  positive-braid interval, and every positive-braid interval is finite.
* `PaperLib.BraidGroup.exists_handle_of_both_signs`: any word with minimal index `i`
  occurring with both signs contains a `σᵢ`-handle.
* `PaperLib.BraidGroup.toBraid_reduceLetter`, `PaperLib.BraidGroup.toBraid_reduceBody`:
  handle reduction preserves the represented braid.
* `PaperLib.BraidGroup.inInterval_reduceBody`,
  `PaperLib.BraidGroup.inInterval_replace_handle`: permitted handle reduction preserves
  positive-braid intervals.

## References

- P. Dehornoy, "A fast method for comparing braids", *Adv. Math.* **125** (1997), no. 2, 200--235
  (DOI: `10.1006/aima.1997.1605`).
- P. Dehornoy, I. Dynnikov, D. Rolfsen, and B. Wiest, *Ordering Braids*, Mathematical Surveys and
  Monographs **148**, American Mathematical Society, Providence, RI, 2008, Chapter III
  (DOI: `10.1090/surv/148`).
-/

public section

namespace PaperLib.BraidGroup

open TauCeti (ArtinGroup ArtinMonoid BraidGroup BraidWord)
open TauCeti.BraidGroup (sigma)

/-! ### 1. Positive-Braid Partial Order and Finite Intervals -/

/-- Left-invariant positive-braid order `x ≼ y` on `BraidGroup n`: `y = x * ι(a)` for some
positive braid `a : ArtinMonoid (CoxeterMatrix.A (n - 1))`. -/
def PosLe {n : ℕ} (x y : BraidGroup n) : Prop :=
  ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
    y = x * ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a

/-- Unfolding characterization of `PosLe`. -/
theorem posLe_iff {n : ℕ} {x y : BraidGroup n} :
    PosLe x y ↔ ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      y = x * ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := Iff.rfl

/-- Reflexivity of `PosLe`. -/
@[simp]
theorem posLe_refl {n : ℕ} (x : BraidGroup n) : PosLe x x :=
  ⟨1, by rw [map_one, mul_one]⟩

/-- Transitivity of `PosLe`. -/
theorem posLe_trans {n : ℕ} {x y z : BraidGroup n} (hxy : PosLe x y) (hyz : PosLe y z) :
    PosLe x z := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨b, rfl⟩
  exact ⟨a * b, by rw [map_mul, mul_assoc]⟩

/-- Antisymmetry of `PosLe`, deduced from injectivity of `ArtinMonoid.toArtinGroup` and absence of
nontrivial units in `ArtinMonoid`. -/
theorem posLe_antisymm {n : ℕ} {x y : BraidGroup n} (hxy : PosLe x y) (hyx : PosLe y x) :
    x = y := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyx with ⟨b, hba⟩
  have hab : a * b = 1 := by
    apply TauCeti.BraidGroup.toBraidGroup_injective n
    apply mul_left_cancel (a := x)
    rw [map_mul, map_one, mul_one, ← mul_assoc, ← hba]
  have ha : a = 1 := (ArtinMonoid.hasNoNontrivialUnit (CoxeterMatrix.A (n - 1))).eq_one_left hab
  rw [ha, map_one, mul_one]

/-- Left multiplication invariance of `PosLe`. -/
@[simp, grind =]
theorem posLe_mul_left_iff {n : ℕ} (c x y : BraidGroup n) :
    PosLe (c * x) (c * y) ↔ PosLe x y := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, mul_left_cancel (a := c) (by rw [ha, mul_assoc])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (mul_assoc c x _).symm⟩

private lemma toArtinGroup_gen_eq_sigma {n : ℕ} (i : Fin (n - 1)) :
    ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
      (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) = sigma i := by
  rw [ArtinMonoid.toArtinGroup_gen, TauCeti.BraidGroup.sigma_eq_gen]

/-- Right-multiplying by the image of a positive braid increases a braid in `PosLe`. -/
theorem posLe_mul_toArtinGroup {n : ℕ} (x : BraidGroup n)
    (a : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    PosLe x (x * ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a) :=
  ⟨a, rfl⟩

/-- Right-multiplying by a positive standard generator `sigma i` increases a braid in `PosLe`. -/
theorem posLe_mul_sigma {n : ℕ} (x : BraidGroup n) (i : Fin (n - 1)) :
    PosLe x (x * sigma i) :=
  ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, by rw [toArtinGroup_gen_eq_sigma]⟩

/-- Every positive braid lies above the identity in `PosLe`. -/
theorem one_posLe_toArtinGroup {n : ℕ} (a : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    PosLe (1 : BraidGroup n) (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a) :=
  ⟨a, (one_mul _).symm⟩

/-- Every positive standard generator `sigma i` lies above the identity in `PosLe`. -/
theorem one_posLe_sigma {n : ℕ} (i : Fin (n - 1)) :
    PosLe (1 : BraidGroup n) (sigma i) :=
  ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, by rw [toArtinGroup_gen_eq_sigma, one_mul]⟩

private theorem posLe_one_sigma_zero_mul_one_three :
    PosLe (1 : BraidGroup 3) (sigma (0 : Fin 2) * sigma 1) ∧
      (1 : BraidGroup 3) ≠ sigma (0 : Fin 2) * sigma 1 := by
  refine ⟨posLe_trans (one_posLe_sigma (0 : Fin 2)) (posLe_mul_sigma _ 1), fun heq ↦ ?_⟩
  have hgen : (1 : ArtinMonoid (CoxeterMatrix.A 2)) =
      ArtinMonoid.gen (CoxeterMatrix.A 2) (0 : Fin 2) *
        ArtinMonoid.gen (CoxeterMatrix.A 2) 1 := by
    apply TauCeti.BraidGroup.toBraidGroup_injective 3
    rw [map_one, map_mul, toArtinGroup_gen_eq_sigma, toArtinGroup_gen_eq_sigma]
    exact heq
  have hlen := congrArg (ArtinMonoid.wordLen (CoxeterMatrix.A 2)) hgen
  rw [ArtinMonoid.wordLen_one, ArtinMonoid.wordLen_mul,
    ArtinMonoid.wordLen_gen, ArtinMonoid.wordLen_gen] at hlen
  omega

/-- Every prefix vertex of a braid word `w` lies in the positive-braid interval `[z₁, z₂]`. -/
def InInterval {n : ℕ} (z₁ z₂ : BraidGroup n) (w : BraidWord n) : Prop :=
  ∀ u : BraidWord n, u <+: w → PosLe z₁ (BraidWord.toBraid u) ∧ PosLe (BraidWord.toBraid u) z₂

/-- Unfolding characterization of `InInterval`. -/
theorem inInterval_iff {n : ℕ} {z₁ z₂ : BraidGroup n} {w : BraidWord n} :
    InInterval z₁ z₂ w ↔
      ∀ u : BraidWord n, u <+: w →
        PosLe z₁ (BraidWord.toBraid u) ∧ PosLe (BraidWord.toBraid u) z₂ := Iff.rfl

/-- The empty word lies in `[z₁, z₂]` if and only if `1` lies in `[z₁, z₂]`. -/
theorem inInterval_nil_iff {n : ℕ} {z₁ z₂ : BraidGroup n} :
    InInterval z₁ z₂ ([] : BraidWord n) ↔ PosLe z₁ 1 ∧ PosLe 1 z₂ := by
  constructor
  · intro h
    simpa only [BraidWord.toBraid_nil] using h [] List.prefix_rfl
  · intro h u hu
    rw [List.prefix_nil] at hu
    subst hu
    simpa only [BraidWord.toBraid_nil] using h

/-- Enlarging the bounding endpoints preserves `InInterval`. -/
theorem inInterval_mono {n : ℕ} {z₁ z₁' z₂ z₂' : BraidGroup n} {w : BraidWord n}
    (h₁ : PosLe z₁' z₁) (h₂ : PosLe z₂ z₂') (hw : InInterval z₁ z₂ w) :
    InInterval z₁' z₂' w := fun u hu ↦
  let ⟨hlo, hhi⟩ := hw u hu
  ⟨posLe_trans h₁ hlo, posLe_trans hhi h₂⟩

/-- Every prefix of a word in `[z₁, z₂]` also lies in `[z₁, z₂]`. -/
theorem inInterval_of_prefix {n : ℕ} {z₁ z₂ : BraidGroup n} {u w : BraidWord n}
    (hu : u <+: w) (hw : InInterval z₁ z₂ w) : InInterval z₁ z₂ u :=
  fun v hv ↦ hw v (hv.trans hu)

private lemma prefix_append_cases {α : Type*} {u w₁ w₂ : List α} (h : u <+: w₁ ++ w₂) :
    u <+: w₁ ∨ ∃ v, v <+: w₂ ∧ u = w₁ ++ v := by
  induction w₁ generalizing u with
  | nil => exact Or.inr ⟨u, h, rfl⟩
  | cons a t ih =>
    cases u with
    | nil => exact Or.inl List.nil_prefix
    | cons b u' =>
      rw [List.cons_append, List.cons_prefix_cons] at h
      rcases h with ⟨rfl, h'⟩
      rcases ih h' with h1 | ⟨v, hv, rfl⟩
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
      · exact Or.inr ⟨v, hv, rfl⟩

/-- `InInterval` decomposes cleanly across word concatenation. -/
theorem inInterval_append_iff {n : ℕ} {z₁ z₂ : BraidGroup n} {w₁ w₂ : BraidWord n} :
    InInterval z₁ z₂ (w₁ ++ w₂) ↔
      InInterval z₁ z₂ w₁ ∧
        InInterval ((BraidWord.toBraid w₁)⁻¹ * z₁) ((BraidWord.toBraid w₁)⁻¹ * z₂) w₂ := by
  constructor
  · intro h
    refine ⟨inInterval_of_prefix (List.prefix_append w₁ w₂) h, fun v hv ↦ ?_⟩
    have hpre : w₁ ++ v <+: w₁ ++ w₂ := (List.prefix_append_right_inj w₁).mpr hv
    have ⟨h1, h2⟩ := h (w₁ ++ v) hpre
    rw [BraidWord.toBraid_append] at h1 h2
    refine ⟨?_, ?_⟩
    · rwa [← posLe_mul_left_iff (BraidWord.toBraid w₁), mul_inv_cancel_left]
    · rwa [← posLe_mul_left_iff (BraidWord.toBraid w₁), mul_inv_cancel_left]
  · rintro ⟨h1, h2⟩ u hu
    rcases prefix_append_cases hu with hu1 | ⟨v, hv, rfl⟩
    · exact h1 u hu1
    · have ⟨hv1, hv2⟩ := h2 v hv
      rw [BraidWord.toBraid_append]
      exact ⟨by
          simpa [mul_inv_cancel_left] using (posLe_mul_left_iff (BraidWord.toBraid w₁) _ _).mpr hv1,
        by
          simpa [mul_inv_cancel_left] using
            (posLe_mul_left_iff (BraidWord.toBraid w₁) _ _).mpr hv2⟩

private theorem inInterval_sigma_zero_one_three :
    InInterval (1 : BraidGroup 3) (sigma (0 : Fin 2) * sigma 1)
      ([(0, 1), (1, 1)] : BraidWord 3) := by
  intro u hu
  rcases u with _ | ⟨x₁, t₁⟩
  · rw [BraidWord.toBraid_nil]
    exact ⟨posLe_refl 1, posLe_trans (one_posLe_sigma (0 : Fin 2)) (posLe_mul_sigma _ 1)⟩
  · rw [List.cons_prefix_cons] at hu
    rcases hu with ⟨rfl, ht₁⟩
    rcases t₁ with _ | ⟨x₂, t₂⟩
    · simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, Units.val_one, zpow_one, mul_one]
      exact ⟨one_posLe_sigma (n := 3) (0 : Fin 2), posLe_mul_sigma (n := 3) _ (1 : Fin 2)⟩
    · rw [List.cons_prefix_cons, List.prefix_nil] at ht₁
      rcases ht₁ with ⟨rfl, rfl⟩
      simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, Units.val_one, zpow_one, mul_one]
      exact ⟨posLe_trans (one_posLe_sigma (n := 3) (0 : Fin 2))
        (posLe_mul_sigma (n := 3) _ (1 : Fin 2)), posLe_refl _⟩

private lemma deltaSq_mul_letter_mem {n : ℕ} (x : Fin (n - 1) × ℤˣ) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) *
          sigma x.fst ^ (x.snd : ℤ) =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta
  rcases Int.units_eq_one_or x.snd with h1 | hm1
  · refine ⟨posDelta ^ 2 * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, ?_⟩
    rw [h1, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
  · rcases ArtinMonoid.rightDvd_simpleLift_of_isLongest
      (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n)
      (ArtinMonoid.gen_mem_simpleElements (TauCeti.permCoxeterSystem n) x.fst) with
      ⟨p, hp⟩
    refine ⟨posDelta * p, ?_⟩
    rw [hm1, Units.val_neg, Units.val_one, zpow_neg_one, sq, map_mul, map_mul]
    have hp' := congrArg (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))) hp
    rw [map_mul, toArtinGroup_gen_eq_sigma] at hp'
    calc ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta * (sigma x.fst)⁻¹
        = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p * sigma x.fst) *
            (sigma x.fst)⁻¹ := by rw [hp']
      _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p := by group

private lemma letter_inv_mul_deltaSq_mem {n : ℕ} (x : Fin (n - 1) × ℤˣ) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      (sigma x.fst ^ (x.snd : ℤ))⁻¹ *
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta
  have hc : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) *
        (sigma x.fst ^ (x.snd : ℤ))⁻¹ =
      (sigma x.fst ^ (x.snd : ℤ))⁻¹ *
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) := by
    rw [map_pow, ← ArtinGroup.simpleLift_def]
    exact (ArtinGroup.commute_simpleLift_sq_of_isLongest
      (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n) (sigma x.fst ^ (x.snd : ℤ))⁻¹).eq
  rw [← hc]
  have hneg := deltaSq_mul_letter_mem (n := n) (x.fst, -x.snd)
  simpa only [Units.val_neg, zpow_neg] using hneg

private lemma deltaSq_pow_mul_toBraid {n : ℕ} (u : BraidWord n) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    let c := ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2)
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      c ^ u.length * BraidWord.toBraid u =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta c
  induction u with
  | nil => exact ⟨1, by simp⟩
  | cons x t ih =>
    rcases deltaSq_mul_letter_mem x with ⟨a₁, ha₁⟩
    rcases ih with ⟨a₂, ha₂⟩
    refine ⟨a₁ * a₂, ?_⟩
    rw [map_mul, ← ha₁, ← ha₂, List.length_cons, pow_succ', BraidWord.toBraid_cons]
    have hcomm : c ^ t.length * sigma x.fst ^ (x.snd : ℤ) =
        sigma x.fst ^ (x.snd : ℤ) * c ^ t.length := by
      have hc : Commute c (sigma x.fst ^ (x.snd : ℤ)) := by
        dsimp only [c]
        rw [map_pow, ← ArtinGroup.simpleLift_def]
        exact ArtinGroup.commute_simpleLift_sq_of_isLongest
          (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n) (sigma x.fst ^ (x.snd : ℤ))
      exact (hc.pow_left t.length).eq
    calc c * c ^ t.length * (sigma x.fst ^ (x.snd : ℤ) * BraidWord.toBraid t)
        = c * (c ^ t.length * sigma x.fst ^ (x.snd : ℤ)) * BraidWord.toBraid t := by group
      _ = c * (sigma x.fst ^ (x.snd : ℤ) * c ^ t.length) * BraidWord.toBraid t := by rw [hcomm]
      _ = c * sigma x.fst ^ (x.snd : ℤ) * (c ^ t.length * BraidWord.toBraid t) := by group

private lemma toBraid_inv_mul_deltaSq_pow {n : ℕ} (u : BraidWord n) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    let c := ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2)
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      (BraidWord.toBraid u)⁻¹ * c ^ u.length =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta c
  induction u with
  | nil => exact ⟨1, by simp⟩
  | cons x t ih =>
    rcases letter_inv_mul_deltaSq_mem x with ⟨a₁, ha₁⟩
    rcases ih with ⟨a₂, ha₂⟩
    refine ⟨a₂ * a₁, ?_⟩
    rw [map_mul, ← ha₁, ← ha₂, List.length_cons, pow_succ, BraidWord.toBraid_cons, mul_inv_rev]
    have hcomm : (sigma x.fst ^ (x.snd : ℤ))⁻¹ * c ^ t.length =
        c ^ t.length * (sigma x.fst ^ (x.snd : ℤ))⁻¹ := by
      have hc : Commute c (sigma x.fst ^ (x.snd : ℤ))⁻¹ := by
        dsimp only [c]
        rw [map_pow, ← ArtinGroup.simpleLift_def]
        exact ArtinGroup.commute_simpleLift_sq_of_isLongest
          (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n) (sigma x.fst ^ (x.snd : ℤ))⁻¹
      exact (hc.pow_left t.length).eq.symm
    calc (BraidWord.toBraid t)⁻¹ * (sigma x.fst ^ (x.snd : ℤ))⁻¹ * (c ^ t.length * c)
        = (BraidWord.toBraid t)⁻¹ * ((sigma x.fst ^ (x.snd : ℤ))⁻¹ * c ^ t.length) * c := by group
      _ = (BraidWord.toBraid t)⁻¹ * (c ^ t.length * (sigma x.fst ^ (x.snd : ℤ))⁻¹) * c := by
          rw [hcomm]
      _ = (BraidWord.toBraid t)⁻¹ * c ^ t.length * ((sigma x.fst ^ (x.snd : ℤ))⁻¹ * c) := by group

/-- Every braid word `w` has all prefix vertices bounded in some positive-braid interval. -/
theorem exists_inInterval {n : ℕ} (w : BraidWord n) :
    ∃ z₁ z₂ : BraidGroup n, InInterval z₁ z₂ w := by
  let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
  let c := ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2)
  refine ⟨(c ^ w.length)⁻¹, c ^ w.length, fun u hu ↦ ?_⟩
  have hlen : u.length ≤ w.length := hu.length_le
  have hsub : w.length - u.length + u.length = w.length := Nat.sub_add_cancel hlen
  constructor
  · rcases deltaSq_pow_mul_toBraid u with ⟨a, ha⟩
    refine ⟨(posDelta ^ 2) ^ (w.length - u.length) * a, ?_⟩
    rw [map_mul, map_pow, ← ha]
    have hpow : c ^ w.length = c ^ (w.length - u.length) * c ^ u.length := by
      rw [← pow_add, hsub]
    calc BraidWord.toBraid u
        = (c ^ w.length)⁻¹ * (c ^ w.length * BraidWord.toBraid u) := by group
      _ = (c ^ w.length)⁻¹ *
            (c ^ (w.length - u.length) * (c ^ u.length * BraidWord.toBraid u)) := by
          rw [hpow, mul_assoc]
  · rcases toBraid_inv_mul_deltaSq_pow u with ⟨a, ha⟩
    refine ⟨a * (posDelta ^ 2) ^ (w.length - u.length), ?_⟩
    rw [map_mul, map_pow, ← ha]
    have hpow : c ^ w.length = c ^ u.length * c ^ (w.length - u.length) := by
      rw [← pow_add, Nat.add_comm, hsub]
    calc c ^ w.length
        = BraidWord.toBraid u * ((BraidWord.toBraid u)⁻¹ * c ^ w.length) := by group
      _ = BraidWord.toBraid u *
            ((BraidWord.toBraid u)⁻¹ * c ^ u.length * c ^ (w.length - u.length)) := by
          rw [hpow]; group

private noncomputable def posBall (n : ℕ) :
    ℕ → Finset (ArtinMonoid (CoxeterMatrix.A (n - 1)))
  | 0 => {1}
  | k + 1 =>
    letI := Classical.decEq (ArtinMonoid (CoxeterMatrix.A (n - 1)))
    posBall n k ∪ (posBall n k).biUnion fun x ↦
      Finset.univ.image fun i : Fin (n - 1) ↦ x * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i

private lemma posBall_mono {n : ℕ} {k m : ℕ} (h : k ≤ m) :
    posBall n k ⊆ posBall n m := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; exact Finset.Subset.rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by
        classical
        exact Finset.subset_union_left)

private lemma mem_posBall_of_wordLen_le {n : ℕ} :
    ∀ {k : ℕ} {a : ArtinMonoid (CoxeterMatrix.A (n - 1))},
      ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) a ≤ k → a ∈ posBall n k := by
  intro k a ha
  obtain ⟨w, rfl⟩ := ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (n - 1)) a
  rw [ArtinMonoid.wordLen_ofWord] at ha
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    exact posBall_mono (Nat.zero_le k) (by simp [posBall])
  | append_singleton w' i ih =>
    rw [List.length_append, List.length_singleton] at ha
    cases k with
    | zero => omega
    | succ k' =>
      have hw' : ArtinMonoid.ofWord (CoxeterMatrix.A (n - 1)) w' ∈ posBall n k' :=
        ih (by omega)
      rw [ArtinMonoid.ofWord_append, ArtinMonoid.ofWord_singleton]
      classical
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hw', ?_⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- Every positive-braid interval `{y | PosLe z₁ y ∧ PosLe y z₂}` is finite. -/
theorem finite_interval {n : ℕ} (z₁ z₂ : BraidGroup n) :
    {y : BraidGroup n | PosLe z₁ y ∧ PosLe y z₂}.Finite := by
  classical
  by_cases h : PosLe z₁ z₂
  · rcases h with ⟨d, hd⟩
    let F : Finset (BraidGroup n) :=
      (posBall n (ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) d)).image
        fun a ↦ z₁ * ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a
    refine F.finite_toSet.subset fun y ⟨h1, h2⟩ ↦ ?_
    rcases h1 with ⟨a, rfl⟩
    rcases h2 with ⟨b, hb⟩
    have hab : a * b = d := by
      apply TauCeti.BraidGroup.toBraidGroup_injective n
      apply mul_left_cancel (a := z₁)
      rw [map_mul, ← mul_assoc, ← hb, hd]
    have hlen : ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) a ≤
        ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) d := by
      rw [← hab, ArtinMonoid.wordLen_mul]
      exact Nat.le_add_right _ _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, mem_posBall_of_wordLen_le hlen, rfl⟩)
  · exact Set.finite_empty.subset fun _ ⟨h1, h2⟩ ↦ absurd (posLe_trans h1 h2) h

/-! ### 2. Mirror-Reflection Order-Reversing Duality -/

private lemma mirror_toArtinGroup {n : ℕ}
    (a : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    BraidGroup.mirror (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a) =
      (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
        (ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a))⁻¹ := by
  induction a using ArtinMonoid.gen_induction_on with
  | gen i =>
    rw [ArtinMonoid.reverseSymm_gen, toArtinGroup_gen_eq_sigma, BraidGroup.mirror_sigma]
  | one =>
    rw [ArtinMonoid.reverseSymm_one, map_one, map_one, inv_one]
  | mul x y hx hy =>
    rw [ArtinMonoid.reverseSymm_mul, map_mul, map_mul, hx, hy, map_mul, mul_inv_rev]

private lemma posLe_mirror_iff {n : ℕ} {x y : BraidGroup n} :
    PosLe (BraidGroup.mirror y) (BraidGroup.mirror x) ↔ PosLe x y := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a, ?_⟩
    have h1 := congrArg BraidGroup.mirror ha
    rw [BraidGroup.mirror_mirror, map_mul, BraidGroup.mirror_mirror, mirror_toArtinGroup] at h1
    exact eq_mul_of_mul_inv_eq h1.symm
  · rintro ⟨a, rfl⟩
    refine ⟨ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a, ?_⟩
    rw [map_mul, mirror_toArtinGroup, mul_assoc, inv_mul_cancel, mul_one]

private lemma inInterval_mirror_iff {n : ℕ} {z₁ z₂ : BraidGroup n} {w : BraidWord n} :
    InInterval (BraidGroup.mirror z₂) (BraidGroup.mirror z₁) (BraidWord.mirror w) ↔
      InInterval z₁ z₂ w := by
  constructor
  · intro h u hu
    have hnu : BraidWord.mirror u <+: BraidWord.mirror w := by
      rw [BraidWord.mirror_def, BraidWord.mirror_def]
      exact hu.map _
    have ⟨h1, h2⟩ := h (BraidWord.mirror u) hnu
    rw [BraidWord.toBraid_mirror] at h1 h2
    exact ⟨posLe_mirror_iff.mp h2, posLe_mirror_iff.mp h1⟩
  · intro h u' hu'
    have htake : u' = (BraidWord.mirror w).take u'.length := List.prefix_iff_eq_take.mp hu'
    let u : BraidWord n := w.take u'.length
    have hu : u <+: w := List.take_prefix _ _
    have hu'_eq : u' = BraidWord.mirror u := by
      dsimp only [u]
      rw [BraidWord.mirror_def, List.map_take, ← BraidWord.mirror_def]
      exact htake
    have ⟨h1, h2⟩ := h u hu
    rw [hu'_eq, BraidWord.toBraid_mirror]
    exact ⟨posLe_mirror_iff.mpr h2, posLe_mirror_iff.mpr h1⟩

/-! ### 3. Dehornoy Handles and Handle Reduction -/

/-- A braid word `h` is a `σᵢ`-handle if `h = σᵢ^ε · v · σᵢ^(-ε)` where every letter of `v` has
crossing index strictly greater than `i`. -/
def IsHandleAt {n : ℕ} (i : Fin (n - 1)) (h : BraidWord n) : Prop :=
  ∃ (ε : ℤˣ) (v : BraidWord n), h = (i, ε) :: v ++ [(i, -ε)] ∧ ∀ x ∈ v, i < x.fst

/-- Unfolding characterization of `IsHandleAt`. -/
theorem isHandleAt_iff {n : ℕ} {i : Fin (n - 1)} {h : BraidWord n} :
    IsHandleAt i h ↔
      ∃ (ε : ℤˣ) (v : BraidWord n), h = (i, ε) :: v ++ [(i, -ε)] ∧ ∀ x ∈ v, i < x.fst := Iff.rfl

/-- Constructing a `σᵢ`-handle from outer sign `ε` and an interior word `v` of letters strictly
above `i`. -/
theorem isHandleAt_mk {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst) :
    IsHandleAt i ((i, ε) :: v ++ [(i, -ε)]) :=
  ⟨ε, v, rfl, hgt⟩

/-- Every `σᵢ`-handle has length at least `2`. -/
theorem two_le_length_of_isHandleAt {n : ℕ} {i : Fin (n - 1)} {h : BraidWord n}
    (hh : IsHandleAt i h) : 2 ≤ h.length := by
  rcases hh with ⟨_, _, rfl, _⟩
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]
  omega

/-- Every letter of a `σᵢ`-handle has crossing index at least `i`. -/
theorem le_fst_of_mem_of_isHandleAt {n : ℕ} {i : Fin (n - 1)} {h : BraidWord n}
    (hh : IsHandleAt i h) : ∀ x ∈ h, i ≤ x.fst := by
  rcases hh with ⟨ε, v, rfl, hgt⟩
  intro x hx
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hxv | rfl
  · exact le_rfl
  · exact le_of_lt (hgt x hxv)
  · exact le_rfl

/-- The empty word is not a `σᵢ`-handle. -/
@[simp]
theorem not_isHandleAt_nil {n : ℕ} (i : Fin (n - 1)) : ¬ IsHandleAt i ([] : BraidWord n) :=
  fun hh ↦ by have := two_le_length_of_isHandleAt hh; simp at this

/-- A one-letter word is not a `σᵢ`-handle. -/
@[simp]
theorem not_isHandleAt_singleton {n : ℕ} (i : Fin (n - 1)) (x : Fin (n - 1) × ℤˣ) :
    ¬ IsHandleAt i [x] :=
  fun hh ↦ by have := two_le_length_of_isHandleAt hh; simp at this

private theorem isHandleAt_zero_three :
    IsHandleAt (0 : Fin 2) ([(0, 1), (1, 1), (0, -1)] : BraidWord 3) :=
  isHandleAt_mk (n := 3) (0 : Fin 2) 1 (v := [(1, 1)]) fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    decide

/-- A braid word `w` is handle-free if it contains no `σᵢ`-handle as a contiguous subword for any
index `i`. -/
def HandleFree {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ (p h q : BraidWord n) (i : Fin (n - 1)), w = p ++ h ++ q → ¬ IsHandleAt i h

/-- Unfolding characterization of `HandleFree`. -/
theorem handleFree_iff {n : ℕ} {w : BraidWord n} :
    HandleFree w ↔
      ∀ (p h q : BraidWord n) (i : Fin (n - 1)), w = p ++ h ++ q → ¬ IsHandleAt i h := Iff.rfl

/-- The empty word is handle-free. -/
@[simp]
theorem handleFree_nil {n : ℕ} : HandleFree ([] : BraidWord n) := by
  rintro p h q i heq hh
  have hlen := congrArg List.length heq
  have h2 := two_le_length_of_isHandleAt hh
  simp only [List.length_nil, List.length_append] at hlen
  omega

/-- Every one-letter braid word is handle-free. -/
@[simp]
theorem handleFree_singleton {n : ℕ} (x : Fin (n - 1) × ℤˣ) :
    HandleFree ([x] : BraidWord n) := by
  rintro p h q i heq hh
  have hlen := congrArg List.length heq
  have h2 := two_le_length_of_isHandleAt hh
  simp only [List.length_singleton, List.length_append] at hlen
  omega

/-- Every contiguous subword of a handle-free word is handle-free. -/
theorem handleFree_of_subword {n : ℕ} {p u q : BraidWord n}
    (hw : HandleFree (p ++ u ++ q)) : HandleFree u := by
  rintro p' h q' i rfl hh
  exact hw (p ++ p') h (q' ++ q) i (by simp only [List.append_assoc]) hh

/-- Every prefix of a handle-free word is handle-free. -/
theorem handleFree_of_prefix {n : ℕ} {u w : BraidWord n}
    (hu : u <+: w) (hw : HandleFree w) : HandleFree u := by
  rcases hu with ⟨q, rfl⟩
  exact handleFree_of_subword (p := []) (q := q) (by simpa only [List.nil_append] using hw)

/-- Every suffix of a handle-free word is handle-free. -/
theorem handleFree_of_suffix {n : ℕ} {u w : BraidWord n}
    (hu : u <:+ w) (hw : HandleFree w) : HandleFree u := by
  rcases hu with ⟨p, rfl⟩
  exact handleFree_of_subword (p := p) (q := []) (by simpa only [List.append_nil] using hw)

/-- Any braid word in which all letters share the same crossing sign is handle-free. -/
theorem handleFree_of_const_sign {n : ℕ} {w : BraidWord n} {δ : ℤˣ}
    (hsign : ∀ x ∈ w, x.snd = δ) : HandleFree w := by
  rintro p h q i rfl ⟨ε, v, rfl, _⟩
  have h1 : ε = δ := hsign (i, ε) (by simp)
  have h2 : -ε = δ := hsign (i, -ε) (by simp)
  rw [h1] at h2
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp at h2

private theorem handleFree_sigma_zero_one_three :
    HandleFree ([(0, 1), (1, 1)] : BraidWord 3) :=
  handleFree_of_const_sign (δ := 1) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

private lemma split_first_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ v q : List α, l = v ++ a :: q ∧ a ∉ v := by
  classical
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa; exact ⟨[], t, rfl, List.not_mem_nil⟩
    · rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hxa
      · obtain ⟨v, q, rfl, hv⟩ := ih ht
        exact ⟨x :: v, q, rfl, fun hm ↦
          (List.mem_cons.mp hm).elim (fun h' ↦ hxa h'.symm) hv⟩

private lemma exists_handle_of_first_sign {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {t : BraidWord n}
    (hle_t : ∀ y ∈ t, i ≤ y.fst) (hneg_mem : (i, -ε) ∈ t) (hsame : (i, ε) ∉ t) :
    ∃ (p h q : BraidWord n), (i, ε) :: t = p ++ h ++ q ∧ IsHandleAt i h := by
  obtain ⟨v, q, ht_eq, hv_not⟩ := split_first_mem hneg_mem
  refine ⟨[], (i, ε) :: v ++ [(i, -ε)], q, by simp [ht_eq], isHandleAt_mk i ε fun y hy ↦ ?_⟩
  have hy_t : y ∈ t := by rw [ht_eq]; exact List.mem_append_left _ hy
  refine lt_of_le_of_ne (hle_t y hy_t) fun heq ↦ ?_
  rcases y with ⟨y1, y2⟩
  dsimp only at heq; subst y1
  rcases Int.units_eq_one_or y2 with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl
  · exact hsame hy_t
  · exact hv_not (by simpa using hy)
  · exact hv_not hy
  · exact hsame hy_t

/-- If every letter of `w` has index at least `i` and both `(i, 1)` and `(i, -1)` occur in `w`,
then `w` contains a `σᵢ`-handle. -/
theorem exists_handle_of_both_signs {n : ℕ} {i : Fin (n - 1)} {w : BraidWord n}
    (hle : ∀ x ∈ w, i ≤ x.fst) (hp : (i, (1 : ℤˣ)) ∈ w) (hm : (i, (-1 : ℤˣ)) ∈ w) :
    ∃ (p h q : BraidWord n), w = p ++ h ++ q ∧ IsHandleAt i h := by
  induction w with
  | nil => simp at hp
  | cons x t ih =>
    have hle_t : ∀ y ∈ t, i ≤ y.fst := fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    by_cases hxi : x.fst = i
    · rcases x with ⟨x1, ε⟩
      dsimp only at hxi; subst x1
      have hneg_mem : (i, -ε) ∈ t := by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact (List.mem_cons.mp hm).resolve_left (by simp)
        · simpa using (List.mem_cons.mp hp).resolve_left (by simp)
      by_cases hsame : (i, ε) ∈ t
      · have hp' : (i, (1 : ℤˣ)) ∈ t := by
          rcases Int.units_eq_one_or ε with rfl | rfl
          · exact hsame
          · simpa using hneg_mem
        have hm' : (i, (-1 : ℤˣ)) ∈ t := by
          rcases Int.units_eq_one_or ε with rfl | rfl
          · exact hneg_mem
          · exact hsame
        obtain ⟨p, h, q, ht_eq, hh⟩ := ih hle_t hp' hm'
        exact ⟨(i, ε) :: p, h, q, by simp [ht_eq], hh⟩
      · exact exists_handle_of_first_sign hle_t hneg_mem hsame
    · have hp' : (i, (1 : ℤˣ)) ∈ t :=
        (List.mem_cons.mp hp).resolve_left fun h ↦ hxi (congrArg Prod.fst h.symm)
      have hm' : (i, (-1 : ℤˣ)) ∈ t :=
        (List.mem_cons.mp hm).resolve_left fun h ↦ hxi (congrArg Prod.fst h.symm)
      obtain ⟨p, h, q, ht_eq, hh⟩ := ih hle_t hp' hm'
      exact ⟨x :: p, h, q, by simp [ht_eq], hh⟩

/-- Single-letter replacement in Dehornoy handle reduction of a `σᵢ`-handle with outer sign `ε`:
adjacent letters `(i + 1, η)` expand to `[(i + 1, -ε), (i, η), (i + 1, ε)]`, while distant letters
are unchanged. -/
def reduceLetter {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (x : Fin (n - 1) × ℤˣ) : BraidWord n :=
  if (x.fst : ℕ) = (i : ℕ) + 1 then [(x.fst, -ε), (i, x.snd), (x.fst, ε)] else [x]

/-- Adjacent letters `(j, η)` with `(j : ℕ) = (i : ℕ) + 1` expand under `reduceLetter i ε` to
`[(j, -ε), (i, η), (j, ε)]`. -/
theorem reduceLetter_of_eq_add_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    {x : Fin (n - 1) × ℤˣ} (hadj : (x.fst : ℕ) = (i : ℕ) + 1) :
    reduceLetter i ε x = [(x.fst, -ε), (i, x.snd), (x.fst, ε)] := by
  simp only [reduceLetter, hadj, ↓reduceIte]

/-- Non-adjacent letters are left unchanged by `reduceLetter i ε`. -/
theorem reduceLetter_of_ne_add_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    {x : Fin (n - 1) × ℤˣ} (hne : (x.fst : ℕ) ≠ (i : ℕ) + 1) :
    reduceLetter i ε x = [x] := by
  simp only [reduceLetter, hne, ↓reduceIte]

/-- Handle reduction of the interior word `v` of a `σᵢ`-handle `σᵢ^ε · v · σᵢ^(-ε)`. -/
def reduceBody {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : BraidWord n :=
  v.flatMap (reduceLetter i ε)

/-- `reduceBody` on the empty word is empty. -/
@[simp, grind =]
theorem reduceBody_nil {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    reduceBody i ε ([] : BraidWord n) = [] := by
  rfl

/-- `reduceBody` distributes over `List.cons`. -/
@[simp, grind =]
theorem reduceBody_cons {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (x : Fin (n - 1) × ℤˣ) (v : BraidWord n) :
    reduceBody i ε (x :: v) = reduceLetter i ε x ++ reduceBody i ε v := by
  exact List.flatMap_cons

/-- `reduceBody` on a one-letter word agrees with `reduceLetter`. -/
@[grind =]
theorem reduceBody_singleton {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (x : Fin (n - 1) × ℤˣ) :
    reduceBody i ε [x] = reduceLetter i ε x := by
  exact List.flatMap_singleton _ _

/-- `reduceBody` distributes over `List.append`. -/
@[simp, grind =]
theorem reduceBody_append {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v₁ v₂ : BraidWord n) :
    reduceBody i ε (v₁ ++ v₂) = reduceBody i ε v₁ ++ reduceBody i ε v₂ := by
  exact List.flatMap_append

/-- A letter belongs to `reduceBody i ε v` if and only if it belongs to `reduceLetter i ε x` for
some letter `x ∈ v`. -/
theorem mem_reduceBody_iff {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    {y : Fin (n - 1) × ℤˣ} :
    y ∈ reduceBody i ε v ↔ ∃ x ∈ v, y ∈ reduceLetter i ε x := by
  exact List.mem_flatMap

private lemma mirror_reduceLetter {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (x : Fin (n - 1) × ℤˣ) :
    BraidWord.mirror (reduceLetter i ε x) = reduceLetter i (-ε) (x.fst, -x.snd) := by
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · rw [reduceLetter_of_eq_add_one i ε hadj,
      reduceLetter_of_eq_add_one i (-ε) (x := (x.fst, -x.snd)) hadj]
    simp
  · rw [reduceLetter_of_ne_add_one i ε hadj,
      reduceLetter_of_ne_add_one i (-ε) (x := (x.fst, -x.snd)) hadj]
    simp

private lemma mirror_reduceBody {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    BraidWord.mirror (reduceBody i ε v) = reduceBody i (-ε) (BraidWord.mirror v) := by
  induction v with
  | nil => simp
  | cons x t ih =>
    simp only [BraidWord.mirror_cons, reduceBody_cons, BraidWord.mirror_append]
    exact congrArg₂ (· ++ ·) (mirror_reduceLetter i ε x) ih

/-- Every letter of `reduceBody i ε v` has index at least `i` when every letter of `v` has index
at least `i`. -/
theorem le_fst_of_mem_reduceBody {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    (hle : ∀ x ∈ v, i ≤ x.fst) : ∀ y ∈ reduceBody i ε v, i ≤ y.fst := by
  intro y hy
  rcases mem_reduceBody_iff.mp hy with ⟨x, hxv, hyx⟩
  have hx : i ≤ x.fst := hle x hxv
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · rw [reduceLetter_of_eq_add_one i ε hadj] at hyx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
    rcases hyx with rfl | rfl | rfl
    · exact hx
    · exact le_rfl
    · exact hx
  · rw [reduceLetter_of_ne_add_one i ε hadj, List.mem_singleton] at hyx
    subst hyx
    exact hx

private lemma toBraid_reduceLetter_adj {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ)
    {x : Fin (n - 1) × ℤˣ} (hadj : (x.fst : ℕ) = (i : ℕ) + 1) :
    BraidWord.toBraid (reduceLetter i ε x) =
      sigma i ^ (ε : ℤ) * sigma x.fst ^ (x.snd : ℤ) * (sigma i ^ (ε : ℤ))⁻¹ := by
  rw [reduceLetter_of_eq_add_one i ε hadj]
  have hbr := TauCeti.BraidGroup.sigma_braid (Or.inl hadj.symm)
  have hpos1 : (sigma x.fst)⁻¹ * sigma i * sigma x.fst = sigma i * sigma x.fst * (sigma i)⁻¹ := by
    apply mul_left_cancel (a := sigma x.fst)
    apply mul_right_cancel (b := sigma i)
    calc sigma x.fst * ((sigma x.fst)⁻¹ * sigma i * sigma x.fst) * sigma i
        = sigma i * sigma x.fst * sigma i := by group
      _ = sigma x.fst * sigma i * sigma x.fst := hbr
      _ = sigma x.fst * (sigma i * sigma x.fst * (sigma i)⁻¹) * sigma i := by group
  have hneg1 : sigma x.fst * sigma i * (sigma x.fst)⁻¹ = (sigma i)⁻¹ * sigma x.fst * sigma i := by
    apply mul_left_cancel (a := sigma i)
    apply mul_right_cancel (b := sigma x.fst)
    calc sigma i * (sigma x.fst * sigma i * (sigma x.fst)⁻¹) * sigma x.fst
        = sigma i * sigma x.fst * sigma i := by group
      _ = sigma x.fst * sigma i * sigma x.fst := hbr
      _ = sigma i * ((sigma i)⁻¹ * sigma x.fst * sigma i) * sigma x.fst := by group
  simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or x.snd with h2 | h2 <;>
    rw [h2] <;> simp only [Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, neg_neg, inv_inv]
  · rw [← mul_assoc]; exact hpos1
  · have hinv := congrArg Inv.inv hpos1
    calc (sigma x.fst)⁻¹ * ((sigma i)⁻¹ * sigma x.fst)
        = ((sigma x.fst)⁻¹ * sigma i * sigma x.fst)⁻¹ := by group
      _ = (sigma i * sigma x.fst * (sigma i)⁻¹)⁻¹ := hinv
      _ = sigma i * (sigma x.fst)⁻¹ * (sigma i)⁻¹ := by group
  · rw [← mul_assoc]; exact hneg1
  · have hinv := congrArg Inv.inv hneg1
    calc sigma x.fst * ((sigma i)⁻¹ * (sigma x.fst)⁻¹)
        = (sigma x.fst * sigma i * (sigma x.fst)⁻¹)⁻¹ := by group
      _ = ((sigma i)⁻¹ * sigma x.fst * sigma i)⁻¹ := hinv
      _ = (sigma i)⁻¹ * (sigma x.fst)⁻¹ * sigma i := by group

/-- Single-letter handle reduction conjugates `sigma x.fst ^ (x.snd : ℤ)` by `sigma i ^ (ε : ℤ)`
whenever `i < x.fst`. -/
theorem toBraid_reduceLetter {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ) {x : Fin (n - 1) × ℤˣ}
    (hgt : i < x.fst) :
    BraidWord.toBraid (reduceLetter i ε x) =
      sigma i ^ (ε : ℤ) * sigma x.fst ^ (x.snd : ℤ) * (sigma i ^ (ε : ℤ))⁻¹ := by
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · exact toBraid_reduceLetter_adj ε hadj
  · rw [reduceLetter_of_ne_add_one i ε hadj]
    have hfar : (i : ℕ) + 2 ≤ (x.fst : ℕ) := by
      have : (i : ℕ) < (x.fst : ℕ) := hgt
      omega
    have hcomm := TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hfar)
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
    have hcomm_z : sigma i ^ (ε : ℤ) * sigma x.fst ^ (x.snd : ℤ) =
        sigma x.fst ^ (x.snd : ℤ) * sigma i ^ (ε : ℤ) :=
      (Commute.zpow_zpow hcomm (ε : ℤ) (x.snd : ℤ)).eq
    rw [hcomm_z, mul_inv_cancel_right]

/-- Handle reduction preserves the braid group element of a `σᵢ`-handle. -/
theorem toBraid_reduceBody {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ) {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst) :
    BraidWord.toBraid (reduceBody i ε v) =
      sigma i ^ (ε : ℤ) * BraidWord.toBraid v * (sigma i ^ (ε : ℤ))⁻¹ := by
  induction v with
  | nil => simp
  | cons x t ih =>
    rw [reduceBody_cons, BraidWord.toBraid_append,
      toBraid_reduceLetter ε (hgt x List.mem_cons_self),
      ih (fun y hy ↦ hgt y (List.mem_cons_of_mem _ hy)), BraidWord.toBraid_cons]
    group

/-- Handle reduction preserves the braid of the full handle `(i, ε) :: v ++ [(i, -ε)]`. -/
theorem toBraid_reduceBody_eq_handle {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ) {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst) :
    BraidWord.toBraid (reduceBody i ε v) = BraidWord.toBraid ((i, ε) :: v ++ [(i, -ε)]) := by
  rw [toBraid_reduceBody ε hgt, BraidWord.toBraid_append, BraidWord.toBraid_cons,
    BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg, zpow_neg]

/-! ### 4. Interval Invariance of Permitted Handle Reduction -/

private lemma prefix_singleton_iff {α : Type*} {t : List α} {a : α} :
    t <+: [a] ↔ t = [] ∨ t = [a] := by
  constructor
  · intro ht
    rcases t with _ | ⟨x, t'⟩
    · exact Or.inl rfl
    · rw [List.cons_prefix_cons, List.prefix_nil] at ht
      rcases ht with ⟨rfl, rfl⟩
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact List.nil_prefix
    · exact List.prefix_rfl

private lemma prefix_triple_iff {α : Type*} {t : List α} {a b c : α} :
    t <+: [a, b, c] ↔ t = [] ∨ t = [a] ∨ t = [a, b] ∨ t = [a, b, c] := by
  constructor
  · intro ht
    rcases t with _ | ⟨x₁, t₁⟩
    · exact Or.inl rfl
    · rw [List.cons_prefix_cons] at ht; rcases ht with ⟨rfl, ht₁⟩
      rcases t₁ with _ | ⟨x₂, t₂⟩
      · exact Or.inr (Or.inl rfl)
      · rw [List.cons_prefix_cons] at ht₁; rcases ht₁ with ⟨rfl, ht₂⟩
        rcases t₂ with _ | ⟨x₃, t₃⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [List.cons_prefix_cons, List.prefix_nil] at ht₂
          rcases ht₂ with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact List.nil_prefix
    · exact ⟨[b, c], rfl⟩
    · exact ⟨[c], rfl⟩
    · exact List.prefix_rfl

private lemma rightDvd_cancel_comm {n : ℕ} {i j : Fin (n - 1)}
    (hfar : (i : ℕ) + 2 ≤ (j : ℕ)) {p q : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    (hpi : Monoid.RightDvd p (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i))
    (hpj : p = q * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) :
    Monoid.RightDvd q (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) := by
  have hm : CoxeterMatrix.A (n - 1) i j = 2 := TauCeti.coxeterMatrixA_eq_two (Or.inl hfar)
  have hlcm := ArtinMonoid.isLeftLcm_gen_alternatingProd
    (M := CoxeterMatrix.A (n - 1)) (i := i) (j := j) (by omega)
  rw [hm, Monoid.alternatingProd_two] at hlcm
  rcases hlcm with ⟨_, _, hleast⟩
  rcases hleast p hpi ⟨q, hpj⟩ with ⟨u, hu⟩
  refine ⟨u, mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) ?_⟩
  rw [← hpj, hu, mul_assoc]

private lemma rightDvd_cancel_adj {n : ℕ} {i j : Fin (n - 1)}
    (hadj : (j : ℕ) = (i : ℕ) + 1) {p q : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    (hpi : Monoid.RightDvd p (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i))
    (hpj : p = q * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) :
    ∃ u : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      p = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i ∧
        q = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i := by
  have hm : CoxeterMatrix.A (n - 1) i j = 3 := TauCeti.coxeterMatrixA_eq_three (Or.inl hadj.symm)
  have hbr : ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
        ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j *
        ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i =
      ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j *
        ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
        ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j :=
    ArtinMonoid.gen_braid hm
  have hlcm := ArtinMonoid.isLeftLcm_gen_alternatingProd
    (M := CoxeterMatrix.A (n - 1)) (i := i) (j := j) (by omega)
  rw [hm, Monoid.alternatingProd_three] at hlcm
  rcases hlcm with ⟨_, _, hleast⟩
  rcases hleast p hpi ⟨q, hpj⟩ with ⟨u, hu⟩
  refine ⟨u, by simp only [hu, mul_assoc],
    mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) ?_⟩
  simp only [← hpj, hu, hbr, mul_assoc]

/-- Adjacent-letter backward step for `lower_bound_pos_delta_pos`: given right-divisibility by
`σᵢ` at the end of `v' ++ [x]` with `x = (i + 1, 1)`, propagates the endpoint lower bound back to
`v'` and verifies positivity at all four prefixes of `reduceLetter i 1 x`. -/
private lemma lower_bound_pos_delta_pos_adj_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p_last p_end p' : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    {v' : BraidWord n} {x : Fin (n - 1) × ℤˣ}
    (hgt' : ∀ y ∈ v', i < y.fst) (hadj : (x.fst : ℕ) = (i : ℕ) + 1) (hx2 : x.snd = 1)
    (hp' : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i * BraidWord.toBraid v')
    (hp_last_eq : p_last = p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)
    (hp_step : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_last =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' * sigma x.fst ^ (x.snd : ℤ)) :
    (∃ p_end' : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end' =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v' * (sigma i)⁻¹) ∧
      ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
        ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
              BraidWord.toBraid (reduceBody i 1 v' ++ t) := by
  have hp_mul : p_last = p' * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst := by
    apply TauCeti.BraidGroup.toBraidGroup_injective n
    rw [hp_step, hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
  obtain ⟨u, _, hu_p'⟩ := rightDvd_cancel_adj hadj ⟨p_end, hp_last_eq⟩ hp_mul
  have hbase : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
      BraidWord.toBraid (reduceBody i 1 v') =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
        (u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst) := by
    rw [toBraid_reduceBody 1 hgt', Units.val_one, zpow_one]
    apply mul_right_cancel (b := sigma i)
    rw [mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← hp', hu_p', map_mul,
      toArtinGroup_gen_eq_sigma]
  refine ⟨⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, ?_⟩, fun t ht ↦ ?_⟩
  · apply mul_right_cancel (b := sigma i)
    rw [inv_mul_cancel_right, ← hp', hu_p']
    simp only [map_mul, toArtinGroup_gen_eq_sigma]
  · rw [reduceLetter_of_eq_add_one i 1 hadj, hx2, prefix_triple_iff] at ht
    rw [BraidWord.toBraid_append, ← mul_assoc, hbase]
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, by simp⟩
    · refine ⟨u, ?_⟩
      simp only [map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
        BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one,
        mul_inv_cancel_right]
    · refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
      simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
        Units.val_one, zpow_neg_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
      group
    · refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, ?_⟩
      simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
        Units.val_one, zpow_neg_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
      group

/-- Non-adjacent backward step for `lower_bound_pos_delta_pos`: commutes `σᵢ` past a distant
letter `x` to propagate the endpoint lower bound back to `v'`. -/
private lemma lower_bound_pos_delta_pos_far_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p_last p_end p' : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    {v' : BraidWord n} {x : Fin (n - 1) × ℤˣ}
    (hgt' : ∀ y ∈ v', i < y.fst) (hfar : (i : ℕ) + 2 ≤ (x.fst : ℕ))
    (hp' : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i * BraidWord.toBraid v')
    (hp_end : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
        BraidWord.toBraid (v' ++ [x]) * (sigma i)⁻¹)
    (hp_last_eq : p_last = p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)
    (hp_step : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_last =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' * sigma x.fst ^ (x.snd : ℤ)) :
    (∃ p_end' : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end' =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v' * (sigma i)⁻¹) ∧
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
          BraidWord.toBraid (reduceBody i 1 v' ++ [x]) := by
  have hp'_dvd : Monoid.RightDvd p' (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) := by
    rcases Int.units_eq_one_or x.snd with hx2 | hx2
    · have hp_mul : p_last = p' * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst := by
        apply TauCeti.BraidGroup.toBraidGroup_injective n
        rw [hp_step, hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
      exact rightDvd_cancel_comm hfar ⟨p_end, hp_last_eq⟩ hp_mul
    · have hp'_mul : p' = p_last * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst := by
        apply TauCeti.BraidGroup.toBraidGroup_injective n
        rw [map_mul, toArtinGroup_gen_eq_sigma, hp_step, hx2, Units.val_neg, Units.val_one,
          zpow_neg_one, inv_mul_cancel_right]
      have hcomm := ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two (Or.inl hfar))
      exact ⟨p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, by
        rw [hp'_mul, hp_last_eq, mul_assoc, hcomm, ← mul_assoc]⟩
  rcases hp'_dvd with ⟨p'_end, hp'_end⟩
  refine ⟨⟨p'_end, ?_⟩, ?_⟩
  · apply mul_right_cancel (b := sigma i)
    rw [inv_mul_cancel_right, ← hp', hp'_end, map_mul, toArtinGroup_gen_eq_sigma]
  · rw [hp_end, BraidWord.toBraid_append, BraidWord.toBraid_append,
      toBraid_reduceBody 1 hgt', Units.val_one, zpow_one]
    have hcomm' : (sigma i)⁻¹ * sigma x.fst ^ (x.snd : ℤ) =
        sigma x.fst ^ (x.snd : ℤ) * (sigma i)⁻¹ :=
      (Commute.zpow_right
        (TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hfar)) (x.snd : ℤ)).inv_left.eq
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
    calc ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            (BraidWord.toBraid v' * sigma x.fst ^ (x.snd : ℤ)) * (sigma i)⁻¹
        = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v' * (sigma x.fst ^ (x.snd : ℤ) * (sigma i)⁻¹) := by group
      _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v' * ((sigma i)⁻¹ * sigma x.fst ^ (x.snd : ℤ)) := by rw [← hcomm']
      _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            (sigma i * BraidWord.toBraid v' * (sigma i)⁻¹ * sigma x.fst ^ (x.snd : ℤ)) := by group

/-- Single-letter backward step for `lower_bound_pos_delta_pos` dispatching to the adjacent and
commuting cases. -/
private lemma lower_bound_pos_delta_pos_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p_last p_end p' : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    {v' : BraidWord n} {x : Fin (n - 1) × ℤˣ}
    (hgt' : ∀ y ∈ v', i < y.fst) (hx_gt : i < x.fst)
    (hx_delta : (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1)
    (hp' : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i * BraidWord.toBraid v')
    (hp_end : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
        BraidWord.toBraid (v' ++ [x]) * (sigma i)⁻¹)
    (hp_last_eq : p_last = p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)
    (hp_step : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_last =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' * sigma x.fst ^ (x.snd : ℤ)) :
    (∃ p_end' : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end' =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v' * (sigma i)⁻¹) ∧
      ((∃ q, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            BraidWord.toBraid (reduceBody i 1 v')) →
        ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
          ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
              ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
                BraidWord.toBraid (reduceBody i 1 v' ++ t)) := by
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · obtain ⟨hend', htail⟩ :=
      lower_bound_pos_delta_pos_adj_step hgt' hadj (hx_delta hadj) hp' hp_last_eq hp_step
    exact ⟨hend', fun _ ↦ htail⟩
  · have hfar : (i : ℕ) + 2 ≤ (x.fst : ℕ) := by have : (i : ℕ) < (x.fst : ℕ) := hx_gt; omega
    obtain ⟨hend', htail_eq⟩ :=
      lower_bound_pos_delta_pos_far_step hgt' hfar hp' hp_end hp_last_eq hp_step
    refine ⟨hend', fun hbase t ht ↦ ?_⟩
    rw [reduceLetter_of_ne_add_one i 1 hadj, prefix_singleton_iff] at ht
    rcases ht with rfl | rfl
    · simpa using hbase
    · exact ⟨p_end, htail_eq⟩

/-- Lower-bound invariance for `ε = 1` when all adjacent letters `(i + 1, ·)` have positive sign
`δ = 1` (backward induction on `v`). -/
private lemma lower_bound_pos_delta_pos {n : ℕ} {i : Fin (n - 1)}
    {x₀ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hdelta : ∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1)
    (hpre : ∀ u : BraidWord n, u <+: v →
      ∃ p : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid u)
    (hend : ∃ p_end : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
          BraidWord.toBraid v * (sigma i)⁻¹) :
    ∀ u' : BraidWord n, u' <+: reduceBody i 1 v →
      ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid u' := by
  induction v using List.reverseRecOn with
  | nil =>
    intro u' hu'
    rw [reduceBody_nil, List.prefix_nil] at hu'; subst hu'; exact ⟨x₀, by simp⟩
  | append_singleton v' x ih =>
    have hgt' : ∀ y ∈ v', i < y.fst := fun y hy ↦ hgt y (List.mem_append_left _ hy)
    have hdelta' : ∀ y ∈ v', (y.fst : ℕ) = (i : ℕ) + 1 → y.snd = 1 :=
      fun y hy ↦ hdelta y (List.mem_append_left _ hy)
    have hpre' : ∀ u : BraidWord n, u <+: v' →
        ∃ p, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i * BraidWord.toBraid u :=
      fun u hu ↦ hpre u (hu.trans (List.prefix_append v' [x]))
    obtain ⟨p_last, hp_last⟩ := hpre (v' ++ [x]) List.prefix_rfl
    obtain ⟨p_end, hp_end⟩ := hend
    obtain ⟨p', hp'⟩ := hpre' v' List.prefix_rfl
    have hp_last_eq : p_last = p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i := by
      apply TauCeti.BraidGroup.toBraidGroup_injective n
      rw [map_mul, toArtinGroup_gen_eq_sigma, hp_end, hp_last, inv_mul_cancel_right]
    have hp_step : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_last =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' * sigma x.fst ^ (x.snd : ℤ) := by
      rw [hp_last, hp', BraidWord.toBraid_append, BraidWord.toBraid_cons,
        BraidWord.toBraid_nil, mul_one]; group
    obtain ⟨hend', htail⟩ := lower_bound_pos_delta_pos_step hgt'
      (hgt x (List.mem_append_right _ (List.mem_singleton_self x)))
      (hdelta x (List.mem_append_right _ (List.mem_singleton_self x)))
      hp' hp_end hp_last_eq hp_step
    have hih := ih hgt' hdelta' hpre' hend'
    intro u' hu'
    rw [reduceBody_append, reduceBody_singleton] at hu'
    rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
    · exact hih u' hu1
    · exact htail (hih (reduceBody i 1 v') List.prefix_rfl) t ht

/-- Adjacent-letter forward step for `lower_bound_pos_delta_neg`: for `x = (i + 1, -1)`,
produces the next positive vertex `x₁` and verifies positivity on all prefixes of
`reduceLetter i 1 x`. -/
private lemma lower_bound_pos_delta_neg_adj_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p₁ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {x : Fin (n - 1) × ℤˣ}
    (hadj : (x.fst : ℕ) = (i : ℕ) + 1) (hx2 : x.snd = -1)
    (hp₁ : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
        sigma x.fst ^ (x.snd : ℤ)) :
    ∃ x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            BraidWord.toBraid (reduceLetter i 1 x) ∧
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ ∧
        ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
          ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
              ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid t := by
  have hmul : x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i =
      p₁ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst := by
    apply TauCeti.BraidGroup.toBraidGroup_injective n
    rw [map_mul, map_mul, toArtinGroup_gen_eq_sigma, toArtinGroup_gen_eq_sigma, hp₁, hx2,
      Units.val_neg, Units.val_one, zpow_neg_one, inv_mul_cancel_right]
  obtain ⟨u, hu_p, hu_p₁⟩ := rightDvd_cancel_adj hadj ⟨x₀, rfl⟩ hmul
  have hx₀_eq : x₀ = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
      ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst :=
    mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) hu_p
  let x₁ := u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst
  have hx₁_red : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
        BraidWord.toBraid (reduceLetter i 1 x) := by
    rw [reduceLetter_of_eq_add_one i 1 hadj, hx2]
    simp only [x₁, hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one]
    group
  refine ⟨x₁, hx₁_red,
    by dsimp only [x₁]; rw [hu_p₁]; simp only [map_mul, toArtinGroup_gen_eq_sigma],
    fun t ht ↦ ?_⟩
  rw [reduceLetter_of_eq_add_one i 1 hadj, hx2, prefix_triple_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨x₀, by simp⟩
  · refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
    simp only [hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one,
      mul_inv_cancel_right]
  · refine ⟨u, ?_⟩
    simp only [hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one]
    group
  · exact ⟨x₁, by rw [hx₁_red, reduceLetter_of_eq_add_one i 1 hadj, hx2]⟩

/-- Non-adjacent forward step for `lower_bound_pos_delta_neg`: commutes `σᵢ` past a distant
letter `x` to produce the next positive vertex `x₁`. -/
private lemma lower_bound_pos_delta_neg_far_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p₁ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {x : Fin (n - 1) × ℤˣ}
    (hfar : (i : ℕ) + 2 ≤ (x.fst : ℕ))
    (hp₁ : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
        sigma x.fst ^ (x.snd : ℤ)) :
    ∃ x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            BraidWord.toBraid (reduceLetter i 1 x) ∧
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ ∧
        ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
          ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
              ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid t := by
  have hne : (x.fst : ℕ) ≠ (i : ℕ) + 1 := by omega
  have hred : reduceLetter i 1 x = [x] := reduceLetter_of_ne_add_one i 1 hne
  have hx₁_ex : ∃ x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma x.fst ^ (x.snd : ℤ) ∧
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ := by
    rcases Int.units_eq_one_or x.snd with hx2 | hx2
    · refine ⟨x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst, ?_, ?_⟩
      · rw [hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
      · rw [map_mul, toArtinGroup_gen_eq_sigma, hp₁, hx2, Units.val_one, zpow_one, mul_assoc,
          TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inr hfar), ← mul_assoc]
    · have hmul : x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i =
          p₁ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst := by
        apply TauCeti.BraidGroup.toBraidGroup_injective n
        rw [map_mul, map_mul, toArtinGroup_gen_eq_sigma, toArtinGroup_gen_eq_sigma, hp₁, hx2,
          Units.val_neg, Units.val_one, zpow_neg_one, inv_mul_cancel_right]
      obtain ⟨u, hu⟩ := rightDvd_cancel_comm hfar ⟨x₀, rfl⟩ hmul
      have hcomm := ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two (Or.inl hfar))
      have hx₀_u : x₀ = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst :=
        mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)
          (by rw [hmul, hu, mul_assoc, hcomm, ← mul_assoc])
      exact ⟨u, by rw [hx₀_u, hx2, Units.val_neg, Units.val_one, zpow_neg_one, map_mul,
          toArtinGroup_gen_eq_sigma, mul_inv_cancel_right],
        by rw [hu, map_mul, toArtinGroup_gen_eq_sigma]⟩
  rcases hx₁_ex with ⟨x₁, hx₁_eq, hx₁_sig⟩
  refine ⟨x₁, by simpa [hred] using hx₁_eq, hx₁_sig, fun t ht ↦ ?_⟩
  rw [hred, prefix_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact ⟨x₀, by simp⟩
  · exact ⟨x₁, by simpa using hx₁_eq⟩

/-- Single-letter forward step for `lower_bound_pos_delta_neg` dispatching to the adjacent and
commuting cases. -/
private lemma lower_bound_pos_delta_neg_step {n : ℕ} {i : Fin (n - 1)}
    {x₀ p₁ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {x : Fin (n - 1) × ℤˣ}
    (hx_gt : i < x.fst) (hx_delta : (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1)
    (hp₁ : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
        sigma x.fst ^ (x.snd : ℤ)) :
    ∃ x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            BraidWord.toBraid (reduceLetter i 1 x) ∧
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ ∧
        ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
          ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
              ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid t := by
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · exact lower_bound_pos_delta_neg_adj_step hadj (hx_delta hadj) hp₁
  · have hfar : (i : ℕ) + 2 ≤ (x.fst : ℕ) := by have : (i : ℕ) < (x.fst : ℕ) := hx_gt; omega
    exact lower_bound_pos_delta_neg_far_step hfar hp₁

/-- Lower-bound invariance for `ε = 1` when all adjacent letters `(i + 1, ·)` have negative sign
`δ = -1` (forward induction on `v`). -/
private lemma lower_bound_pos_delta_neg {n : ℕ} {i : Fin (n - 1)}
    {x₀ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hdelta : ∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1)
    (hpre : ∀ u : BraidWord n, u <+: v →
      ∃ p : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid u) :
    ∀ u' : BraidWord n, u' <+: reduceBody i 1 v →
      ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid u' := by
  induction v generalizing x₀ with
  | nil =>
    intro u' hu'
    rw [reduceBody_nil, List.prefix_nil] at hu'; subst hu'; exact ⟨x₀, by simp⟩
  | cons x v' ih =>
    have hgt' : ∀ y ∈ v', i < y.fst := fun y hy ↦ hgt y (List.mem_cons_of_mem _ hy)
    have hdelta' : ∀ y ∈ v', (y.fst : ℕ) = (i : ℕ) + 1 → y.snd = -1 :=
      fun y hy ↦ hdelta y (List.mem_cons_of_mem _ hy)
    obtain ⟨p₁, hp₁⟩ := hpre [x] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one] at hp₁
    obtain ⟨x₁, hx₁_red, hx₁_sig, hhead⟩ :=
      lower_bound_pos_delta_neg_step (hgt x List.mem_cons_self) (hdelta x List.mem_cons_self) hp₁
    have hpre' : ∀ w' : BraidWord n, w' <+: v' →
        ∃ p, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i *
            BraidWord.toBraid w' := by
      intro w' hw'
      obtain ⟨p, hp⟩ := hpre (x :: w') (List.cons_prefix_cons.mpr ⟨rfl, hw'⟩)
      exact ⟨p, by rw [hp, BraidWord.toBraid_cons, ← mul_assoc, ← hp₁, hx₁_sig]⟩
    intro u' hu'
    rw [reduceBody_cons] at hu'
    rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
    · exact hhead u' hu1
    · obtain ⟨q, hq⟩ := ih hgt' hdelta' hpre' t ht
      exact ⟨q, by rw [hq, BraidWord.toBraid_append, ← mul_assoc, hx₁_red]⟩

private lemma posLe_mul_sigma_inv_self {n : ℕ} (x : BraidGroup n) (i : Fin (n - 1)) :
    PosLe (x * (sigma i)⁻¹) x := by
  simpa [inv_mul_cancel_right] using posLe_mul_sigma (x * (sigma i)⁻¹) i

/-- Adjacent-letter upper-bound step for `upper_bound_pos`. -/
private lemma upper_bound_pos_step_adj {n : ℕ} {i : Fin (n - 1)} {v₁ : BraidWord n}
    {x : Fin (n - 1) × ℤˣ} {z₂ : BraidGroup n}
    (hv₁ : ∀ y ∈ v₁, i < y.fst) (hx : i < x.fst) (hadj : (x.fst : ℕ) = (i : ℕ) + 1)
    (hP₁ : PosLe (sigma i * BraidWord.toBraid v₁) z₂)
    (hP₂ : PosLe (sigma i * BraidWord.toBraid (v₁ ++ [x])) z₂)
    {t : BraidWord n} (ht : t <+: reduceLetter i 1 x) :
    PosLe (BraidWord.toBraid (reduceBody i 1 v₁ ++ t)) z₂ := by
  let P₁ := sigma i * BraidWord.toBraid v₁
  have hbase : BraidWord.toBraid (reduceBody i 1 v₁) = P₁ * (sigma i)⁻¹ := by
    rw [toBraid_reduceBody 1 hv₁, Units.val_one, zpow_one]
  rw [BraidWord.toBraid_append, hbase]
  rw [reduceLetter_of_eq_add_one i 1 hadj, prefix_triple_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · simpa using posLe_trans (posLe_mul_sigma_inv_self P₁ i) hP₁
  · refine posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst *
        ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩ hP₁
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
      Units.val_one, zpow_neg_one, map_mul, toArtinGroup_gen_eq_sigma]
    dsimp only [P₁]; group
  · rcases Int.units_eq_one_or x.snd with hx2 | hx2
    · refine posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩ hP₂
      have hbr := TauCeti.BraidGroup.sigma_braid (Or.inl hadj.symm)
      simp only [hx2, BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
        mul_one, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, map_mul,
        toArtinGroup_gen_eq_sigma]
      calc sigma i * (BraidWord.toBraid v₁ * sigma x.fst)
          = P₁ * (sigma i)⁻¹ * (sigma x.fst)⁻¹ * (sigma x.fst * sigma i * sigma x.fst) := by
            dsimp only [P₁]; group
        _ = P₁ * (sigma i)⁻¹ * (sigma x.fst)⁻¹ * (sigma i * sigma x.fst * sigma i) := by rw [← hbr]
        _ = P₁ * (sigma i)⁻¹ * ((sigma x.fst)⁻¹ * sigma i) * (sigma x.fst * sigma i) := by group
    · refine posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.fst *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩ hP₁
      simp only [hx2, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
        Units.val_one, zpow_neg_one, map_mul, toArtinGroup_gen_eq_sigma]
      dsimp only [P₁]; group
  · have hend_eq : P₁ * (sigma i)⁻¹ *
        BraidWord.toBraid [(x.fst, (-1 : ℤˣ)), (i, x.snd), (x.fst, 1)] =
        sigma i * BraidWord.toBraid (v₁ ++ [x]) * (sigma i)⁻¹ := by
      rw [← reduceLetter_of_eq_add_one i 1 hadj, toBraid_reduceLetter 1 hx, Units.val_one,
        zpow_one, BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
      dsimp only [P₁]; group
    rw [hend_eq]
    exact posLe_trans (posLe_mul_sigma_inv_self _ i) hP₂

/-- Non-adjacent upper-bound step for `upper_bound_pos`. -/
private lemma upper_bound_pos_step_far {n : ℕ} {i : Fin (n - 1)} {v₁ : BraidWord n}
    {x : Fin (n - 1) × ℤˣ} {z₂ : BraidGroup n}
    (hv₁ : ∀ y ∈ v₁, i < y.fst) (hx : i < x.fst) (hne : (x.fst : ℕ) ≠ (i : ℕ) + 1)
    (hP₁ : PosLe (sigma i * BraidWord.toBraid v₁) z₂)
    (hP₂ : PosLe (sigma i * BraidWord.toBraid (v₁ ++ [x])) z₂)
    {t : BraidWord n} (ht : t <+: reduceLetter i 1 x) :
    PosLe (BraidWord.toBraid (reduceBody i 1 v₁ ++ t)) z₂ := by
  let P₁ := sigma i * BraidWord.toBraid v₁
  have hbase : BraidWord.toBraid (reduceBody i 1 v₁) = P₁ * (sigma i)⁻¹ := by
    rw [toBraid_reduceBody 1 hv₁, Units.val_one, zpow_one]
  rw [BraidWord.toBraid_append, hbase]
  rw [reduceLetter_of_ne_add_one i 1 hne, prefix_singleton_iff] at ht
  rcases ht with rfl | rfl
  · simpa using posLe_trans (posLe_mul_sigma_inv_self P₁ i) hP₁
  · have hred : BraidWord.toBraid [x] = sigma i * sigma x.fst ^ (x.snd : ℤ) * (sigma i)⁻¹ := by
      have h1 := toBraid_reduceLetter 1 hx
      rwa [reduceLetter_of_ne_add_one i 1 hne, Units.val_one, zpow_one] at h1
    have hend_eq : P₁ * (sigma i)⁻¹ * BraidWord.toBraid [x] =
        sigma i * BraidWord.toBraid (v₁ ++ [x]) * (sigma i)⁻¹ := by
      rw [hred, BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
      dsimp only [P₁]; group
    rw [hend_eq]
    exact posLe_trans (posLe_mul_sigma_inv_self _ i) hP₂

/-- Single-letter upper-bound step combining the adjacent and commuting cases. -/
private lemma upper_bound_pos_step {n : ℕ} {i : Fin (n - 1)} {v₁ : BraidWord n}
    {x : Fin (n - 1) × ℤˣ} {z₂ : BraidGroup n}
    (hv₁ : ∀ y ∈ v₁, i < y.fst) (hx : i < x.fst)
    (hP₁ : PosLe (sigma i * BraidWord.toBraid v₁) z₂)
    (hP₂ : PosLe (sigma i * BraidWord.toBraid (v₁ ++ [x])) z₂)
    {t : BraidWord n} (ht : t <+: reduceLetter i 1 x) :
    PosLe (BraidWord.toBraid (reduceBody i 1 v₁ ++ t)) z₂ := by
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · exact upper_bound_pos_step_adj hv₁ hx hadj hP₁ hP₂ ht
  · exact upper_bound_pos_step_far hv₁ hx hadj hP₁ hP₂ ht

/-- Upper-bound invariance for `ε = 1` (independent of the sign of `(i + 1, ·)` letters). -/
private lemma upper_bound_pos {n : ℕ} {i : Fin (n - 1)} {v : BraidWord n} {z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hup : ∀ u : BraidWord n, u <+: v → PosLe (sigma i * BraidWord.toBraid u) z₂) :
    ∀ u' : BraidWord n, u' <+: reduceBody i 1 v → PosLe (BraidWord.toBraid u') z₂ := by
  induction v using List.reverseRecOn with
  | nil =>
    intro u' hu'
    rw [reduceBody_nil, List.prefix_nil] at hu'
    subst hu'
    have h0 := hup [] List.prefix_rfl
    rw [BraidWord.toBraid_nil, mul_one] at h0
    rw [BraidWord.toBraid_nil]
    exact posLe_trans (one_posLe_sigma i) h0
  | append_singleton v' x ih =>
    have hgt' : ∀ y ∈ v', i < y.fst := fun y hy ↦ hgt y (List.mem_append_left _ hy)
    have hx : i < x.fst := hgt x (List.mem_append_right _ (List.mem_singleton_self x))
    have hup' : ∀ u : BraidWord n, u <+: v' → PosLe (sigma i * BraidWord.toBraid u) z₂ :=
      fun u hu ↦ hup u (hu.trans (List.prefix_append v' [x]))
    intro u' hu'
    rw [reduceBody_append, reduceBody_singleton] at hu'
    rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
    · exact ih hgt' hup' u' hu1
    · exact upper_bound_pos_step hgt' hx (hup' v' List.prefix_rfl)
        (hup (v' ++ [x]) List.prefix_rfl) ht

private lemma inInterval_reduceBody_pos {n : ℕ} {i : Fin (n - 1)} {v : BraidWord n}
    {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hperm : (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1) ∨
      (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1))
    (hint : InInterval z₁ z₂ ((i, 1) :: v ++ [(i, -1)])) :
    InInterval z₁ z₂ (reduceBody i 1 v) := by
  intro u' hu'
  constructor
  · let ⟨hlo0, _⟩ := hint [] List.nil_prefix
    rw [BraidWord.toBraid_nil] at hlo0
    rcases hlo0 with ⟨x₀, hx₀⟩
    have hpre : ∀ u : BraidWord n, u <+: v →
        ∃ p : ArtinMonoid (CoxeterMatrix.A (n - 1)),
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
              BraidWord.toBraid u := by
      intro u hu
      have hpre_h : (i, 1) :: u <+: (i, 1) :: v ++ [(i, -1)] :=
        List.cons_prefix_cons.mpr ⟨rfl, hu.trans (List.prefix_append v [(i, -1)])⟩
      let ⟨hlo, _⟩ := hint ((i, 1) :: u) hpre_h
      rcases hlo with ⟨p, hp⟩
      refine ⟨p, mul_left_cancel (a := z₁) ?_⟩
      rw [← hp, ← mul_assoc, ← mul_assoc, ← hx₀, one_mul, BraidWord.toBraid_cons, Units.val_one,
        zpow_one]
    have hend : ∃ p_end : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v * (sigma i)⁻¹ := by
      let ⟨hlo_end, _⟩ := hint ((i, 1) :: v ++ [(i, -1)]) List.prefix_rfl
      rcases hlo_end with ⟨p_end, hp_end⟩
      refine ⟨p_end, mul_left_cancel (a := z₁) ?_⟩
      rw [← hp_end, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hx₀, one_mul,
        ← toBraid_reduceBody_eq_handle 1 hgt, toBraid_reduceBody 1 hgt, Units.val_one, zpow_one]
    rcases hperm.elim
        (fun hpos ↦ lower_bound_pos_delta_pos hgt hpos hpre hend u' hu')
        (fun hneg ↦ lower_bound_pos_delta_neg hgt hneg hpre u' hu') with ⟨q, hq⟩
    exact ⟨q, by rw [hq, ← mul_assoc, ← hx₀, one_mul]⟩
  · refine upper_bound_pos hgt (fun u hu ↦ ?_) u' hu'
    have hpre_h : (i, 1) :: u <+: (i, 1) :: v ++ [(i, -1)] :=
      List.cons_prefix_cons.mpr ⟨rfl, hu.trans (List.prefix_append v [(i, -1)])⟩
    let ⟨_, hhi⟩ := hint ((i, 1) :: u) hpre_h
    simpa [BraidWord.toBraid_cons] using hhi

/-- **Interval Invariance of Permitted Handle Reduction**: reducing a permitted `σᵢ`-handle
preserves both lower and upper positive-braid bounds on all prefix vertices. -/
theorem inInterval_reduceBody {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hperm : (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1) ∨
      (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1))
    (hint : InInterval z₁ z₂ ((i, ε) :: v ++ [(i, -ε)])) :
    InInterval z₁ z₂ (reduceBody i ε v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact inInterval_reduceBody_pos hgt hperm hint
  · rw [← inInterval_mirror_iff, mirror_reduceBody, neg_neg]
    have hgt' : ∀ x ∈ BraidWord.mirror v, i < x.fst := by
      intro x hx
      rw [BraidWord.mirror_def, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hgt y hy
    have hperm' : (∀ x ∈ BraidWord.mirror v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1) ∨
        (∀ x ∈ BraidWord.mirror v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1) := by
      rcases hperm with hpos | hneg
      · refine Or.inr fun x hx hadj ↦ ?_
        rw [BraidWord.mirror_def, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        simp [hpos y hy hadj]
      · refine Or.inl fun x hx hadj ↦ ?_
        rw [BraidWord.mirror_def, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        simp [hneg y hy hadj]
    have hint' : InInterval (BraidGroup.mirror z₂) (BraidGroup.mirror z₁)
        ((i, 1) :: BraidWord.mirror v ++ [(i, -1)]) := by
      have heq : BraidWord.mirror ((i, (-1 : ℤˣ)) :: v ++ [(i, -(-1 : ℤˣ))]) =
          (i, 1) :: BraidWord.mirror v ++ [(i, -1)] := by
        simp
      rw [← heq, inInterval_mirror_iff]
      exact hint
    exact inInterval_reduceBody_pos hgt' hperm' hint'

/-- Replacing a permitted `σᵢ`-handle inside a word `p ++ h ++ q` by `reduceBody i ε v` preserves
any positive-braid interval `[z₁, z₂]`. -/
theorem inInterval_replace_handle {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ}
    {p v q : BraidWord n} {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.fst)
    (hperm : (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1) ∨
      (∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1))
    (hint : InInterval z₁ z₂ (p ++ ((i, ε) :: v ++ [(i, -ε)]) ++ q)) :
    InInterval z₁ z₂ (p ++ reduceBody i ε v ++ q) := by
  rw [List.append_assoc, inInterval_append_iff, inInterval_append_iff] at hint ⊢
  rcases hint with ⟨hp, hh, hq⟩
  refine ⟨hp, inInterval_reduceBody hgt hperm hh, ?_⟩
  rwa [toBraid_reduceBody_eq_handle ε hgt]

end PaperLib.BraidGroup
