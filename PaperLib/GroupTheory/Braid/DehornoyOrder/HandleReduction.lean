/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/
module

public import Mathlib.Data.Finset.Defs
public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Word

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Braid.GroupGarside

/-!
# Dehornoy Handle Reduction and Positive-Braid Interval Invariance

This module develops the positive-braid divisibility partial order `PosLe`, prefix-interval bounds
`InInterval` with explicit finite covering sets (`exists_interval_finset`), Dehornoy handles and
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

* `PaperLib.BraidGroup.exists_inInterval`, `PaperLib.BraidGroup.exists_interval_finset`:
  every braid word lies in a positive-braid interval, and every such interval is covered by a
  finite set.
* `PaperLib.BraidGroup.exists_handle_of_both_signs`: any word with minimal index `i`
  occurring with both signs contains a `σᵢ`-handle.
* `PaperLib.BraidGroup.toBraid_reduceBody`: handle reduction preserves the represented braid.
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

open TauCeti (ArtinMonoid BraidGroup BraidWord)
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
theorem posLe_refl {n : ℕ} (x : BraidGroup n) : PosLe x x :=
  ⟨1, by rw [map_one, mul_one]⟩

/-- Transitivity of `PosLe`. -/
theorem posLe_trans {n : ℕ} {x y z : BraidGroup n} (hxy : PosLe x y) (hyz : PosLe y z) :
    PosLe x z := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨b, rfl⟩
  exact ⟨a * b, by rw [map_mul, mul_assoc]⟩

/-- Left multiplication invariance of `PosLe`. -/
theorem posLe_mul_left_iff {n : ℕ} (c x y : BraidGroup n) :
    PosLe (c * x) (c * y) ↔ PosLe x y := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, mul_left_cancel (a := c) (by rw [ha, mul_assoc])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (mul_assoc c x _).symm⟩

/-- Every prefix vertex of a braid word `w` lies in the positive-braid interval `[z₁, z₂]`. -/
def InInterval {n : ℕ} (z₁ z₂ : BraidGroup n) (w : BraidWord n) : Prop :=
  ∀ u : BraidWord n, u <+: w → PosLe z₁ (BraidWord.toBraid u) ∧ PosLe (BraidWord.toBraid u) z₂

/-- Unfolding characterization of `InInterval`. -/
theorem inInterval_iff {n : ℕ} {z₁ z₂ : BraidGroup n} {w : BraidWord n} :
    InInterval z₁ z₂ w ↔
      ∀ u : BraidWord n, u <+: w →
        PosLe z₁ (BraidWord.toBraid u) ∧ PosLe (BraidWord.toBraid u) z₂ := Iff.rfl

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
    refine ⟨fun u hu ↦ h u (hu.trans (List.prefix_append w₁ w₂)), fun v hv ↦ ?_⟩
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

private lemma toArtinGroup_gen_eq_sigma {n : ℕ} (i : Fin (n - 1)) :
    ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
      (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) = sigma i := by
  rw [ArtinMonoid.toArtinGroup_gen, TauCeti.BraidGroup.sigma_eq_gen]

private lemma commute_deltaSq_group {n : ℕ} (b : BraidGroup n) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    Commute (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2)) b := by
  intro posDelta
  have hgen : ∀ i : Fin (n - 1),
      Commute (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2)) (sigma i) := by
    intro i
    rw [← toArtinGroup_gen_eq_sigma i]
    exact (ArtinMonoid.commute_simpleLift_sq_of_isLongest
      (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n)
      (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)).map
      (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)))
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => exact hgen i
  | one => exact Commute.one_right _
  | mul _ _ hx hy => exact hx.mul_right hy
  | inv _ hx => exact hx.inv_right

private lemma deltaSq_mul_letter_mem {n : ℕ} (x : Fin (n - 1) × ℤˣ) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) *
          sigma x.1 ^ (x.2 : ℤ) =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta
  rcases Int.units_eq_one_or x.2 with h1 | hm1
  · refine ⟨posDelta ^ 2 * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, ?_⟩
    rw [h1, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
  · rcases ArtinMonoid.rightDvd_simpleLift_of_isLongest
      (Equiv.Perm.isLongest_permCoxeterSystem_revPerm n)
      (ArtinMonoid.gen_mem_simpleElements (TauCeti.permCoxeterSystem n) x.1) with
      ⟨p, hp⟩
    refine ⟨posDelta * p, ?_⟩
    rw [hm1, Units.val_neg, Units.val_one, zpow_neg_one, sq, map_mul, map_mul]
    have hp' := congrArg (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))) hp
    rw [map_mul, toArtinGroup_gen_eq_sigma] at hp'
    calc ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta * (sigma x.1)⁻¹
        = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p * sigma x.1) *
            (sigma x.1)⁻¹ := by rw [hp']
      _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) posDelta *
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p := by group

private lemma letter_inv_mul_deltaSq_mem {n : ℕ} (x : Fin (n - 1) × ℤˣ) :
    let posDelta := ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
    ∃ a : ArtinMonoid (CoxeterMatrix.A (n - 1)),
      (sigma x.1 ^ (x.2 : ℤ))⁻¹ *
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) (posDelta ^ 2) =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a := by
  intro posDelta
  have hc := (commute_deltaSq_group (sigma x.1 ^ (x.2 : ℤ))⁻¹).eq
  rw [← hc]
  have hneg := deltaSq_mul_letter_mem (n := n) (x.1, -x.2)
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
    have hcomm : c ^ t.length * sigma x.1 ^ (x.2 : ℤ) =
        sigma x.1 ^ (x.2 : ℤ) * c ^ t.length :=
      ((commute_deltaSq_group (sigma x.1 ^ (x.2 : ℤ))).pow_left t.length).eq
    calc c * c ^ t.length * (sigma x.1 ^ (x.2 : ℤ) * BraidWord.toBraid t)
        = c * (c ^ t.length * sigma x.1 ^ (x.2 : ℤ)) * BraidWord.toBraid t := by group
      _ = c * (sigma x.1 ^ (x.2 : ℤ) * c ^ t.length) * BraidWord.toBraid t := by rw [hcomm]
      _ = c * sigma x.1 ^ (x.2 : ℤ) * (c ^ t.length * BraidWord.toBraid t) := by group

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
    have hcomm : (sigma x.1 ^ (x.2 : ℤ))⁻¹ * c ^ t.length =
        c ^ t.length * (sigma x.1 ^ (x.2 : ℤ))⁻¹ :=
      ((commute_deltaSq_group (sigma x.1 ^ (x.2 : ℤ))⁻¹).pow_left t.length).eq.symm
    calc (BraidWord.toBraid t)⁻¹ * (sigma x.1 ^ (x.2 : ℤ))⁻¹ * (c ^ t.length * c)
        = (BraidWord.toBraid t)⁻¹ * ((sigma x.1 ^ (x.2 : ℤ))⁻¹ * c ^ t.length) * c := by group
      _ = (BraidWord.toBraid t)⁻¹ * (c ^ t.length * (sigma x.1 ^ (x.2 : ℤ))⁻¹) * c := by
          rw [hcomm]
      _ = (BraidWord.toBraid t)⁻¹ * c ^ t.length * ((sigma x.1 ^ (x.2 : ℤ))⁻¹ * c) := by group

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

/-- Every positive-braid interval `{y | PosLe z₁ y ∧ PosLe y z₂}` is covered by a finite set. -/
theorem exists_interval_finset {n : ℕ} (z₁ z₂ : BraidGroup n) :
    ∃ F : Finset (BraidGroup n), ∀ y : BraidGroup n, PosLe z₁ y → PosLe y z₂ → y ∈ F := by
  classical
  by_cases h : PosLe z₁ z₂
  · rcases h with ⟨d, hd⟩
    refine ⟨(posBall n (ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) d)).image
      fun a ↦ z₁ * ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a, fun y h1 h2 ↦ ?_⟩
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
    exact Finset.mem_image.mpr ⟨a, mem_posBall_of_wordLen_le hlen, rfl⟩
  · exact ⟨∅, fun _ h1 h2 ↦ absurd (posLe_trans h1 h2) h⟩

/-! ### 2. Sign-Negating Order-Reversing Automorphism -/

private def negSignHom (n : ℕ) : BraidGroup n →* BraidGroup n :=
  TauCeti.BraidGroup.lift (fun i ↦ (sigma i)⁻¹)
    (fun h ↦ by
      rw [← mul_inv_rev, ← mul_inv_rev, TauCeti.BraidGroup.sigma_mul_sigma_comm h.symm])
    (fun {i j} h ↦ by
      have hbr := TauCeti.BraidGroup.sigma_braid h
      calc (sigma i)⁻¹ * (sigma j)⁻¹ * (sigma i)⁻¹
          = (sigma i * sigma j * sigma i)⁻¹ := by group
        _ = (sigma j * sigma i * sigma j)⁻¹ := by rw [hbr]
        _ = (sigma j)⁻¹ * (sigma i)⁻¹ * (sigma j)⁻¹ := by group)

private lemma negSignHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    negSignHom n (sigma i) = (sigma i)⁻¹ :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

private lemma negSignHom_involutive {n : ℕ} (b : BraidGroup n) :
    negSignHom n (negSignHom n b) = b := by
  have hcomp : (negSignHom n).comp (negSignHom n) = MonoidHom.id (BraidGroup n) :=
    TauCeti.BraidGroup.hom_ext fun i ↦ by
      simp [negSignHom_sigma]
  exact DFunLike.congr_fun hcomp b

private def negWord {n : ℕ} (w : BraidWord n) : BraidWord n :=
  w.map fun x ↦ (x.1, -x.2)

private lemma toBraid_negWord {n : ℕ} (w : BraidWord n) :
    BraidWord.toBraid (negWord w) = negSignHom n (BraidWord.toBraid w) := by
  induction w with
  | nil => simp [negWord]
  | cons x t ih =>
    rw [negWord, List.map_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons, map_mul, map_zpow,
      negSignHom_sigma, Units.val_neg, zpow_neg, inv_zpow]
    exact congrArg _ ih

private lemma negSignHom_toArtinGroup {n : ℕ}
    (a : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    negSignHom n (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) a) =
      (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
        (ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a))⁻¹ := by
  induction a using ArtinMonoid.gen_induction_on with
  | gen i =>
    rw [ArtinMonoid.reverseSymm_gen, toArtinGroup_gen_eq_sigma, negSignHom_sigma]
  | one =>
    rw [ArtinMonoid.reverseSymm_one, map_one, map_one, inv_one]
  | mul x y hx hy =>
    rw [ArtinMonoid.reverseSymm_mul, map_mul, map_mul, hx, hy, map_mul, mul_inv_rev]

private lemma posLe_negSignHom_iff {n : ℕ} {x y : BraidGroup n} :
    PosLe (negSignHom n y) (negSignHom n x) ↔ PosLe x y := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a, ?_⟩
    have h1 := congrArg (negSignHom n) ha
    rw [negSignHom_involutive, map_mul, negSignHom_involutive, negSignHom_toArtinGroup] at h1
    exact eq_mul_of_mul_inv_eq h1.symm
  · rintro ⟨a, rfl⟩
    refine ⟨ArtinMonoid.reverseSymm (CoxeterMatrix.A (n - 1)) a, ?_⟩
    rw [map_mul, negSignHom_toArtinGroup, mul_assoc, inv_mul_cancel, mul_one]

private lemma inInterval_negWord_iff {n : ℕ} {z₁ z₂ : BraidGroup n} {w : BraidWord n} :
    InInterval (negSignHom n z₂) (negSignHom n z₁) (negWord w) ↔ InInterval z₁ z₂ w := by
  constructor
  · intro h u hu
    have hnu : negWord u <+: negWord w := hu.map _
    have ⟨h1, h2⟩ := h (negWord u) hnu
    rw [toBraid_negWord] at h1 h2
    exact ⟨posLe_negSignHom_iff.mp h2, posLe_negSignHom_iff.mp h1⟩
  · intro h u' hu'
    have htake : u' = (negWord w).take u'.length := List.prefix_iff_eq_take.mp hu'
    let u : BraidWord n := w.take u'.length
    have hu : u <+: w := List.take_prefix _ _
    have hu'_eq : u' = negWord u := by
      dsimp only [u, negWord]
      rw [List.map_take]
      exact htake
    have ⟨h1, h2⟩ := h u hu
    rw [hu'_eq, toBraid_negWord]
    exact ⟨posLe_negSignHom_iff.mpr h2, posLe_negSignHom_iff.mpr h1⟩

/-! ### 3. Dehornoy Handles and Handle Reduction -/

/-- A braid word `h` is a `σᵢ`-handle if `h = σᵢ^ε · v · σᵢ^(-ε)` where every letter of `v` has
crossing index strictly greater than `i`. -/
def IsHandleAt {n : ℕ} (i : Fin (n - 1)) (h : BraidWord n) : Prop :=
  ∃ (ε : ℤˣ) (v : BraidWord n), h = (i, ε) :: v ++ [(i, -ε)] ∧ ∀ x ∈ v, i < x.1

/-- Unfolding characterization of `IsHandleAt`. -/
theorem isHandleAt_iff {n : ℕ} {i : Fin (n - 1)} {h : BraidWord n} :
    IsHandleAt i h ↔
      ∃ (ε : ℤˣ) (v : BraidWord n), h = (i, ε) :: v ++ [(i, -ε)] ∧ ∀ x ∈ v, i < x.1 := Iff.rfl

/-- A braid word `w` is handle-free if it contains no `σᵢ`-handle as a contiguous subword for any
index `i`. -/
def HandleFree {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ (p h q : BraidWord n) (i : Fin (n - 1)), w = p ++ h ++ q → ¬ IsHandleAt i h

/-- Unfolding characterization of `HandleFree`. -/
theorem handleFree_iff {n : ℕ} {w : BraidWord n} :
    HandleFree w ↔
      ∀ (p h q : BraidWord n) (i : Fin (n - 1)), w = p ++ h ++ q → ¬ IsHandleAt i h := Iff.rfl

/-- The empty word is handle-free. -/
theorem handleFree_nil {n : ℕ} : HandleFree ([] : BraidWord n) := by
  rintro p h q i heq ⟨ε, v, rfl, _⟩
  have hlen := congrArg List.length heq
  simp at hlen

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

/-- If every letter of `w` has index at least `i` and both `(i, 1)` and `(i, -1)` occur in `w`,
then `w` contains a `σᵢ`-handle. -/
theorem exists_handle_of_both_signs {n : ℕ} {i : Fin (n - 1)} {w : BraidWord n}
    (hle : ∀ x ∈ w, i ≤ x.1) (hp : (i, (1 : ℤˣ)) ∈ w) (hm : (i, (-1 : ℤˣ)) ∈ w) :
    ∃ (p h q : BraidWord n), w = p ++ h ++ q ∧ IsHandleAt i h := by
  induction w with
  | nil => simp at hp
  | cons x t ih =>
    have hle_t : ∀ y ∈ t, i ≤ y.1 := fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    by_cases hxi : x.1 = i
    · rcases x with ⟨x1, ε⟩
      dsimp only at hxi; subst x1
      have hneg_mem : (i, -ε) ∈ t := by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · rcases List.mem_cons.mp hm with heq | ht
          · simp at heq
          · exact ht
        · rcases List.mem_cons.mp hp with heq | ht
          · simp at heq
          · simpa using ht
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
      · obtain ⟨v, q, ht_eq, hv_not⟩ := split_first_mem hneg_mem
        refine ⟨[], (i, ε) :: v ++ [(i, -ε)], q, ?_, ε, v, rfl, fun y hy ↦ ?_⟩
        · simp [ht_eq]
        · have hy_t : y ∈ t := by rw [ht_eq]; exact List.mem_append_left _ hy
          have hge : i ≤ y.1 := hle_t y hy_t
          refine lt_of_le_of_ne hge fun heq ↦ ?_
          rcases y with ⟨y1, y2⟩
          dsimp only at heq; subst y1
          rcases Int.units_eq_one_or y2 with rfl | rfl <;>
            rcases Int.units_eq_one_or ε with rfl | rfl
          · exact hsame hy_t
          · exact hv_not (by simpa using hy)
          · exact hv_not hy
          · exact hsame hy_t
    · have hp' : (i, (1 : ℤˣ)) ∈ t := by
        rcases List.mem_cons.mp hp with rfl | ht
        · exact absurd rfl hxi
        · exact ht
      have hm' : (i, (-1 : ℤˣ)) ∈ t := by
        rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd rfl hxi
        · exact ht
      obtain ⟨p, h, q, ht_eq, hh⟩ := ih hle_t hp' hm'
      exact ⟨x :: p, h, q, by simp [ht_eq], hh⟩

/-- Single-letter replacement in Dehornoy handle reduction of a `σᵢ`-handle with outer sign `ε`:
adjacent letters `(i + 1, η)` expand to `[(i + 1, -ε), (i, η), (i + 1, ε)]`, while distant letters
are unchanged. -/
def reduceLetter {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (x : Fin (n - 1) × ℤˣ) : BraidWord n :=
  if (x.1 : ℕ) = (i : ℕ) + 1 then [(x.1, -ε), (i, x.2), (x.1, ε)] else [x]

/-- Definitional expansion of `reduceLetter`. -/
theorem reduceLetter_def {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (x : Fin (n - 1) × ℤˣ) :
    reduceLetter i ε x =
      if (x.1 : ℕ) = (i : ℕ) + 1 then [(x.1, -ε), (i, x.2), (x.1, ε)] else [x] := (rfl)

/-- Handle reduction of the interior word `v` of a `σᵢ`-handle `σᵢ^ε · v · σᵢ^(-ε)`. -/
def reduceBody {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : BraidWord n :=
  v.flatMap (reduceLetter i ε)

/-- Definitional expansion of `reduceBody`. -/
theorem reduceBody_def {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    reduceBody i ε v = v.flatMap (reduceLetter i ε) := (rfl)

/-- `reduceBody` on the empty word is empty. -/
@[simp]
theorem reduceBody_nil {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    reduceBody i ε ([] : BraidWord n) = [] := by
  rw [reduceBody_def]; rfl

/-- `reduceBody` distributes over `List.cons`. -/
@[simp]
theorem reduceBody_cons {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (x : Fin (n - 1) × ℤˣ) (v : BraidWord n) :
    reduceBody i ε (x :: v) = reduceLetter i ε x ++ reduceBody i ε v := by
  rw [reduceBody_def, reduceBody_def, List.flatMap_cons]

/-- `reduceBody` distributes over `List.append`. -/
@[simp]
theorem reduceBody_append {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v₁ v₂ : BraidWord n) :
    reduceBody i ε (v₁ ++ v₂) = reduceBody i ε v₁ ++ reduceBody i ε v₂ := by
  rw [reduceBody_def, reduceBody_def, reduceBody_def, List.flatMap_append]

private lemma negWord_reduceLetter {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (x : Fin (n - 1) × ℤˣ) :
    negWord (reduceLetter i ε x) = reduceLetter i (-ε) (x.1, -x.2) := by
  rw [reduceLetter_def, reduceLetter_def]
  split_ifs <;> simp [negWord]

private lemma negWord_reduceBody {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    negWord (reduceBody i ε v) = reduceBody i (-ε) (negWord v) := by
  induction v with
  | nil => simp [negWord]
  | cons x t ih =>
    simp only [negWord, List.map_cons, reduceBody_cons, List.map_append]
    exact congrArg₂ (· ++ ·) (negWord_reduceLetter i ε x) ih

/-- Every letter of `reduceBody i ε v` has index at least `i` when every letter of `v` has index
strictly greater than `i`. -/
theorem le_fst_of_mem_reduceBody {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.1) : ∀ y ∈ reduceBody i ε v, i ≤ y.1 := by
  intro y hy
  rw [reduceBody_def, List.mem_flatMap] at hy
  rcases hy with ⟨x, hxv, hyx⟩
  have hx := hgt x hxv
  rw [reduceLetter_def] at hyx
  split_ifs at hyx with hadj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
    rcases hyx with rfl | rfl | rfl
    · exact le_of_lt hx
    · exact le_rfl
    · exact le_of_lt hx
  · rw [List.mem_singleton] at hyx
    subst hyx
    exact le_of_lt hx

private lemma toBraid_reduceLetter {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ) {x : Fin (n - 1) × ℤˣ}
    (hgt : i < x.1) :
    BraidWord.toBraid (reduceLetter i ε x) =
      sigma i ^ (ε : ℤ) * sigma x.1 ^ (x.2 : ℤ) * (sigma i ^ (ε : ℤ))⁻¹ := by
  rw [reduceLetter_def]
  split_ifs with hadj
  · have hbr := TauCeti.BraidGroup.sigma_braid (Or.inl hadj.symm)
    have hpos1 : (sigma x.1)⁻¹ * sigma i * sigma x.1 = sigma i * sigma x.1 * (sigma i)⁻¹ := by
      apply mul_left_cancel (a := sigma x.1)
      apply mul_right_cancel (b := sigma i)
      calc sigma x.1 * ((sigma x.1)⁻¹ * sigma i * sigma x.1) * sigma i
          = sigma i * sigma x.1 * sigma i := by group
        _ = sigma x.1 * sigma i * sigma x.1 := hbr
        _ = sigma x.1 * (sigma i * sigma x.1 * (sigma i)⁻¹) * sigma i := by group
    have hneg1 : sigma x.1 * sigma i * (sigma x.1)⁻¹ = (sigma i)⁻¹ * sigma x.1 * sigma i := by
      apply mul_left_cancel (a := sigma i)
      apply mul_right_cancel (b := sigma x.1)
      calc sigma i * (sigma x.1 * sigma i * (sigma x.1)⁻¹) * sigma x.1
          = sigma i * sigma x.1 * sigma i := by group
        _ = sigma x.1 * sigma i * sigma x.1 := hbr
        _ = sigma i * ((sigma i)⁻¹ * sigma x.1 * sigma i) * sigma x.1 := by group
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or x.2 with h2 | h2 <;>
      rw [h2] <;> simp only [Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, neg_neg, inv_inv]
    · rw [← mul_assoc]; exact hpos1
    · have hinv := congrArg Inv.inv hpos1
      calc (sigma x.1)⁻¹ * ((sigma i)⁻¹ * sigma x.1)
          = ((sigma x.1)⁻¹ * sigma i * sigma x.1)⁻¹ := by group
        _ = (sigma i * sigma x.1 * (sigma i)⁻¹)⁻¹ := hinv
        _ = sigma i * (sigma x.1)⁻¹ * (sigma i)⁻¹ := by group
    · rw [← mul_assoc]; exact hneg1
    · have hinv := congrArg Inv.inv hneg1
      calc sigma x.1 * ((sigma i)⁻¹ * (sigma x.1)⁻¹)
          = (sigma x.1 * sigma i * (sigma x.1)⁻¹)⁻¹ := by group
        _ = ((sigma i)⁻¹ * sigma x.1 * sigma i)⁻¹ := hinv
        _ = (sigma i)⁻¹ * (sigma x.1)⁻¹ * sigma i := by group
  · have hfar : (i : ℕ) + 2 ≤ (x.1 : ℕ) := by
      have : (i : ℕ) < (x.1 : ℕ) := hgt
      omega
    have hcomm := TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hfar)
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
    have hcomm_z : sigma i ^ (ε : ℤ) * sigma x.1 ^ (x.2 : ℤ) =
        sigma x.1 ^ (x.2 : ℤ) * sigma i ^ (ε : ℤ) :=
      (Commute.zpow_zpow hcomm (ε : ℤ) (x.2 : ℤ)).eq
    rw [hcomm_z, mul_inv_cancel_right]

/-- Handle reduction preserves the braid group element of a `σᵢ`-handle. -/
theorem toBraid_reduceBody {n : ℕ} {i : Fin (n - 1)} (ε : ℤˣ) {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.1) :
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
    (hgt : ∀ x ∈ v, i < x.1) :
    BraidWord.toBraid (reduceBody i ε v) = BraidWord.toBraid ((i, ε) :: v ++ [(i, -ε)]) := by
  rw [toBraid_reduceBody ε hgt, BraidWord.toBraid_append, BraidWord.toBraid_cons,
    BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg, zpow_neg]

/-! ### 4. Interval Invariance of Permitted Handle Reduction -/

private lemma rightDvd_cancel_comm {n : ℕ} {i j : Fin (n - 1)}
    (hfar : (i : ℕ) + 2 ≤ (j : ℕ)) {p q : ArtinMonoid (CoxeterMatrix.A (n - 1))}
    (hpi : Monoid.RightDvd p (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i))
    (hpj : p = q * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) :
    Monoid.RightDvd q (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) := by
  have hm : CoxeterMatrix.A (n - 1) i j = 2 := TauCeti.coxeterMatrixA_eq_two (Or.inl hfar)
  have hlcm := ArtinMonoid.isLeftLcm_gen_alternatingProd
    (M := CoxeterMatrix.A (n - 1)) (i := i) (j := j) (by omega)
  rw [hm, Monoid.alternatingProd_two] at hlcm
  rcases hlcm.2.2 p hpi ⟨q, hpj⟩ with ⟨u, hu⟩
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
  rcases hlcm.2.2 p hpi ⟨q, hpj⟩ with ⟨u, hu⟩
  refine ⟨u, by simp only [hu, mul_assoc],
    mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) j) ?_⟩
  simp only [← hpj, hu, hbr, mul_assoc]

private lemma lower_bound_pos_delta_pos {n : ℕ} {i : Fin (n - 1)}
    {x₀ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hdelta : ∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1)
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
    rw [reduceBody_nil, List.prefix_nil] at hu'
    subst hu'
    exact ⟨x₀, by simp⟩
  | append_singleton v' x ih =>
    have hgt' : ∀ y ∈ v', i < y.1 := fun y hy ↦ hgt y (List.mem_append_left _ hy)
    have hdelta' : ∀ y ∈ v', (y.1 : ℕ) = (i : ℕ) + 1 → y.2 = 1 :=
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
    have hx_gt : i < x.1 := hgt x (List.mem_append_right _ (List.mem_singleton_self x))
    have hp_step : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_last =
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p' * sigma x.1 ^ (x.2 : ℤ) := by
      rw [hp_last, hp', BraidWord.toBraid_append, BraidWord.toBraid_cons,
        BraidWord.toBraid_nil, mul_one]
      group
    by_cases hadj : (x.1 : ℕ) = (i : ℕ) + 1
    · have hx2 : x.2 = 1 := hdelta x (List.mem_append_right _ (List.mem_singleton_self x)) hadj
      have hp_mul : p_last = p' * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
        apply TauCeti.BraidGroup.toBraidGroup_injective n
        rw [hp_step, hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
      obtain ⟨u, _, hu_p'⟩ := rightDvd_cancel_adj hadj ⟨p_end, hp_last_eq⟩ hp_mul
      have hend' : ∃ p_end',
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end' =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
              BraidWord.toBraid v' * (sigma i)⁻¹ := by
        refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, ?_⟩
        apply mul_right_cancel (b := sigma i)
        rw [inv_mul_cancel_right, ← hp', hu_p']
        simp only [map_mul, toArtinGroup_gen_eq_sigma]
      have hih := ih hgt' hdelta' hpre' hend'
      intro u' hu'
      rw [reduceBody_append, reduceBody_cons, reduceBody_nil, List.append_nil] at hu'
      rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
      · exact hih u' hu1
      · have hbase : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
            BraidWord.toBraid (reduceBody i 1 v') =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
              (u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1) := by
          rw [toBraid_reduceBody 1 hgt', Units.val_one, zpow_one]
          apply mul_right_cancel (b := sigma i)
          rw [mul_assoc, inv_mul_cancel_right, ← mul_assoc, ← hp', hu_p', map_mul,
            toArtinGroup_gen_eq_sigma]
        rw [reduceLetter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hx2] at ht
        rw [BraidWord.toBraid_append, ← mul_assoc, hbase]
        rcases t with _ | ⟨a₁, t₁⟩
        · exact ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, by simp⟩
        · rw [List.cons_prefix_cons] at ht; rcases ht with ⟨rfl, ht₁⟩
          rcases t₁ with _ | ⟨a₂, t₂⟩
          · refine ⟨u, ?_⟩
            rw [map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
              mul_one, Units.val_neg, Units.val_one, zpow_neg_one, mul_inv_cancel_right]
          · rw [List.cons_prefix_cons] at ht₁; rcases ht₁ with ⟨rfl, ht₂⟩
            rcases t₂ with _ | ⟨a₃, t₃⟩
            · refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
              simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
                Units.val_one, zpow_neg_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
              group
            · rw [List.cons_prefix_cons] at ht₂; rcases ht₂ with ⟨rfl, ht₃⟩
              rw [List.prefix_nil] at ht₃; subst ht₃
              refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
                  ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, ?_⟩
              simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
                Units.val_one, zpow_neg_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
              group
    · have hfar : (i : ℕ) + 2 ≤ (x.1 : ℕ) := by
        have : (i : ℕ) < (x.1 : ℕ) := hx_gt
        omega
      have hp'_dvd : Monoid.RightDvd p' (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) := by
        rcases Int.units_eq_one_or x.2 with hx2 | hx2
        · have hp_mul : p_last = p' * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
            apply TauCeti.BraidGroup.toBraidGroup_injective n
            rw [hp_step, hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
          exact rightDvd_cancel_comm hfar ⟨p_end, hp_last_eq⟩ hp_mul
        · have hp'_mul : p' = p_last * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
            apply TauCeti.BraidGroup.toBraidGroup_injective n
            rw [map_mul, toArtinGroup_gen_eq_sigma, hp_step, hx2, Units.val_neg, Units.val_one,
              zpow_neg_one, inv_mul_cancel_right]
          have hcomm : ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
                ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 =
              ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 *
                ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i :=
            ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two (Or.inl hfar))
          exact ⟨p_end * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, by
            rw [hp'_mul, hp_last_eq, mul_assoc, hcomm, ← mul_assoc]⟩
      rcases hp'_dvd with ⟨p'_end, hp'_end⟩
      have hend' : ∃ p_end',
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end' =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
              BraidWord.toBraid v' * (sigma i)⁻¹ := by
        refine ⟨p'_end, ?_⟩
        apply mul_right_cancel (b := sigma i)
        rw [inv_mul_cancel_right, ← hp', hp'_end, map_mul, toArtinGroup_gen_eq_sigma]
      have hih := ih hgt' hdelta' hpre' hend'
      intro u' hu'
      rw [reduceBody_append, reduceBody_cons, reduceBody_nil, List.append_nil,
        reduceLetter_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)] at hu'
      rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
      · exact hih u' hu1
      · rcases t with _ | ⟨a₁, t₁⟩
        · simpa using hih (reduceBody i 1 v') List.prefix_rfl
        · rw [List.cons_prefix_cons] at ht; rcases ht with ⟨ha₁, ht₁⟩
          rw [List.prefix_nil] at ht₁; subst ht₁; subst a₁
          refine ⟨p_end, ?_⟩
          rw [hp_end, BraidWord.toBraid_append, BraidWord.toBraid_append,
            toBraid_reduceBody 1 hgt', Units.val_one, zpow_one]
          have hcomm : sigma i * sigma x.1 ^ (x.2 : ℤ) = sigma x.1 ^ (x.2 : ℤ) * sigma i :=
            (Commute.zpow_right
              (TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hfar)) (x.2 : ℤ)).eq
          have hcomm' : (sigma i)⁻¹ * sigma x.1 ^ (x.2 : ℤ) =
              sigma x.1 ^ (x.2 : ℤ) * (sigma i)⁻¹ := by
            apply mul_left_cancel (a := sigma i)
            apply mul_right_cancel (b := sigma i)
            calc sigma i * ((sigma i)⁻¹ * sigma x.1 ^ (x.2 : ℤ)) * sigma i
                = sigma x.1 ^ (x.2 : ℤ) * sigma i := by group
              _ = sigma i * sigma x.1 ^ (x.2 : ℤ) := hcomm.symm
              _ = sigma i * (sigma x.1 ^ (x.2 : ℤ) * (sigma i)⁻¹) * sigma i := by group
          simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
          calc ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
                  (BraidWord.toBraid v' * sigma x.1 ^ (x.2 : ℤ)) * (sigma i)⁻¹
              = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
                  BraidWord.toBraid v' * (sigma x.1 ^ (x.2 : ℤ) * (sigma i)⁻¹) := by group
            _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
                  BraidWord.toBraid v' * ((sigma i)⁻¹ * sigma x.1 ^ (x.2 : ℤ)) := by
                rw [← hcomm']
            _ = ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ *
                  (sigma i * BraidWord.toBraid v' * (sigma i)⁻¹ * sigma x.1 ^ (x.2 : ℤ)) := by
                group

private lemma lower_bound_pos_delta_neg {n : ℕ} {i : Fin (n - 1)}
    {x₀ : ArtinMonoid (CoxeterMatrix.A (n - 1))} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hdelta : ∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1)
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
    rw [reduceBody_nil, List.prefix_nil] at hu'
    subst hu'
    exact ⟨x₀, by simp⟩
  | cons x v' ih =>
    have hgt' : ∀ y ∈ v', i < y.1 := fun y hy ↦ hgt y (List.mem_cons_of_mem _ hy)
    have hdelta' : ∀ y ∈ v', (y.1 : ℕ) = (i : ℕ) + 1 → y.2 = -1 :=
      fun y hy ↦ hdelta y (List.mem_cons_of_mem _ hy)
    have hx_gt : i < x.1 := hgt x List.mem_cons_self
    obtain ⟨p₁, hp₁⟩ := hpre [x] (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one] at hp₁
    by_cases hadj : (x.1 : ℕ) = (i : ℕ) + 1
    · have hx2 : x.2 = -1 := hdelta x List.mem_cons_self hadj
      have hmul : x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i =
          p₁ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
        apply TauCeti.BraidGroup.toBraidGroup_injective n
        rw [map_mul, map_mul, toArtinGroup_gen_eq_sigma, toArtinGroup_gen_eq_sigma, hp₁, hx2,
          Units.val_neg, Units.val_one, zpow_neg_one, inv_mul_cancel_right]
      obtain ⟨u, hu_p, hu_p₁⟩ := rightDvd_cancel_adj hadj ⟨x₀, rfl⟩ hmul
      have hx₀_eq : x₀ = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
          ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 :=
        mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) hu_p
      let x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)) :=
        u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1
      have hx₁_sig : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ := by
        dsimp only [x₁]
        rw [hu_p₁]
        simp only [map_mul, toArtinGroup_gen_eq_sigma]
      have hpre' : ∀ w' : BraidWord n, w' <+: v' →
          ∃ p, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i *
              BraidWord.toBraid w' := by
        intro w' hw'
        obtain ⟨p, hp⟩ := hpre (x :: w') (List.cons_prefix_cons.mpr ⟨rfl, hw'⟩)
        refine ⟨p, ?_⟩
        rw [hp, BraidWord.toBraid_cons, ← mul_assoc, ← hp₁, hx₁_sig]
      have hih := ih hgt' hdelta' hpre'
      intro u' hu'
      rw [reduceBody_cons, reduceLetter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h),
        hx2] at hu'
      rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
      · rcases u' with _ | ⟨a₁, t₁⟩
        · exact ⟨x₀, by simp⟩
        · rw [List.cons_prefix_cons] at hu1; rcases hu1 with ⟨rfl, ht₁⟩
          rcases t₁ with _ | ⟨a₂, t₂⟩
          · refine ⟨u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
            simp only [hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
              BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one,
              mul_inv_cancel_right]
          · rw [List.cons_prefix_cons] at ht₁; rcases ht₁ with ⟨rfl, ht₂⟩
            rcases t₂ with _ | ⟨a₃, t₃⟩
            · refine ⟨u, ?_⟩
              simp only [hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
                BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one]
              group
            · rw [List.cons_prefix_cons] at ht₂; rcases ht₂ with ⟨rfl, ht₃⟩
              rw [List.prefix_nil] at ht₃; subst ht₃
              refine ⟨x₁, ?_⟩
              simp only [x₁, hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
                BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one,
                zpow_one]
              group
      · obtain ⟨q, hq⟩ := hih t ht
        refine ⟨q, ?_⟩
        rw [hq, BraidWord.toBraid_append, ← mul_assoc]
        congr 1
        simp only [x₁, hx₀_eq, map_mul, toArtinGroup_gen_eq_sigma, BraidWord.toBraid_cons,
          BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one]
        group
    · have hfar : (i : ℕ) + 2 ≤ (x.1 : ℕ) := by
        have : (i : ℕ) < (x.1 : ℕ) := hx_gt
        omega
      have hx₁_ex : ∃ x₁ : ArtinMonoid (CoxeterMatrix.A (n - 1)),
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma x.1 ^ (x.2 : ℤ) ∧
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p₁ := by
        rcases Int.units_eq_one_or x.2 with hx2 | hx2
        · refine ⟨x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1, ?_, ?_⟩
          · rw [hx2, Units.val_one, zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
          · rw [map_mul, toArtinGroup_gen_eq_sigma, hp₁, hx2, Units.val_one, zpow_one, mul_assoc,
              TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inr hfar), ← mul_assoc]
        · have hmul : x₀ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i =
              p₁ * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
            apply TauCeti.BraidGroup.toBraidGroup_injective n
            rw [map_mul, map_mul, toArtinGroup_gen_eq_sigma, toArtinGroup_gen_eq_sigma, hp₁, hx2,
              Units.val_neg, Units.val_one, zpow_neg_one, inv_mul_cancel_right]
          obtain ⟨u, hu⟩ := rightDvd_cancel_comm hfar ⟨x₀, rfl⟩ hmul
          have hcomm : ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
                ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 =
              ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 *
                ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i :=
            ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two (Or.inl hfar))
          have hx₀_u : x₀ = u * ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 := by
            apply mul_right_cancel (b := ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i)
            rw [hmul, hu, mul_assoc, hcomm, ← mul_assoc]
          refine ⟨u, ?_, ?_⟩
          · rw [hx₀_u, hx2, Units.val_neg, Units.val_one, zpow_neg_one, map_mul,
              toArtinGroup_gen_eq_sigma, mul_inv_cancel_right]
          · rw [hu, map_mul, toArtinGroup_gen_eq_sigma]
      rcases hx₁_ex with ⟨x₁, hx₁_eq, hx₁_sig⟩
      have hpre' : ∀ w' : BraidWord n, w' <+: v' →
          ∃ p, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₁ * sigma i *
              BraidWord.toBraid w' := by
        intro w' hw'
        obtain ⟨p, hp⟩ := hpre (x :: w') (List.cons_prefix_cons.mpr ⟨rfl, hw'⟩)
        refine ⟨p, ?_⟩
        rw [hp, BraidWord.toBraid_cons, ← mul_assoc, ← hp₁, hx₁_sig]
      have hih := ih hgt' hdelta' hpre'
      intro u' hu'
      rw [reduceBody_cons, reduceLetter_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)] at hu'
      rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
      · rcases u' with _ | ⟨a₁, t₁⟩
        · exact ⟨x₀, by simp⟩
        · rw [List.cons_prefix_cons] at hu1; rcases hu1 with ⟨rfl, ht₁⟩
          rw [List.prefix_nil] at ht₁; subst ht₁
          exact ⟨x₁, by simpa using hx₁_eq⟩
      · obtain ⟨q, hq⟩ := hih t ht
        refine ⟨q, ?_⟩
        rw [hq, BraidWord.toBraid_append, ← mul_assoc]
        congr 1
        simpa using hx₁_eq

private lemma upper_bound_pos {n : ℕ} {i : Fin (n - 1)} {v : BraidWord n} {z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hup : ∀ u : BraidWord n, u <+: v → PosLe (sigma i * BraidWord.toBraid u) z₂) :
    ∀ u' : BraidWord n, u' <+: reduceBody i 1 v → PosLe (BraidWord.toBraid u') z₂ := by
  have hstep : ∀ (v₁ : BraidWord n) (x : Fin (n - 1) × ℤˣ),
      (∀ y ∈ v₁, i < y.1) → i < x.1 →
      PosLe (sigma i * BraidWord.toBraid v₁) z₂ →
      PosLe (sigma i * BraidWord.toBraid (v₁ ++ [x])) z₂ →
      ∀ t : BraidWord n, t <+: reduceLetter i 1 x →
        PosLe (BraidWord.toBraid (reduceBody i 1 v₁ ++ t)) z₂ := by
    intro v₁ x hv₁ hx hP₁ hP₂ t ht
    let P₁ := sigma i * BraidWord.toBraid v₁
    have hbase : BraidWord.toBraid (reduceBody i 1 v₁) = P₁ * (sigma i)⁻¹ := by
      rw [toBraid_reduceBody 1 hv₁, Units.val_one, zpow_one]
    have hle_P₁ : PosLe (P₁ * (sigma i)⁻¹) P₁ :=
      ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i,
        by rw [toArtinGroup_gen_eq_sigma, inv_mul_cancel_right]⟩
    rw [BraidWord.toBraid_append, hbase]
    rw [reduceLetter_def] at ht
    split_ifs at ht with hadj
    · rcases t with _ | ⟨a₁, t₁⟩
      · simpa using posLe_trans hle_P₁ hP₁
      · rw [List.cons_prefix_cons] at ht; rcases ht with ⟨rfl, ht₁⟩
        rcases t₁ with _ | ⟨a₂, t₂⟩
        · refine posLe_trans ?_ hP₁
          refine ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 *
              ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
          simp only [BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one, Units.val_neg,
            Units.val_one, zpow_neg_one, map_mul, toArtinGroup_gen_eq_sigma]
          dsimp only [P₁]; group
        · rw [List.cons_prefix_cons] at ht₁; rcases ht₁ with ⟨rfl, ht₂⟩
          rcases t₂ with _ | ⟨a₃, t₃⟩
          · rcases Int.units_eq_one_or x.2 with hx2 | hx2
            · refine posLe_trans ?_ hP₂
              refine ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 *
                  ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
              have hbr := TauCeti.BraidGroup.sigma_braid (Or.inl hadj.symm)
              simp only [hx2, BraidWord.toBraid_append, BraidWord.toBraid_cons,
                BraidWord.toBraid_nil, mul_one, Units.val_neg, Units.val_one, zpow_neg_one,
                zpow_one, map_mul, toArtinGroup_gen_eq_sigma]
              calc sigma i * (BraidWord.toBraid v₁ * sigma x.1)
                  = P₁ * sigma x.1 := by dsimp only [P₁]; group
                _ = P₁ * (sigma i)⁻¹ * (sigma x.1)⁻¹ * (sigma x.1 * sigma i * sigma x.1) := by
                    group
                _ = P₁ * (sigma i)⁻¹ * (sigma x.1)⁻¹ * (sigma i * sigma x.1 * sigma i) := by
                    rw [← hbr]
                _ = P₁ * (sigma i)⁻¹ * ((sigma x.1)⁻¹ * sigma i) * (sigma x.1 * sigma i) := by
                    group
            · refine posLe_trans ?_ hP₁
              refine ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i *
                  ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) x.1 *
                  ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i, ?_⟩
              simp only [hx2, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one,
                Units.val_neg, Units.val_one, zpow_neg_one, map_mul, toArtinGroup_gen_eq_sigma]
              dsimp only [P₁]; group
          · rw [List.cons_prefix_cons] at ht₂; rcases ht₂ with ⟨rfl, ht₃⟩
            rw [List.prefix_nil] at ht₃; subst ht₃
            have hend_eq : P₁ * (sigma i)⁻¹ *
                BraidWord.toBraid [(x.1, (-1 : ℤˣ)), (i, x.2), (x.1, 1)] =
                sigma i * BraidWord.toBraid (v₁ ++ [x]) * (sigma i)⁻¹ := by
              have hred : [(x.1, (-1 : ℤˣ)), (i, x.2), (x.1, 1)] = reduceLetter i 1 x := by
                rw [reduceLetter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
              rw [hred, toBraid_reduceLetter 1 hx, Units.val_one, zpow_one,
                BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
              dsimp only [P₁]; group
            rw [hend_eq]
            exact posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i,
              by rw [toArtinGroup_gen_eq_sigma, inv_mul_cancel_right]⟩ hP₂
    · rcases t with _ | ⟨a₁, t₁⟩
      · simpa using posLe_trans hle_P₁ hP₁
      · rw [List.cons_prefix_cons] at ht; rcases ht with ⟨ha₁, ht₁⟩
        rw [List.prefix_nil] at ht₁; subst ht₁; subst a₁
        have hend_eq : P₁ * (sigma i)⁻¹ * BraidWord.toBraid [x] =
            sigma i * BraidWord.toBraid (v₁ ++ [x]) * (sigma i)⁻¹ := by
          have hred : BraidWord.toBraid [x] = sigma i * sigma x.1 ^ (x.2 : ℤ) * (sigma i)⁻¹ := by
            have h1 := toBraid_reduceLetter 1 hx
            rw [reduceLetter_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), Units.val_one,
              zpow_one] at h1
            exact h1
          calc P₁ * (sigma i)⁻¹ * BraidWord.toBraid [x]
              = P₁ * (sigma i)⁻¹ * (sigma i * sigma x.1 ^ (x.2 : ℤ) * (sigma i)⁻¹) := by
                rw [hred]
            _ = sigma i * (BraidWord.toBraid v₁ * sigma x.1 ^ (x.2 : ℤ)) * (sigma i)⁻¹ := by
                dsimp only [P₁]; group
            _ = sigma i * BraidWord.toBraid (v₁ ++ [x]) * (sigma i)⁻¹ := by
                rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
                  mul_one]
        rw [hend_eq]
        exact posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i,
          by rw [toArtinGroup_gen_eq_sigma, inv_mul_cancel_right]⟩ hP₂
  induction v using List.reverseRecOn with
  | nil =>
    intro u' hu'
    rw [reduceBody_nil, List.prefix_nil] at hu'
    subst hu'
    have h0 := hup [] List.prefix_rfl
    rw [BraidWord.toBraid_nil, mul_one] at h0
    exact posLe_trans ⟨ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i,
      by rw [BraidWord.toBraid_nil, toArtinGroup_gen_eq_sigma, one_mul]⟩ h0
  | append_singleton v' x ih =>
    have hgt' : ∀ y ∈ v', i < y.1 := fun y hy ↦ hgt y (List.mem_append_left _ hy)
    have hx : i < x.1 := hgt x (List.mem_append_right _ (List.mem_singleton_self x))
    have hup' : ∀ u : BraidWord n, u <+: v' → PosLe (sigma i * BraidWord.toBraid u) z₂ :=
      fun u hu ↦ hup u (hu.trans (List.prefix_append v' [x]))
    intro u' hu'
    rw [reduceBody_append, reduceBody_cons, reduceBody_nil, List.append_nil] at hu'
    rcases prefix_append_cases hu' with hu1 | ⟨t, ht, rfl⟩
    · exact ih hgt' hup' u' hu1
    · exact hstep v' x hgt' hx (hup' v' List.prefix_rfl) (hup (v' ++ [x]) List.prefix_rfl) t ht

private lemma inInterval_reduceBody_pos {n : ℕ} {i : Fin (n - 1)} {v : BraidWord n}
    {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hperm : (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1) ∨
      (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1))
    (hint : InInterval z₁ z₂ ((i, 1) :: v ++ [(i, -1)])) :
    InInterval z₁ z₂ (reduceBody i 1 v) := by
  intro u' hu'
  constructor
  · have h0 : PosLe z₁ 1 := by
      simpa only [BraidWord.toBraid_nil] using (hint [] List.nil_prefix).1
    rcases h0 with ⟨x₀, hx₀⟩
    have hpre : ∀ u : BraidWord n, u <+: v →
        ∃ p : ArtinMonoid (CoxeterMatrix.A (n - 1)),
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p =
            ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
              BraidWord.toBraid u := by
      intro u hu
      have hpre_h : (i, 1) :: u <+: (i, 1) :: v ++ [(i, -1)] :=
        List.cons_prefix_cons.mpr ⟨rfl, hu.trans (List.prefix_append v [(i, -1)])⟩
      rcases (hint ((i, 1) :: u) hpre_h).1 with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      apply mul_left_cancel (a := z₁)
      rw [← hp, ← mul_assoc, ← mul_assoc, ← hx₀, one_mul, BraidWord.toBraid_cons, Units.val_one,
        zpow_one]
    have hend : ∃ p_end : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) p_end =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * sigma i *
            BraidWord.toBraid v * (sigma i)⁻¹ := by
      rcases (hint ((i, 1) :: v ++ [(i, -1)]) List.prefix_rfl).1 with ⟨p_end, hp_end⟩
      refine ⟨p_end, ?_⟩
      apply mul_left_cancel (a := z₁)
      rw [← hp_end, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hx₀, one_mul,
        ← toBraid_reduceBody_eq_handle 1 hgt, toBraid_reduceBody 1 hgt, Units.val_one, zpow_one]
    have hq : ∃ q : ArtinMonoid (CoxeterMatrix.A (n - 1)),
        ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) q =
          ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x₀ * BraidWord.toBraid u' :=
      hperm.elim
        (fun hpos ↦ lower_bound_pos_delta_pos hgt hpos hpre hend u' hu')
        (fun hneg ↦ lower_bound_pos_delta_neg hgt hneg hpre u' hu')
    rcases hq with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, ← mul_assoc, ← hx₀, one_mul]
  · refine upper_bound_pos hgt (fun u hu ↦ ?_) u' hu'
    have hpre_h : (i, 1) :: u <+: (i, 1) :: v ++ [(i, -1)] :=
      List.cons_prefix_cons.mpr ⟨rfl, hu.trans (List.prefix_append v [(i, -1)])⟩
    have h2 := (hint ((i, 1) :: u) hpre_h).2
    simpa [BraidWord.toBraid_cons] using h2

/-- **Interval Invariance of Permitted Handle Reduction**: reducing a permitted `σᵢ`-handle
preserves both lower and upper positive-braid bounds on all prefix vertices. -/
theorem inInterval_reduceBody {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hperm : (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1) ∨
      (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1))
    (hint : InInterval z₁ z₂ ((i, ε) :: v ++ [(i, -ε)])) :
    InInterval z₁ z₂ (reduceBody i ε v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact inInterval_reduceBody_pos hgt hperm hint
  · rw [← inInterval_negWord_iff, negWord_reduceBody, neg_neg]
    have hgt' : ∀ x ∈ negWord v, i < x.1 := by
      intro x hx
      rw [negWord, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hgt y hy
    have hperm' : (∀ x ∈ negWord v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1) ∨
        (∀ x ∈ negWord v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1) := by
      rcases hperm with hpos | hneg
      · refine Or.inr fun x hx hadj ↦ ?_
        rw [negWord, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        simp [hpos y hy hadj]
      · refine Or.inl fun x hx hadj ↦ ?_
        rw [negWord, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        simp [hneg y hy hadj]
    have hint' : InInterval (negSignHom n z₂) (negSignHom n z₁)
        ((i, 1) :: negWord v ++ [(i, -1)]) := by
      have heq : negWord ((i, (-1 : ℤˣ)) :: v ++ [(i, -(-1 : ℤˣ))]) =
          (i, 1) :: negWord v ++ [(i, -1)] := by
        simp [negWord]
      rw [← heq, inInterval_negWord_iff]
      exact hint
    exact inInterval_reduceBody_pos hgt' hperm' hint'

/-- Replacing a permitted `σᵢ`-handle inside a word `p ++ h ++ q` by `reduceBody i ε v` preserves
any positive-braid interval `[z₁, z₂]`. -/
theorem inInterval_replace_handle {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ}
    {p v q : BraidWord n} {z₁ z₂ : BraidGroup n}
    (hgt : ∀ x ∈ v, i < x.1)
    (hperm : (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1) ∨
      (∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1))
    (hint : InInterval z₁ z₂ (p ++ ((i, ε) :: v ++ [(i, -ε)]) ++ q)) :
    InInterval z₁ z₂ (p ++ reduceBody i ε v ++ q) := by
  rw [List.append_assoc, inInterval_append_iff, inInterval_append_iff] at hint ⊢
  rcases hint with ⟨hp, hh, hq⟩
  refine ⟨hp, inInterval_reduceBody hgt hperm hh, ?_⟩
  rwa [toBraid_reduceBody_eq_handle ε hgt]

end PaperLib.BraidGroup
