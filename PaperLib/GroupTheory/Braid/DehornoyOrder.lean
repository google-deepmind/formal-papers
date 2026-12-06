/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/
module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.Braid.DehornoyOrder.HandleReduction
public import PaperLib.KnotTheory.Braid.ReducedBurauDehornoyOrd.DehornoyPositiveCone
public import TauCeti.GroupTheory.SpecificGroups.Braid.Word

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group

/-!
# Dehornoy's Left-Orderability Theorem for Artin Braid Groups

This module proves Dehornoy's left-orderability theorem for all finite-strand Artin braid groups
`TauCeti.BraidGroup n` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), discharging `PaperLib.BraidGroup.isLeftOrderable` and its three torsion-freeness
corollaries.

Combining positive-braid interval invariance of permitted handle reduction
(`PaperLib.GroupTheory.Braid.DehornoyOrder.HandleReduction`) with Larue's acyclicity theorem
(`KnotTheory.BraidGenusTorusKnot.one_notMem_dehornoyPositiveCone`), we define a level-`i` strict
partial order on prefix vertices inside a fixed finite positive-braid interval, assign each
level-`i` spine a natural-number peak-valley potential that strictly drops under every permitted
`σᵢ`-handle reduction, and prove by double induction (downward on minimum crossing index and
strongly on the peak-valley potential) that every braid word is equivalent to a handle-free word.
Handle-free trichotomy then establishes that `dehornoyPositiveCone n` is a left positive cone on
`TauCeti.BraidGroup n`.

## Main results

* `PaperLib.BraidGroup.exists_handleFree_eq_toBraid`: every braid word represents the same
  braid as a handle-free braid word.
* `PaperLib.BraidGroup.dehornoy_trichotomy`: every braid `b : TauCeti.BraidGroup n`
  satisfies `b = 1 ∨ b ∈ dehornoyPositiveCone n ∨ b⁻¹ ∈ dehornoyPositiveCone n`.
* `PaperLib.BraidGroup.isLeftPositiveCone_dehornoyPositiveCone`:
  `dehornoyPositiveCone n` is a left positive cone on `TauCeti.BraidGroup n`.
* `PaperLib.BraidGroup.isLeftOrderable_of_handleReduction`: Dehornoy's left-orderability theorem
  for `TauCeti.BraidGroup n`.

## References

- P. Dehornoy, "Braid groups and left distributive operations", *Trans. Amer. Math. Soc.* **345**
  (1994), no. 1, 115--150, Theorem A (DOI: `10.1090/s0002-9947-1994-1214782-4`).
- P. Dehornoy, "A fast method for comparing braids", *Adv. Math.* **125** (1997), no. 2, 200--235
  (DOI: `10.1006/aima.1997.1605`).
- P. Dehornoy, I. Dynnikov, D. Rolfsen, and B. Wiest, *Ordering Braids*, Mathematical Surveys and
  Monographs **148**, American Mathematical Society, Providence, RI, 2008, Chapter III, Theorem 3.7
  (DOI: `10.1090/surv/148`).
-/

public section

namespace PaperLib.BraidGroup

open TauCeti (BraidGroup BraidWord)
open TauCeti.BraidGroup (sigma)
open KnotTheory.BraidGenusTorusKnot
  (IsSigmaPositiveAt IsSigmaPositiveWord dehornoyPositiveCone dehornoyPositiveCone_mul_mem
    isSigmaPositiveAt_iff isSigmaPositiveWord_iff mem_dehornoyPositiveCone_iff
    one_notMem_dehornoyPositiveCone)

/-! ### 1. Level-`i` Strict Partial Order and Finite-Interval Heights -/

private def PosAt {n : ℕ} (i : Fin (n - 1)) (b : BraidGroup n) : Prop :=
  ∃ w : BraidWord n, BraidWord.toBraid w = b ∧ IsSigmaPositiveAt i w

private def AboveAt {n : ℕ} (i : Fin (n - 1)) (b : BraidGroup n) : Prop :=
  ∃ w : BraidWord n, BraidWord.toBraid w = b ∧ ∀ x ∈ w, i < x.1

private lemma posAt_mem_cone {n : ℕ} {i : Fin (n - 1)} {b : BraidGroup n} (h : PosAt i b) :
    b ∈ dehornoyPositiveCone n := by
  rcases h with ⟨w, hw, hpos⟩
  exact mem_dehornoyPositiveCone_iff.mpr ⟨w, hw, (isSigmaPositiveWord_iff w).mpr ⟨i, hpos⟩⟩

private lemma not_posAt_one {n : ℕ} (i : Fin (n - 1)) : ¬ PosAt i (1 : BraidGroup n) :=
  fun h ↦ one_notMem_dehornoyPositiveCone n (posAt_mem_cone h)

private lemma posAt_sigma {n : ℕ} (i : Fin (n - 1)) : PosAt i (sigma i) := by
  refine ⟨[(i, 1)], by simp, (isSigmaPositiveAt_iff i [(i, 1)]).mpr
    ⟨⟨(i, 1), List.mem_singleton_self _, rfl⟩,
      fun x hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl,
      fun x hx _ ↦ (List.mem_singleton.mp hx).symm ▸ rfl⟩⟩

private lemma posAt_mul {n : ℕ} {i : Fin (n - 1)} {a b : BraidGroup n}
    (ha : PosAt i a) (hb : PosAt i b) : PosAt i (a * b) := by
  rcases ha with ⟨w₁, rfl, h1⟩
  rcases (isSigmaPositiveAt_iff i w₁).mp h1 with ⟨⟨x₁, hx₁, hxi₁⟩, hle₁, hpos₁⟩
  rcases hb with ⟨w₂, rfl, h2⟩
  rcases (isSigmaPositiveAt_iff i w₂).mp h2 with ⟨_, hle₂, hpos₂⟩
  refine ⟨w₁ ++ w₂, BraidWord.toBraid_append w₁ w₂, (isSigmaPositiveAt_iff i (w₁ ++ w₂)).mpr
    ⟨⟨x₁, List.mem_append_left _ hx₁, hxi₁⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (hle₁ x) (hle₂ x),
      fun x hx hxi ↦
        (List.mem_append.mp hx).elim (fun h ↦ hpos₁ x h hxi) (fun h ↦ hpos₂ x h hxi)⟩⟩

private lemma posAt_mul_above {n : ℕ} {i : Fin (n - 1)} {a b : BraidGroup n}
    (ha : PosAt i a) (hb : AboveAt i b) : PosAt i (a * b) := by
  rcases ha with ⟨w₁, rfl, h1⟩
  rcases (isSigmaPositiveAt_iff i w₁).mp h1 with ⟨⟨x₁, hx₁, hxi₁⟩, hle₁, hpos₁⟩
  rcases hb with ⟨w₂, rfl, hgt₂⟩
  refine ⟨w₁ ++ w₂, BraidWord.toBraid_append w₁ w₂, (isSigmaPositiveAt_iff i (w₁ ++ w₂)).mpr
    ⟨⟨x₁, List.mem_append_left _ hx₁, hxi₁⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (hle₁ x) (fun h ↦ le_of_lt (hgt₂ x h)),
      fun x hx hxi ↦ (List.mem_append.mp hx).elim (fun h ↦ hpos₁ x h hxi)
        (fun h ↦ absurd (hxi ▸ hgt₂ x h) (lt_irrefl i))⟩⟩

private lemma above_mul_posAt {n : ℕ} {i : Fin (n - 1)} {a b : BraidGroup n}
    (ha : AboveAt i a) (hb : PosAt i b) : PosAt i (a * b) := by
  rcases ha with ⟨w₁, rfl, hgt₁⟩
  rcases hb with ⟨w₂, rfl, h2⟩
  rcases (isSigmaPositiveAt_iff i w₂).mp h2 with ⟨⟨x₂, hx₂, hxi₂⟩, hle₂, hpos₂⟩
  refine ⟨w₁ ++ w₂, BraidWord.toBraid_append w₁ w₂, (isSigmaPositiveAt_iff i (w₁ ++ w₂)).mpr
    ⟨⟨x₂, List.mem_append_right _ hx₂, hxi₂⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ le_of_lt (hgt₁ x h)) (hle₂ x),
      fun x hx hxi ↦ (List.mem_append.mp hx).elim
        (fun h ↦ absurd (hxi ▸ hgt₁ x h) (lt_irrefl i)) (fun h ↦ hpos₂ x h hxi)⟩⟩

private lemma aboveAt_inv {n : ℕ} {i : Fin (n - 1)} {a : BraidGroup n} (ha : AboveAt i a) :
    AboveAt i a⁻¹ := by
  rcases ha with ⟨w, rfl, hgt⟩
  refine ⟨w.reverse.map fun x ↦ (x.1, -x.2), BraidWord.toBraid_reverse_map_neg w, fun y hy ↦ ?_⟩
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hgt x (List.mem_reverse.mp hx)

private def LtAt {n : ℕ} (i : Fin (n - 1)) (x y : BraidGroup n) : Prop :=
  PosAt i (x⁻¹ * y)

private lemma ltAt_irrefl {n : ℕ} (i : Fin (n - 1)) (x : BraidGroup n) : ¬ LtAt i x x := by
  rw [LtAt, inv_mul_cancel]
  exact not_posAt_one i

private lemma ltAt_trans {n : ℕ} {i : Fin (n - 1)} {x y z : BraidGroup n}
    (hxy : LtAt i x y) (hyz : LtAt i y z) : LtAt i x z := by
  have heq : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by group
  rw [LtAt, ← heq]
  exact posAt_mul hxy hyz

private lemma ltAt_mul_right_above_iff {n : ℕ} {i : Fin (n - 1)} {x y h : BraidGroup n}
    (hh : AboveAt i h) : LtAt i x (y * h) ↔ LtAt i x y := by
  constructor
  · intro h1
    have heq : x⁻¹ * y = (x⁻¹ * (y * h)) * h⁻¹ := by group
    rw [LtAt, heq]
    exact posAt_mul_above h1 (aboveAt_inv hh)
  · intro h1
    have heq : x⁻¹ * (y * h) = (x⁻¹ * y) * h := by group
    rw [LtAt, heq]
    exact posAt_mul_above h1 hh

private lemma ltAt_mul_left_above_iff {n : ℕ} {i : Fin (n - 1)} {x y h : BraidGroup n}
    (hh : AboveAt i h) : LtAt i (x * h) y ↔ LtAt i x y := by
  constructor
  · intro h1
    have heq : x⁻¹ * y = h * ((x * h)⁻¹ * y) := by group
    rw [LtAt, heq]
    exact above_mul_posAt hh h1
  · intro h1
    have heq : (x * h)⁻¹ * y = h⁻¹ * (x⁻¹ * y) := by group
    rw [LtAt, heq]
    exact above_mul_posAt (aboveAt_inv hh) h1

private lemma ltAt_mul_above_sigma {n : ℕ} {i : Fin (n - 1)} (x : BraidGroup n)
    {h : BraidGroup n} (hh : AboveAt i h) : LtAt i x (x * h * sigma i) := by
  have heq : x⁻¹ * (x * h * sigma i) = h * sigma i := by group
  rw [LtAt, heq]
  exact above_mul_posAt hh (posAt_sigma i)

private lemma ltAt_mul_above_sigma_inv {n : ℕ} {i : Fin (n - 1)} (x : BraidGroup n)
    {h : BraidGroup n} (hh : AboveAt i h) : LtAt i (x * h * (sigma i)⁻¹) x := by
  have heq : (x * h * (sigma i)⁻¹)⁻¹ * x = sigma i * h⁻¹ := by group
  rw [LtAt, heq]
  exact posAt_mul_above (posAt_sigma i) (aboveAt_inv hh)

private noncomputable def hDown {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (g : BraidGroup n) : ℕ :=
  letI := Classical.decPred (fun r : BraidGroup n ↦ LtAt i r g)
  (F.filter fun r ↦ LtAt i r g).card

private noncomputable def hUp {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (g : BraidGroup n) : ℕ :=
  letI := Classical.decPred (fun r : BraidGroup n ↦ LtAt i g r)
  (F.filter fun r ↦ LtAt i g r).card

private lemma hDown_mul_above {n : ℕ} (F : Finset (BraidGroup n)) {i : Fin (n - 1)}
    (g : BraidGroup n) {h : BraidGroup n} (hh : AboveAt i h) :
    hDown F i (g * h) = hDown F i g := by
  classical
  dsimp only [hDown]
  congr 1
  ext r
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ltAt_mul_right_above_iff hh

private lemma hUp_mul_above {n : ℕ} (F : Finset (BraidGroup n)) {i : Fin (n - 1)}
    (g : BraidGroup n) {h : BraidGroup n} (hh : AboveAt i h) :
    hUp F i (g * h) = hUp F i g := by
  classical
  dsimp only [hUp]
  congr 1
  ext r
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ltAt_mul_left_above_iff hh

private lemma hDown_lt_of_ltAt {n : ℕ} {F : Finset (BraidGroup n)} {i : Fin (n - 1)}
    {x y : BraidGroup n} (hxF : x ∈ F) (hxy : LtAt i x y) :
    hDown F i x < hDown F i y := by
  classical
  dsimp only [hDown]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, ltAt_trans hr.2 hxy⟩
  · have hmem : x ∈ F.filter (fun r ↦ LtAt i r y) := Finset.mem_filter.mpr ⟨hxF, hxy⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact ltAt_irrefl i x hmem.2

private lemma hUp_lt_of_ltAt {n : ℕ} {F : Finset (BraidGroup n)} {i : Fin (n - 1)}
    {x y : BraidGroup n} (hyF : y ∈ F) (hxy : LtAt i x y) :
    hUp F i y < hUp F i x := by
  classical
  dsimp only [hUp]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, ltAt_trans hxy hr.2⟩
  · have hmem : y ∈ F.filter (fun r ↦ LtAt i x r) := Finset.mem_filter.mpr ⟨hyF, hxy⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact ltAt_irrefl i y hmem.2

/-! ### 2. Level-`i` Spine Decomposition and Peak-Valley Potential -/

private def joinSegs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs : List (ℤˣ × BraidWord n)) : BraidWord n :=
  u₀ ++ segs.flatMap fun s ↦ (i, s.1) :: s.2

private def segsToBraid {n : ℕ} (i : Fin (n - 1)) (segs : List (ℤˣ × BraidWord n)) :
    BraidGroup n :=
  BraidWord.toBraid (segs.flatMap fun s ↦ (i, s.1) :: s.2)

private lemma joinSegs_nil {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n) :
    joinSegs i u₀ [] = u₀ := by
  simp [joinSegs]

private lemma joinSegs_append_segs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs₁ segs₂ : List (ℤˣ × BraidWord n)) :
    joinSegs i u₀ (segs₁ ++ segs₂) =
      joinSegs i u₀ segs₁ ++ segs₂.flatMap fun s ↦ (i, s.1) :: s.2 := by
  simp [joinSegs, List.flatMap_append, List.append_assoc]

private lemma toBraid_joinSegs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs : List (ℤˣ × BraidWord n)) :
    BraidWord.toBraid (joinSegs i u₀ segs) = BraidWord.toBraid u₀ * segsToBraid i segs := by
  rw [joinSegs, segsToBraid, BraidWord.toBraid_append]

private lemma exists_joinSegs {n : ℕ} (i : Fin (n - 1)) (w : BraidWord n)
    (hle : ∀ x ∈ w, i ≤ x.1) :
    ∃ (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n)),
      w = joinSegs i u₀ segs ∧ (∀ x ∈ u₀, i < x.1) ∧ (∀ s ∈ segs, ∀ x ∈ s.2, i < x.1) := by
  induction w with
  | nil =>
    exact ⟨[], [], by simp [joinSegs], by simp, by simp⟩
  | cons x t ih =>
    obtain ⟨u₀, segs, rfl, hu₀, hsegs⟩ := ih fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    by_cases hxi : x.1 = i
    · refine ⟨[], (x.2, u₀) :: segs, ?_, by simp, ?_⟩
      · rcases x with ⟨x1, x2⟩; dsimp only at hxi; subst x1
        simp [joinSegs]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hu₀
        · exact hsegs s hs'
    · have hgt : i < x.1 := lt_of_le_of_ne (hle x List.mem_cons_self) (Ne.symm hxi)
      refine ⟨x :: u₀, segs, by simp [joinSegs], ?_, hsegs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hgt
      · exact hu₀ y hy'

private lemma le_fst_of_mem_joinSegs {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)} (hu₀ : ∀ x ∈ u₀, i < x.1)
    (hsegs : ∀ s ∈ segs, ∀ x ∈ s.2, i < x.1) :
    ∀ x ∈ joinSegs i u₀ segs, i ≤ x.1 := by
  intro x hx
  rw [joinSegs, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx0 | ⟨s, hs, hxs⟩
  · exact le_of_lt (hu₀ x hx0)
  · rcases List.mem_cons.mp hxs with rfl | hxs'
    · exact le_rfl
    · exact le_of_lt (hsegs s hs x hxs')

private lemma mem_joinSegs_eq_i_sign {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)} {δ : ℤˣ}
    (hall : ∀ x ∈ joinSegs i u₀ segs, x.1 = i → x.2 = δ) :
    ∀ s ∈ segs, s.1 = δ := by
  intro s hs
  have hmem : (i, s.1) ∈ joinSegs i u₀ segs := by
    rw [joinSegs, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_cons_self⟩)
  exact hall (i, s.1) hmem rfl

private lemma split_around_sep {α : Type} (P : α → Prop) (a b : List α) (sep : α)
    (hsep : ¬ P sep) (p h q : List α) (heq : a ++ sep :: b = p ++ h ++ q) (hP : ∀ x ∈ h, P x) :
    (∃ p' q', a = p' ++ h ++ q') ∨ (∃ p' q', b = p' ++ h ++ q') := by
  have hsep_not_h : sep ∉ h := fun hm ↦ hsep (hP sep hm)
  by_cases hlen : p.length + h.length ≤ a.length
  · have h1 : (p ++ h).length ≤ a.length := by simpa using hlen
    have h2 : List.take (p ++ h).length a = p ++ h := by
      have htake := congrArg (List.take (p ++ h).length) heq
      rw [List.take_left, List.take_append_of_le_length h1] at htake
      exact htake
    have htd := List.take_append_drop (p ++ h).length a
    rw [h2] at htd
    exact Or.inl ⟨p, a.drop (p ++ h).length, htd.symm⟩
  · by_cases hlen2 : a.length < p.length
    · refine Or.inr ⟨p.drop (a.length + 1), q, ?_⟩
      have hdrop := congrArg (List.drop (a.length + 1)) heq
      rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show a.length + 1 - a.length = 1 by omega, List.drop_succ_cons, List.drop_zero,
        List.append_assoc, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
      exact hdrop
    · exfalso
      have hidx : a.length < (p ++ h).length := by simp; omega
      have hget : (a ++ sep :: b)[a.length]'(by simp) =
          ((p ++ h) ++ q)[a.length]'(by rw [← heq]; simp) := by
        simp [heq]
      rw [List.getElem_append_right (le_refl a.length)] at hget
      simp only [Nat.sub_self, List.getElem_cons_zero] at hget
      rw [List.getElem_append_left hidx, List.getElem_append_right (by omega)] at hget
      exact hsep_not_h (hget ▸ List.getElem_mem _)

private lemma subword_no_i_in_joinSegs {n : ℕ} {i : Fin (n - 1)} :
    ∀ (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n)) (p h q : BraidWord n),
      joinSegs i u₀ segs = p ++ h ++ q →
      (∀ x ∈ h, x.1 ≠ i) →
      (∃ p' q', u₀ = p' ++ h ++ q') ∨ (∃ s ∈ segs, ∃ p' q', s.2 = p' ++ h ++ q') := by
  intro u₀ segs
  induction segs generalizing u₀ with
  | nil =>
    intro p h q heq _
    rw [joinSegs_nil] at heq
    exact Or.inl ⟨p, q, heq⟩
  | cons s rest ih =>
    intro p h q heq hno
    rw [joinSegs, List.flatMap_cons, List.cons_append] at heq
    have hsep : ¬ ((i, s.1).1 ≠ i) := by simp
    rcases split_around_sep (fun x : Fin (n - 1) × ℤˣ ↦ x.1 ≠ i) u₀
        (s.2 ++ rest.flatMap fun s' ↦ (i, s'.1) :: s'.2) (i, s.1) hsep p h q heq hno with
      hleft | ⟨p₁, q₁, hright⟩
    · exact Or.inl hleft
    · change joinSegs i s.2 rest = p₁ ++ h ++ q₁ at hright
      rcases ih s.2 p₁ h q₁ hright hno with hs2 | ⟨s', hs', hrest⟩
      · exact Or.inr ⟨s, List.mem_cons_self, hs2⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', hrest⟩

private lemma handleFree_joinSegs_of_same_sign {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)}
    (hu₀_gt : ∀ x ∈ u₀, i < x.1) (hsegs_gt : ∀ s ∈ segs, ∀ x ∈ s.2, i < x.1)
    (hu₀_hf : HandleFree u₀) (hsegs_hf : ∀ s ∈ segs, HandleFree s.2)
    (hsame : (∀ s ∈ segs, s.1 = 1) ∨ (∀ s ∈ segs, s.1 = -1)) :
    HandleFree (joinSegs i u₀ segs) := by
  rw [handleFree_iff]
  rintro p h q j heq hhat
  rcases isHandleAt_iff.mp hhat with ⟨ε, v, rfl, hv⟩
  have hge_all : ∀ x ∈ joinSegs i u₀ segs, i ≤ x.1 := le_fst_of_mem_joinSegs hu₀_gt hsegs_gt
  have hj_ge : i ≤ j :=
    hge_all (j, ε) (by rw [heq]; simp)
  rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
  · have hmem1 : (i, ε) ∈ joinSegs i u₀ segs := by rw [heq]; simp
    have hmem2 : (i, -ε) ∈ joinSegs i u₀ segs := by rw [heq]; simp
    have hsign_of : ∀ η : ℤˣ, (i, η) ∈ joinSegs i u₀ segs → ∃ s ∈ segs, s.1 = η := by
      intro η hmem
      rw [joinSegs, List.mem_append, List.mem_flatMap] at hmem
      rcases hmem with h0 | ⟨s, hs, hxs⟩
      · exact absurd (hu₀_gt (i, η) h0) (lt_irrefl i)
      · rcases List.mem_cons.mp hxs with heq' | hxs'
        · exact ⟨s, hs, (Prod.mk.inj heq').2.symm⟩
        · exact absurd (hsegs_gt s hs (i, η) hxs') (lt_irrefl i)
    obtain ⟨s₁, hs₁, hε1⟩ := hsign_of ε hmem1
    obtain ⟨s₂, hs₂, hε2⟩ := hsign_of (-ε) hmem2
    rcases hsame with h1 | hm1
    · have h1' : ε = 1 := hε1.symm.trans (h1 s₁ hs₁)
      have h2' : -ε = 1 := hε2.symm.trans (h1 s₂ hs₂)
      rw [h1'] at h2'; simp at h2'
    · have h1' : ε = -1 := hε1.symm.trans (hm1 s₁ hs₁)
      have h2' : -ε = -1 := hε2.symm.trans (hm1 s₂ hs₂)
      rw [h1'] at h2'; simp at h2'
  · have hno : ∀ x ∈ (j, ε) :: v ++ [(j, -ε)], x.1 ≠ i := by
      intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ne_of_gt hj_gt
      · exact ne_of_gt (lt_trans hj_gt (hv x hx))
      · exact ne_of_gt hj_gt
    rcases subword_no_i_in_joinSegs u₀ segs p ((j, ε) :: v ++ [(j, -ε)]) q heq hno with
      ⟨p', q', hu₀_eq⟩ | ⟨s, hs, p', q', hs_eq⟩
    · exact handleFree_iff.mp hu₀_hf p' _ q' j hu₀_eq (isHandleAt_iff.mpr ⟨ε, v, rfl, hv⟩)
    · exact handleFree_iff.mp (hsegs_hf s hs) p' _ q' j hs_eq (isHandleAt_iff.mpr ⟨ε, v, rfl, hv⟩)

private def spine {n : ℕ} (i : Fin (n - 1)) (base : BraidGroup n) :
    List (ℤˣ × BraidWord n) → List (ℤˣ × BraidGroup n)
  | [] => []
  | (ε, u) :: rest =>
      let v := base * sigma i ^ (ε : ℤ)
      (ε, v) :: spine i (v * BraidWord.toBraid u) rest

private lemma spine_append {n : ℕ} (i : Fin (n - 1)) (base : BraidGroup n)
    (segs₁ segs₂ : List (ℤˣ × BraidWord n)) :
    spine i base (segs₁ ++ segs₂) =
      spine i base segs₁ ++ spine i (base * segsToBraid i segs₁) segs₂ := by
  induction segs₁ generalizing base with
  | nil => simp [spine, segsToBraid]
  | cons s rest ih =>
    rcases s with ⟨ε, u⟩
    simp only [List.cons_append, spine, segsToBraid, List.flatMap_cons, List.cons_append,
      BraidWord.toBraid_cons, BraidWord.toBraid_append]
    rw [ih (base * sigma i ^ (ε : ℤ) * BraidWord.toBraid u)]
    simp only [segsToBraid, mul_assoc]

private lemma spine_mem_finset {n : ℕ} {i : Fin (n - 1)} {z₁ z₂ : BraidGroup n}
    {F : Finset (BraidGroup n)} (hF : ∀ y, PosLe z₁ y → PosLe y z₂ → y ∈ F)
    {u₀ : BraidWord n} {segs : List (ℤˣ × BraidWord n)}
    (hint : InInterval z₁ z₂ (joinSegs i u₀ segs)) :
    ∀ p ∈ spine i (BraidWord.toBraid u₀) segs, p.2 ∈ F := by
  induction segs generalizing u₀ with
  | nil => simp [spine]
  | cons s rest ih =>
    rcases s with ⟨ε, u⟩
    intro p hp
    simp only [spine, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have hpre : u₀ ++ [(i, ε)] <+: joinSegs i u₀ ((ε, u) :: rest) := by
        rw [joinSegs, List.flatMap_cons, List.cons_append]
        have : u₀ ++ [(i, ε)] ++ (u ++ rest.flatMap fun s ↦ (i, s.1) :: s.2) =
            u₀ ++ (i, ε) :: (u ++ rest.flatMap fun s ↦ (i, s.1) :: s.2) := by simp
        exact ⟨u ++ rest.flatMap fun s ↦ (i, s.1) :: s.2, this⟩
      have ⟨h1, h2⟩ := inInterval_iff.mp hint (u₀ ++ [(i, ε)]) hpre
      rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one] at h1 h2
      exact hF _ h1 h2
    · have hjoin : joinSegs i u₀ ((ε, u) :: rest) =
          joinSegs i (u₀ ++ [(i, ε)] ++ u) rest := by
        simp [joinSegs, List.flatMap_cons, List.append_assoc]
      have hbase : BraidWord.toBraid (u₀ ++ [(i, ε)] ++ u) =
          BraidWord.toBraid u₀ * sigma i ^ (ε : ℤ) * BraidWord.toBraid u := by
        simp [BraidWord.toBraid_append, BraidWord.toBraid_cons, mul_assoc]
      rw [hjoin] at hint
      rw [← hbase] at hp'
      exact ih hint p hp'

private lemma spine_getLast_above {n : ℕ} {i : Fin (n - 1)} (base : BraidGroup n)
    {segs : List (ℤˣ × BraidWord n)} (hgt : ∀ s ∈ segs, ∀ x ∈ s.2, i < x.1)
    (hne : spine i base segs ≠ []) :
    ∃ h : BraidGroup n, AboveAt i h ∧
      ((spine i base segs).getLast hne).2 * h = base * segsToBraid i segs := by
  induction segs generalizing base with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    rcases s with ⟨ε, u⟩
    cases rest with
    | nil =>
      refine ⟨BraidWord.toBraid u, ⟨u, rfl, hgt (ε, u) List.mem_cons_self⟩, ?_⟩
      simp [spine, segsToBraid, mul_assoc]
    | cons s₂ rest' =>
      have hne' :
          spine i (base * sigma i ^ (ε : ℤ) * BraidWord.toBraid u) (s₂ :: rest') ≠ [] := by
        rcases s₂ with ⟨ε₂, u₂⟩; simp [spine]
      obtain ⟨h, hh, heq⟩ :=
        ih (base * sigma i ^ (ε : ℤ) * BraidWord.toBraid u)
          (fun t ht ↦ hgt t (List.mem_cons_of_mem _ ht)) hne'
      refine ⟨h, hh, ?_⟩
      have hgl : ((spine i base ((ε, u) :: s₂ :: rest')).getLast hne) =
          (spine i (base * sigma i ^ (ε : ℤ) * BraidWord.toBraid u)
            (s₂ :: rest')).getLast hne' := by
        simp only [spine]
        exact List.getLast_cons hne'
      rw [hgl, heq]
      simp [segsToBraid, mul_assoc]

private lemma spine_sign_mem {n : ℕ} {i : Fin (n - 1)} {base : BraidGroup n}
    {segs : List (ℤˣ × BraidWord n)} {δ : ℤˣ} (hδ : ∀ s ∈ segs, s.1 = δ) :
    ∀ p ∈ spine i base segs, p.1 = δ := by
  induction segs generalizing base with
  | nil => simp [spine]
  | cons s rest ih =>
    rcases s with ⟨ε, u⟩
    intro p hp
    simp only [spine, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hδ (ε, u) List.mem_cons_self
    · exact ih (fun t ht ↦ hδ t (List.mem_cons_of_mem _ ht)) p hp'

private def appendToJoin {n : ℕ} (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n))
    (r : BraidWord n) : BraidWord n × List (ℤˣ × BraidWord n) :=
  match segs.reverse with
  | [] => (u₀ ++ r, [])
  | (ε, v) :: revRest => (u₀, revRest.reverse ++ [(ε, v ++ r)])

private lemma appendToJoin_spec {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs : List (ℤˣ × BraidWord n)) (r : BraidWord n) :
    joinSegs i (appendToJoin u₀ segs r).1 (appendToJoin u₀ segs r).2 =
        joinSegs i u₀ segs ++ r ∧
      spine i (BraidWord.toBraid (appendToJoin u₀ segs r).1) (appendToJoin u₀ segs r).2 =
        spine i (BraidWord.toBraid u₀) segs ∧
      ((∀ x ∈ u₀, i < x.1) → (∀ s ∈ segs, ∀ x ∈ s.2, i < x.1) → (∀ x ∈ r, i < x.1) →
        (∀ x ∈ (appendToJoin u₀ segs r).1, i < x.1) ∧
          (∀ s ∈ (appendToJoin u₀ segs r).2, ∀ x ∈ s.2, i < x.1)) := by
  induction segs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [appendToJoin, joinSegs], by simp [appendToJoin, spine], ?_⟩
    intro hu₀ _ hr
    refine ⟨fun x hx ↦ (List.mem_append.mp hx).elim (hu₀ x) (hr x), by simp [appendToJoin]⟩
  | append_singleton t s _ =>
    rcases s with ⟨ε, v⟩
    have hrev : (t ++ [(ε, v)]).reverse = (ε, v) :: t.reverse := by simp
    simp only [appendToJoin, hrev, List.reverse_reverse]
    refine ⟨?_, ?_, ?_⟩
    · simp [joinSegs, List.flatMap_append, List.append_assoc]
    · rw [spine_append, spine_append]
      simp [spine]
    · intro hu₀ hsegs hr
      refine ⟨hu₀, fun s' hs' x hx ↦ ?_⟩
      rcases List.mem_append.mp hs' with ht' | hs_eq
      · exact hsegs s' (List.mem_append_left _ ht') x hx
      · rw [List.mem_singleton] at hs_eq; subst hs_eq
        rcases List.mem_append.mp hx with hxv | hxr
        · exact hsegs (ε, v) (List.mem_append_right _ (List.mem_singleton_self _)) x hxv
        · exact hr x hxr

private noncomputable def pairWeight {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (a b : ℤˣ × BraidGroup n) : ℕ :=
  if a.1 = 1 ∧ b.1 = -1 then 1 + hDown F i a.2
  else if a.1 = -1 ∧ b.1 = 1 then 1 + hUp F i a.2
  else 0

private noncomputable def spinePot {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1)) :
    List (ℤˣ × BraidGroup n) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => pairWeight F i a b + spinePot F i (b :: rest)

private noncomputable def boundaryWeight {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (A B : List (ℤˣ × BraidGroup n)) : ℕ :=
  match A.getLast?, B.head? with
  | some a, some b => pairWeight F i a b
  | _, _ => 0

private lemma boundaryWeight_nil_right {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (A : List (ℤˣ × BraidGroup n)) : boundaryWeight F i A [] = 0 := by
  dsimp only [boundaryWeight]
  cases A.getLast? <;> rfl

private lemma spinePot_append {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (A B : List (ℤˣ × BraidGroup n)) :
    spinePot F i (A ++ B) = spinePot F i A + boundaryWeight F i A B + spinePot F i B := by
  induction A with
  | nil => simp [spinePot, boundaryWeight]
  | cons a t ih =>
    cases t with
    | nil =>
      cases B with
      | nil => simp [spinePot, boundaryWeight]
      | cons b rest => simp [spinePot, boundaryWeight]
    | cons a₂ t' =>
      have hgl : (a :: a₂ :: t').getLast? = (a₂ :: t').getLast? := by
        simp [List.getLast?_cons_cons]
      have hbw : boundaryWeight F i (a :: a₂ :: t') B = boundaryWeight F i (a₂ :: t') B := by
        simp only [boundaryWeight, hgl]
      simp only [List.cons_append, spinePot] at ih ⊢
      rw [ih, hbw]
      omega

private lemma spinePot_eq_zero_of_const_sign {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    {M : List (ℤˣ × BraidGroup n)} {δ : ℤˣ} (hM : ∀ p ∈ M, p.1 = δ) :
    spinePot F i M = 0 := by
  induction M with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have ha : a.1 = δ := hM a List.mem_cons_self
      have hb : b.1 = δ := hM b (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1ne : (1 : ℤˣ) ≠ -1 := by decide
      have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
      have hp : pairWeight F i a b = 0 := by
        rw [pairWeight, ha, hb]
        rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [h1ne, hm1ne]
      simp only [spinePot, hp, zero_add]
      exact ih fun p hp' ↦ hM p (List.mem_cons_of_mem _ hp')

private lemma spinePot_replace_lt {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (L M R : List (ℤˣ × BraidGroup n)) (ε δ : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hM_sign : ∀ p ∈ M, p.1 = δ)
    (hM_last : ∀ hne : M ≠ [],
      hDown F i (M.getLast hne).2 = hDown F i g₂ ∧
      hUp F i (M.getLast hne).2 = hUp F i g₂)
    (hL_lt : ∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).2 < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).2 < hUp F i g₁))
    (hg₂_lt : (ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
      (ε = -1 → hUp F i g₂ < hUp F i g₁)) :
    spinePot F i (L ++ M ++ R) < spinePot F i (L ++ [(ε, g₁), (-ε, g₂)] ++ R) := by
  have hM0 : spinePot F i M = 0 := spinePot_eq_zero_of_const_sign F i hM_sign
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
  have hrhs_fn : ∀ (L' R' : List (ℤˣ × BraidGroup n)),
      spinePot F i (L' ++ [(ε, g₁), (-ε, g₂)] ++ R') =
        spinePot F i L' + boundaryWeight F i L' [(ε, g₁), (-ε, g₂)] +
          pairWeight F i (ε, g₁) (-ε, g₂) +
          boundaryWeight F i [(ε, g₁), (-ε, g₂)] R' + spinePot F i R' := fun L' R' ↦ by
    rw [List.append_assoc, spinePot_append, spinePot_append]
    have hbwL : boundaryWeight F i L' ([(ε, g₁), (-ε, g₂)] ++ R') =
        boundaryWeight F i L' [(ε, g₁), (-ε, g₂)] := by
      simp [boundaryWeight]
    rw [hbwL]
    simp only [spinePot, add_zero]
    omega
  rcases M with _ | ⟨m₀, m'⟩
  · rw [List.append_nil, spinePot_append, hrhs_fn]
    rcases L with _ | ⟨a₀, l'⟩
    · simp only [boundaryWeight, List.getLast?_nil, pairWeight]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
    · have hLne : a₀ :: l' ≠ [] := List.cons_ne_nil a₀ l'
      let a := (a₀ :: l').getLast hLne
      have hLgl : (a₀ :: l').getLast? = some a := List.getLast?_eq_some_getLast hLne
      have ha_lt : (ε = 1 → hDown F i a.2 < hDown F i g₁) ∧
          (ε = -1 → hUp F i a.2 < hUp F i g₁) := hL_lt hLne
      rcases R with _ | ⟨b, r'⟩
      · simp only [boundaryWeight, hLgl, List.head?_nil, List.head?_cons, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have _ := ha_lt.1 rfl
          rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            simp only [ha1, h1ne, hm1ne, true_and, false_and, ↓reduceIte] <;> omega
        · have _ := ha_lt.2 rfl
          rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            simp only [ha1, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
      · simp only [boundaryWeight, hLgl, List.head?_cons, List.getLast?_cons_cons,
          List.getLast?_singleton, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have _ := ha_lt.1 rfl
          rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [ha1, hb1, h1ne, hm1ne, true_and, false_and, ↓reduceIte] <;> omega
        · have _ := ha_lt.2 rfl
          rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [ha1, hb1, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
  · have hMne : m₀ :: m' ≠ [] := List.cons_ne_nil m₀ m'
    have hM_hd : m₀.1 = δ := hM_sign m₀ List.mem_cons_self
    let mLast := (m₀ :: m').getLast hMne
    have hM_gl_eq : (m₀ :: m').getLast? = some mLast := List.getLast?_eq_some_getLast hMne
    have hmLast_sign : mLast.1 = δ := hM_sign mLast (List.getLast_mem hMne)
    have hmLast_down : hDown F i mLast.2 = hDown F i g₂ := (hM_last hMne).1
    have hmLast_up : hUp F i mLast.2 = hUp F i g₂ := (hM_last hMne).2
    have hlhs_fn : ∀ (L' R' : List (ℤˣ × BraidGroup n)),
        spinePot F i (L' ++ m₀ :: m' ++ R') =
          spinePot F i L' + boundaryWeight F i L' (m₀ :: m') +
            boundaryWeight F i (m₀ :: m') R' + spinePot F i R' := fun L' R' ↦ by
      rw [List.append_assoc, spinePot_append, spinePot_append, hM0, zero_add]
      have hbw1 : boundaryWeight F i L' (m₀ :: m' ++ R') = boundaryWeight F i L' (m₀ :: m') := by
        simp [boundaryWeight]
      rw [hbw1]
      omega
    rw [hlhs_fn, hrhs_fn]
    rcases L with _ | ⟨a₀, l'⟩
    · rcases R with _ | ⟨b, r'⟩
      · rw [boundaryWeight_nil_right, boundaryWeight_nil_right]
        simp only [boundaryWeight, List.getLast?_nil, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
      · simp only [boundaryWeight, List.getLast?_nil, hM_gl_eq, List.head?_cons,
          List.getLast?_cons_cons, List.getLast?_singleton, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have _ := hg₂_lt.1 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [hmLast_sign, hb1, hmLast_down, hmLast_up, h1ne, hm1ne, true_and,
              false_and, ↓reduceIte] <;> omega
        · have _ := hg₂_lt.2 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [hmLast_sign, hb1, hmLast_down, hmLast_up, h1ne, hm1ne, true_and,
              false_and, ↓reduceIte, neg_neg] <;> omega
    · have hLne : a₀ :: l' ≠ [] := List.cons_ne_nil a₀ l'
      let a := (a₀ :: l').getLast hLne
      have hLgl : (a₀ :: l').getLast? = some a := List.getLast?_eq_some_getLast hLne
      have ha_lt : (ε = 1 → hDown F i a.2 < hDown F i g₁) ∧
          (ε = -1 → hUp F i a.2 < hUp F i g₁) := hL_lt hLne
      rcases R with _ | ⟨b, r'⟩
      · rw [boundaryWeight_nil_right, boundaryWeight_nil_right]
        simp only [boundaryWeight, hLgl, List.head?_cons, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have _ := ha_lt.1 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            simp only [ha1, hM_hd, h1ne, hm1ne, true_and, false_and, ↓reduceIte] <;> omega
        · have _ := ha_lt.2 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            simp only [ha1, hM_hd, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
      · simp only [boundaryWeight, hLgl, hM_gl_eq, List.head?_cons, List.getLast?_cons_cons,
          List.getLast?_singleton, pairWeight]
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have _ := ha_lt.1 rfl; have _ := hg₂_lt.1 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [ha1, hb1, hM_hd, hmLast_sign, hmLast_down, hmLast_up, h1ne, hm1ne,
              true_and, false_and, ↓reduceIte] <;> omega
        · have _ := ha_lt.2 rfl; have _ := hg₂_lt.2 rfl
          rcases Int.units_eq_one_or δ with rfl | rfl <;>
            rcases Int.units_eq_one_or a.1 with ha1 | ha1 <;>
            rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
            simp only [ha1, hb1, hM_hd, hmLast_sign, hmLast_down, hmLast_up, h1ne, hm1ne,
              true_and, false_and, ↓reduceIte, neg_neg] <;> omega

/-! ### 3. Termination of Handle Reduction by Double Induction -/

private lemma all_same_sign_or_exists_adj_opp {n : ℕ} (segs : List (ℤˣ × BraidWord n)) :
    ((∀ s ∈ segs, s.1 = 1) ∨ (∀ s ∈ segs, s.1 = -1)) ∨
      ∃ (segs₁ segs₂ : List (ℤˣ × BraidWord n)) (ε : ℤˣ) (u₁ u₂ : BraidWord n),
        segs = segs₁ ++ (ε, u₁) :: (-ε, u₂) :: segs₂ := by
  induction segs with
  | nil => exact Or.inl (Or.inl fun _ h ↦ (List.not_mem_nil h).elim)
  | cons s rest ih =>
    rcases s with ⟨ε₁, u₁⟩
    cases rest with
    | nil =>
      rcases Int.units_eq_one_or ε₁ with rfl | rfl
      · exact Or.inl (Or.inl fun t ht ↦ by rw [List.mem_singleton.mp ht])
      · exact Or.inl (Or.inr fun t ht ↦ by rw [List.mem_singleton.mp ht])
    | cons s₂ rest' =>
      rcases s₂ with ⟨ε₂, u₂⟩
      by_cases heq : ε₁ = ε₂
      · subst heq
        rcases ih with (h1 | hm1) | ⟨s1, s2, ε, v1, v2, hrest⟩
        · refine Or.inl (Or.inl fun t ht ↦ ?_)
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact h1 (ε₁, u₂) List.mem_cons_self
          · exact h1 t ht'
        · refine Or.inl (Or.inr fun t ht ↦ ?_)
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hm1 (ε₁, u₂) List.mem_cons_self
          · exact hm1 t ht'
        · exact Or.inr ⟨(ε₁, u₁) :: s1, s2, ε, v1, v2, by simp [hrest]⟩
      · have hopp : ε₂ = -ε₁ := by
          rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
            rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp_all
        subst hopp
        exact Or.inr ⟨[], rest', ε₁, u₁, u₂, rfl⟩

private lemma permitted_of_handleFree_above {n : ℕ} {i : Fin (n - 1)} {u : BraidWord n}
    (hgt : ∀ x ∈ u, i < x.1) (hhf : HandleFree u) :
    (∀ x ∈ u, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1) ∨
      (∀ x ∈ u, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = -1) := by
  by_cases hlt : (i : ℕ) + 1 < n - 1
  · let j : Fin (n - 1) := ⟨(i : ℕ) + 1, hlt⟩
    have hle : ∀ x ∈ u, j ≤ x.1 := fun x hx ↦ by
      have : (i : ℕ) < (x.1 : ℕ) := hgt x hx
      change (i : ℕ) + 1 ≤ (x.1 : ℕ)
      omega
    by_cases hp : (j, (1 : ℤˣ)) ∈ u
    · refine Or.inl fun x hx hadj ↦ ?_
      have hxj : x.1 = j := Fin.ext hadj
      rcases Int.units_eq_one_or x.2 with h2 | h2
      · exact h2
      · exfalso
        have hm : (j, (-1 : ℤˣ)) ∈ u := by
          have : x = (j, -1) := Prod.ext hxj h2
          exact this ▸ hx
        obtain ⟨p, h, q, hu_eq, hh⟩ := exists_handle_of_both_signs hle hp hm
        exact handleFree_iff.mp hhf p h q j hu_eq hh
    · refine Or.inr fun x hx hadj ↦ ?_
      have hxj : x.1 = j := Fin.ext hadj
      rcases Int.units_eq_one_or x.2 with h2 | h2
      · exact absurd ((Prod.ext hxj h2 : x = (j, 1)) ▸ hx) hp
      · exact h2
  · refine Or.inl fun x _ hadj ↦ ?_
    have := x.1.isLt
    omega

private lemma mem_reduceBody_eq_i_sign {n : ℕ} {i : Fin (n - 1)} {ε δ : ℤˣ} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.1) (hδ : ∀ x ∈ v, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = δ) :
    ∀ y ∈ reduceBody i ε v, y.1 = i → y.2 = δ := by
  intro y hy hyi
  rw [reduceBody_def, List.mem_flatMap] at hy
  rcases hy with ⟨x, hxv, hyx⟩
  have hx := hgt x hxv
  rw [reduceLetter_def] at hyx
  split_ifs at hyx with hadj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
    rcases hyx with rfl | rfl | rfl
    · exact absurd (hyi ▸ hx) (lt_irrefl i)
    · exact hδ x hxv hadj
    · exact absurd (hyi ▸ hx) (lt_irrefl i)
  · rw [List.mem_singleton] at hyx
    subst hyx
    exact absurd (hyi ▸ hx) (lt_irrefl i)

private lemma reduceBlocks_handleFree {n : ℕ} {i : Fin (n - 1)}
    (ihAbove : ∀ (z₁ z₂ : BraidGroup n) (u : BraidWord n),
      (∀ x ∈ u, (i : ℕ) + 1 ≤ (x.1 : ℕ)) → InInterval z₁ z₂ u →
        ∃ u' : BraidWord n, BraidWord.toBraid u' = BraidWord.toBraid u ∧
          (∀ x ∈ u', (i : ℕ) + 1 ≤ (x.1 : ℕ)) ∧ InInterval z₁ z₂ u' ∧ HandleFree u') :
    ∀ (segs : List (ℤˣ × BraidWord n)) (u₀ : BraidWord n) (z₁ z₂ : BraidGroup n),
      (∀ x ∈ u₀, i < x.1) → (∀ s ∈ segs, ∀ x ∈ s.2, i < x.1) →
      InInterval z₁ z₂ (joinSegs i u₀ segs) →
      ∃ (u₀' : BraidWord n) (segs' : List (ℤˣ × BraidWord n)),
        BraidWord.toBraid u₀' = BraidWord.toBraid u₀ ∧
        BraidWord.toBraid (joinSegs i u₀' segs') = BraidWord.toBraid (joinSegs i u₀ segs) ∧
        (∀ base : BraidGroup n, spine i base segs' = spine i base segs) ∧
        (∀ x ∈ u₀', i < x.1) ∧ (∀ s ∈ segs', ∀ x ∈ s.2, i < x.1) ∧
        HandleFree u₀' ∧ (∀ s ∈ segs', HandleFree s.2) ∧
        InInterval z₁ z₂ (joinSegs i u₀' segs') := by
  intro segs
  induction segs with
  | nil =>
    intro u₀ z₁ z₂ hu₀ _ hint
    rw [joinSegs_nil] at hint
    obtain ⟨u₀', hb, hge, hint', hhf⟩ :=
      ihAbove z₁ z₂ u₀ (fun x hx ↦ Nat.succ_le_of_lt (hu₀ x hx)) hint
    refine ⟨u₀', [], hb, by simpa [joinSegs_nil] using hb, fun _ ↦ rfl,
      fun x hx ↦ Nat.lt_of_succ_le (hge x hx), by simp, hhf, by simp,
      by simpa [joinSegs_nil] using hint'⟩
  | cons s rest ih =>
    intro u₀ z₁ z₂ hu₀ hsegs hint
    rcases s with ⟨ε, u⟩
    have hsplit : joinSegs i u₀ ((ε, u) :: rest) =
        u₀ ++ [(i, ε)] ++ joinSegs i u rest := by
      simp [joinSegs, List.flatMap_cons, List.append_assoc]
    rw [hsplit, List.append_assoc, inInterval_append_iff, inInterval_append_iff] at hint
    rcases hint with ⟨hint_u₀, hint_sig, hint_rest⟩
    obtain ⟨u₀', hb₀, hge₀, hint_u₀', hhf₀⟩ :=
      ihAbove z₁ z₂ u₀ (fun x hx ↦ Nat.succ_le_of_lt (hu₀ x hx)) hint_u₀
    have hu_gt : ∀ x ∈ u, i < x.1 := hsegs (ε, u) List.mem_cons_self
    have hrest_gt : ∀ t ∈ rest, ∀ x ∈ t.2, i < x.1 :=
      fun t ht ↦ hsegs t (List.mem_cons_of_mem _ ht)
    obtain ⟨u', rest', hbu, hbj, hsp, hu'_gt, hrest'_gt, hhfu, hhfrest, hint_rest'⟩ :=
      ih u _ _ hu_gt hrest_gt hint_rest
    refine ⟨u₀', (ε, u') :: rest', hb₀, ?_, ?_,
      fun x hx ↦ Nat.lt_of_succ_le (hge₀ x hx), ?_, hhf₀, ?_, ?_⟩
    · have hsplit' : joinSegs i u₀' ((ε, u') :: rest') =
          u₀' ++ [(i, ε)] ++ joinSegs i u' rest' := by
        simp [joinSegs, List.flatMap_cons, List.append_assoc]
      rw [hsplit, hsplit', BraidWord.toBraid_append, BraidWord.toBraid_append,
        BraidWord.toBraid_append, BraidWord.toBraid_append, hb₀, hbj]
    · intro base
      simp only [spine, hbu]
      exact congrArg _ (hsp _)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hu'_gt
      · exact hrest'_gt t ht'
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hhfu
      · exact hhfrest t ht'
    · have hsplit' : joinSegs i u₀' ((ε, u') :: rest') =
          u₀' ++ [(i, ε)] ++ joinSegs i u' rest' := by
        simp [joinSegs, List.flatMap_cons, List.append_assoc]
      rw [hsplit', List.append_assoc, inInterval_append_iff, inInterval_append_iff]
      refine ⟨hint_u₀', by rwa [hb₀], by rwa [hb₀]⟩

private lemma exists_handleFree_of_ge {n : ℕ} :
    ∀ (k : ℕ) (i0 : ℕ), n - 1 ≤ i0 + k →
      ∀ (z₁ z₂ : BraidGroup n) (w : BraidWord n),
        (∀ x ∈ w, i0 ≤ (x.1 : ℕ)) → InInterval z₁ z₂ w →
        ∃ w' : BraidWord n, BraidWord.toBraid w' = BraidWord.toBraid w ∧
          (∀ x ∈ w', i0 ≤ (x.1 : ℕ)) ∧ InInterval z₁ z₂ w' ∧ HandleFree w' := by
  intro k
  induction k with
  | zero =>
    intro i0 hi0 z₁ z₂ w hge hint
    have hnil : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ =>
        have h1 : i0 ≤ (x.1 : ℕ) := hge x List.mem_cons_self
        have h2 : (x.1 : ℕ) < n - 1 := x.1.isLt
        omega
    subst hnil
    exact ⟨[], rfl, by simp, hint, handleFree_nil⟩
  | succ k ihk =>
    intro i0 hi0 z₁ z₂ w hge hint
    by_cases hilt : i0 < n - 1
    · let i : Fin (n - 1) := ⟨i0, hilt⟩
      have ihAbove : ∀ (a₁ a₂ : BraidGroup n) (u : BraidWord n),
          (∀ x ∈ u, (i : ℕ) + 1 ≤ (x.1 : ℕ)) → InInterval a₁ a₂ u →
          ∃ u' : BraidWord n, BraidWord.toBraid u' = BraidWord.toBraid u ∧
            (∀ x ∈ u', (i : ℕ) + 1 ≤ (x.1 : ℕ)) ∧ InInterval a₁ a₂ u' ∧ HandleFree u' :=
        fun a₁ a₂ u ↦ ihk ((i : ℕ) + 1) (by change n - 1 ≤ i0 + 1 + k; omega) a₁ a₂ u
      obtain ⟨F, hF⟩ := exists_interval_finset z₁ z₂
      have hinner : ∀ (m : ℕ) (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n)),
          (∀ x ∈ u₀, i < x.1) → (∀ s ∈ segs, ∀ x ∈ s.2, i < x.1) →
          InInterval z₁ z₂ (joinSegs i u₀ segs) →
          spinePot F i (spine i (BraidWord.toBraid u₀) segs) = m →
          ∃ w' : BraidWord n, BraidWord.toBraid w' = BraidWord.toBraid (joinSegs i u₀ segs) ∧
            (∀ x ∈ w', i ≤ x.1) ∧ InInterval z₁ z₂ w' ∧ HandleFree w' := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro u₀ segs hu₀ hsegs hint_j hm
          obtain ⟨u₀', segs', hbu₀', hbj, hsp_all, hu₀'_gt, hsegs'_gt, hhfu₀', hhfsegs', hint'⟩ :=
            reduceBlocks_handleFree ihAbove segs u₀ z₁ z₂ hu₀ hsegs hint_j
          have hsp : spine i (BraidWord.toBraid u₀') segs' =
              spine i (BraidWord.toBraid u₀) segs := by
            rw [hbu₀']; exact hsp_all (BraidWord.toBraid u₀)
          rcases all_same_sign_or_exists_adj_opp segs' with hsame |
            ⟨segs₁, segs₂, ε, u_s, u_next, hsegs'_eq⟩
          · exact ⟨joinSegs i u₀' segs', hbj, le_fst_of_mem_joinSegs hu₀'_gt hsegs'_gt, hint',
              handleFree_joinSegs_of_same_sign hu₀'_gt hsegs'_gt hhfu₀' hhfsegs' hsame⟩
          · have hsegs₁_gt : ∀ s ∈ segs₁, ∀ x ∈ s.2, i < x.1 := fun s hs ↦
              hsegs'_gt s (hsegs'_eq ▸ List.mem_append_left _ hs)
            have hus_gt : ∀ x ∈ u_s, i < x.1 :=
              hsegs'_gt (ε, u_s) (hsegs'_eq ▸ List.mem_append_right _ List.mem_cons_self)
            have hus_hf : HandleFree u_s :=
              hhfsegs' (ε, u_s) (hsegs'_eq ▸ List.mem_append_right _ List.mem_cons_self)
            have hunext_gt : ∀ x ∈ u_next, i < x.1 :=
              hsegs'_gt (-ε, u_next)
                (hsegs'_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hsegs₂_gt : ∀ s ∈ segs₂, ∀ x ∈ s.2, i < x.1 := fun s hs ↦
              hsegs'_gt s (hsegs'_eq ▸ List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
            have hperm := permitted_of_handleFree_above hus_gt hus_hf
            let δ : ℤˣ := by
              classical
              exact if ∀ x ∈ u_s, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = 1 then 1 else -1
            have hδ : ∀ x ∈ u_s, (x.1 : ℕ) = (i : ℕ) + 1 → x.2 = δ := by
              dsimp only [δ]
              split_ifs with h1
              · exact h1
              · exact hperm.resolve_left h1
            have hdecomp : joinSegs i u₀' segs' =
                joinSegs i u₀' segs₁ ++ ((i, ε) :: u_s ++ [(i, -ε)]) ++
                  (u_next ++ segs₂.flatMap fun s ↦ (i, s.1) :: s.2) := by
              rw [hsegs'_eq]
              simp [joinSegs, List.flatMap_append, List.flatMap_cons, List.append_assoc]
            let w₁ : BraidWord n :=
              joinSegs i u₀' segs₁ ++ reduceBody i ε u_s ++
                (u_next ++ segs₂.flatMap fun s ↦ (i, s.1) :: s.2)
            have hw₁_braid : BraidWord.toBraid w₁ = BraidWord.toBraid (joinSegs i u₀' segs') := by
              dsimp only [w₁]
              rw [hdecomp]
              simp only [BraidWord.toBraid_append, toBraid_reduceBody_eq_handle ε hus_gt]
            have hw₁_int : InInterval z₁ z₂ w₁ :=
              inInterval_replace_handle hus_gt hperm (hdecomp ▸ hint')
            obtain ⟨r₀, rsegs, hr_eq, hr₀_gt, hrsegs_gt⟩ :=
              exists_joinSegs i (reduceBody i ε u_s) (le_fst_of_mem_reduceBody hus_gt)
            have hrsegs_sign : ∀ s ∈ rsegs, s.1 = δ :=
              mem_joinSegs_eq_i_sign (hr_eq ▸ mem_reduceBody_eq_i_sign hus_gt hδ)
            let p₁ := appendToJoin u₀' segs₁ r₀
            have hp₁ := appendToJoin_spec i u₀' segs₁ r₀
            let p₂ := appendToJoin p₁.1 (p₁.2 ++ rsegs) u_next
            have hp₂ := appendToJoin_spec i p₁.1 (p₁.2 ++ rsegs) u_next
            let u₀'' := p₂.1
            let segs'' := p₂.2 ++ segs₂
            have hp₁_gt := hp₁.2.2 hu₀'_gt hsegs₁_gt hr₀_gt
            have hp₁r_gt : ∀ s ∈ p₁.2 ++ rsegs, ∀ x ∈ s.2, i < x.1 := fun s hs ↦
              (List.mem_append.mp hs).elim (hp₁_gt.2 s) (hrsegs_gt s)
            have hp₂_gt := hp₂.2.2 hp₁_gt.1 hp₁r_gt hunext_gt
            have hsegs''_gt : ∀ s ∈ segs'', ∀ x ∈ s.2, i < x.1 := fun s hs ↦
              (List.mem_append.mp hs).elim (hp₂_gt.2 s) (hsegs₂_gt s)
            have hjoin'' : joinSegs i u₀'' segs'' = w₁ := by
              dsimp only [u₀'', segs'', w₁]
              rw [joinSegs_append_segs, hp₂.1, joinSegs_append_segs, hp₁.1]
              simp only [List.append_assoc]
              congr 1
              rw [← List.append_assoc, ← joinSegs, ← hr_eq]
            let a := BraidWord.toBraid (joinSegs i u₀' segs₁)
            let g₁ := a * sigma i ^ (ε : ℤ)
            let g₂ := g₁ * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
            let L := spine i (BraidWord.toBraid u₀') segs₁
            let M := spine i (a * BraidWord.toBraid r₀) rsegs
            let R := spine i (g₂ * BraidWord.toBraid u_next) segs₂
            have hsp_old : spine i (BraidWord.toBraid u₀') segs' =
                L ++ [(ε, g₁), (-ε, g₂)] ++ R := by
              rw [hsegs'_eq, spine_append, List.append_assoc]
              congr 1
              rw [← toBraid_joinSegs]
              simp only [spine, List.cons_append, List.nil_append, Units.val_neg, a, g₁, g₂, R]
            have hbase_p₁ : BraidWord.toBraid p₁.1 * segsToBraid i p₁.2 =
                a * BraidWord.toBraid r₀ := by
              rw [← toBraid_joinSegs, hp₁.1, BraidWord.toBraid_append]
            have hred_braid : a * BraidWord.toBraid r₀ * segsToBraid i rsegs = g₂ := by
              rw [mul_assoc, ← toBraid_joinSegs, ← hr_eq, toBraid_reduceBody ε hus_gt]
              simp only [g₁, g₂, zpow_neg, mul_assoc]
            have hbase_p₂ : BraidWord.toBraid p₂.1 * segsToBraid i p₂.2 =
                g₂ * BraidWord.toBraid u_next := by
              rw [← toBraid_joinSegs, hp₂.1, BraidWord.toBraid_append, toBraid_joinSegs,
                segsToBraid, List.flatMap_append, BraidWord.toBraid_append, ← segsToBraid,
                ← segsToBraid, ← mul_assoc, hbase_p₁, hred_braid]
            have hsp_new : spine i (BraidWord.toBraid u₀'') segs'' = L ++ M ++ R := by
              dsimp only [u₀'', segs'']
              rw [spine_append, hbase_p₂, hp₂.2.1, spine_append, hp₁.2.1, hbase_p₁]
            have hM_sign : ∀ p ∈ M, p.1 = δ := spine_sign_mem hrsegs_sign
            have hM_last : ∀ hne : M ≠ [],
                hDown F i (M.getLast hne).2 = hDown F i g₂ ∧
                hUp F i (M.getLast hne).2 = hUp F i g₂ := by
              intro hne
              obtain ⟨h, hh, heq⟩ := spine_getLast_above (a * BraidWord.toBraid r₀) hrsegs_gt hne
              rw [hred_braid] at heq
              rw [← heq]
              exact ⟨(hDown_mul_above F _ hh).symm, (hUp_mul_above F _ hh).symm⟩
            have hold_mem : ∀ p ∈ L ++ [(ε, g₁), (-ε, g₂)] ++ R, p.2 ∈ F := by
              rw [← hsp_old]
              exact spine_mem_finset hF hint'
            have hL_lt : ∀ hne : L ≠ [],
                (ε = 1 → hDown F i (L.getLast hne).2 < hDown F i g₁) ∧
                (ε = -1 → hUp F i (L.getLast hne).2 < hUp F i g₁) := by
              intro hne
              obtain ⟨h, hh, heq⟩ := spine_getLast_above (BraidWord.toBraid u₀') hsegs₁_gt hne
              rw [← toBraid_joinSegs] at heq
              have hLmem : (L.getLast hne).2 ∈ F :=
                hold_mem (L.getLast hne)
                  (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem hne)))
              constructor
              · intro hε
                have hg₁_eq : g₁ = (L.getLast hne).2 * h * sigma i := by
                  dsimp only [g₁, a]
                  rw [← heq, hε, Units.val_one, zpow_one]
                exact hDown_lt_of_ltAt hLmem (hg₁_eq ▸ ltAt_mul_above_sigma _ hh)
              · intro hε
                have hg₁_eq : g₁ = (L.getLast hne).2 * h * (sigma i)⁻¹ := by
                  dsimp only [g₁, a]
                  rw [← heq, hε, Units.val_neg, Units.val_one, zpow_neg_one]
                exact hUp_lt_of_ltAt hLmem (hg₁_eq ▸ ltAt_mul_above_sigma_inv _ hh)
            have hg₂_mem : g₂ ∈ F :=
              hold_mem (-ε, g₂) (List.mem_append_left _ (List.mem_append_right _ (by simp)))
            have hus_above : AboveAt i (BraidWord.toBraid u_s) := ⟨u_s, rfl, hus_gt⟩
            have hg₂_lt : (ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
                (ε = -1 → hUp F i g₂ < hUp F i g₁) := by
              constructor
              · intro hε
                have hg₂_eq : g₂ = g₁ * BraidWord.toBraid u_s * (sigma i)⁻¹ := by
                  dsimp only [g₂]
                  rw [hε, Units.val_one, zpow_neg_one]
                exact hDown_lt_of_ltAt hg₂_mem (hg₂_eq ▸ ltAt_mul_above_sigma_inv g₁ hus_above)
              · intro hε
                have hg₂_eq : g₂ = g₁ * BraidWord.toBraid u_s * sigma i := by
                  dsimp only [g₂]
                  rw [hε, Units.val_neg, Units.val_one, neg_neg, zpow_one]
                exact hUp_lt_of_ltAt hg₂_mem (hg₂_eq ▸ ltAt_mul_above_sigma g₁ hus_above)
            have hpot_lt : spinePot F i (spine i (BraidWord.toBraid u₀'') segs'') < m := by
              rw [← hm, ← hsp, hsp_old, hsp_new]
              exact spinePot_replace_lt F i L M R ε δ g₁ g₂ hM_sign hM_last hL_lt hg₂_lt
            obtain ⟨w', hw'_b, hw'_ge, hw'_int, hw'_hf⟩ :=
              ihm _ hpot_lt u₀'' segs'' hp₂_gt.1 hsegs''_gt (hjoin'' ▸ hw₁_int) rfl
            exact ⟨w', hw'_b.trans (by rw [hjoin'', hw₁_braid, hbj]), hw'_ge, hw'_int, hw'_hf⟩
      obtain ⟨u₀, segs, hw_eq, hu₀, hsegs⟩ :=
        exists_joinSegs i w (fun x hx ↦ hge x hx)
      subst hw_eq
      obtain ⟨w', hb, hle', hint', hhf'⟩ :=
        hinner _ u₀ segs hu₀ hsegs hint rfl
      exact ⟨w', hb, fun x hx ↦ hle' x hx, hint', hhf'⟩
    · have hnil : w = [] := by
        cases w with
        | nil => rfl
        | cons x _ =>
          have h1 : i0 ≤ (x.1 : ℕ) := hge x List.mem_cons_self
          have h2 : (x.1 : ℕ) < n - 1 := x.1.isLt
          omega
      subst hnil
      exact ⟨[], rfl, by simp, hint, handleFree_nil⟩

/-- **Handle-Reduction Normal Form Existence**: every braid word `w` represents the same element of
`TauCeti.BraidGroup n` as a handle-free braid word `w'`. -/
theorem exists_handleFree_eq_toBraid {n : ℕ} (w : BraidWord n) :
    ∃ w' : BraidWord n, BraidWord.toBraid w' = BraidWord.toBraid w ∧ HandleFree w' := by
  obtain ⟨z₁, z₂, hint⟩ := exists_inInterval w
  obtain ⟨w', hb, _, _, hhf⟩ :=
    exists_handleFree_of_ge (n - 1) 0 (by omega) z₁ z₂ w (fun _ _ ↦ Nat.zero_le _) hint
  exact ⟨w', hb, hhf⟩

/-! ### 4. Dehornoy Trichotomy and Left-Orderability -/

private lemma exists_min_idx_of_ne_nil {n : ℕ} {w : BraidWord n} (hw : w ≠ []) :
    ∃ i : Fin (n - 1), (∃ x ∈ w, x.1 = i) ∧ ∀ x ∈ w, i ≤ x.1 := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a.1, ⟨a, List.mem_singleton_self _, rfl⟩,
        fun x hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl⟩
    | cons b t' =>
      obtain ⟨j, ⟨y, hy, hyj⟩, hle⟩ := ih (List.cons_ne_nil b t')
      rcases le_total a.1 j with haj | hja
      · refine ⟨a.1, ⟨a, List.mem_cons_self, rfl⟩, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact le_trans haj (hle x hx')
      · refine ⟨j, ⟨y, List.mem_cons_of_mem _ hy, hyj⟩, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hja
        · exact hle x hx'

/-- **Dehornoy Comparison (Trichotomy) Theorem**: every braid `b : TauCeti.BraidGroup n` is either
trivial, `σ`-positive (`b ∈ dehornoyPositiveCone n`), or `σ`-negative
(`b⁻¹ ∈ dehornoyPositiveCone n`). -/
theorem dehornoy_trichotomy (n : ℕ) (b : BraidGroup n) :
    b = 1 ∨ b ∈ dehornoyPositiveCone n ∨ b⁻¹ ∈ dehornoyPositiveCone n := by
  obtain ⟨w₀, hw₀⟩ := BraidWord.toBraid_surjective b
  obtain ⟨w, hwb, hhf⟩ := exists_handleFree_eq_toBraid w₀
  have hto : BraidWord.toBraid w = b := hwb.trans hw₀
  by_cases hnil : w = []
  · subst hnil
    exact Or.inl (hto.symm.trans BraidWord.toBraid_nil)
  · obtain ⟨i, ⟨x₀, hx₀, hx₀i⟩, hle⟩ := exists_min_idx_of_ne_nil hnil
    by_cases hp : (i, (1 : ℤˣ)) ∈ w
    · refine Or.inr (Or.inl (mem_dehornoyPositiveCone_iff.mpr
        ⟨w, hto, (isSigmaPositiveWord_iff w).mpr ⟨i, (isSigmaPositiveAt_iff i w).mpr
          ⟨⟨(i, 1), hp, rfl⟩, hle, fun x hx hxi ↦ ?_⟩⟩⟩))
      rcases Int.units_eq_one_or x.2 with h2 | h2
      · exact h2
      · exfalso
        have hm : (i, (-1 : ℤˣ)) ∈ w := (Prod.ext hxi h2 : x = (i, -1)) ▸ hx
        obtain ⟨p, h, q, heq, hh⟩ := exists_handle_of_both_signs hle hp hm
        exact handleFree_iff.mp hhf p h q i heq hh
    · let wInv : BraidWord n := w.reverse.map fun x ↦ (x.1, -x.2)
      have hwInv_toBraid : BraidWord.toBraid wInv = b⁻¹ := by
        rw [← hto]
        exact BraidWord.toBraid_reverse_map_neg w
      refine Or.inr (Or.inr (mem_dehornoyPositiveCone_iff.mpr
        ⟨wInv, hwInv_toBraid, (isSigmaPositiveWord_iff wInv).mpr
          ⟨i, (isSigmaPositiveAt_iff i wInv).mpr ⟨?_, ?_, ?_⟩⟩⟩))
      · exact ⟨(x₀.1, -x₀.2), List.mem_map.mpr ⟨x₀, List.mem_reverse.mpr hx₀, rfl⟩, hx₀i⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hle x (List.mem_reverse.mp hx)
      · intro y hy hyi
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxw : x ∈ w := List.mem_reverse.mp hx
        rcases Int.units_eq_one_or x.2 with h2 | h2
        · exact absurd ((Prod.ext hyi h2 : x = (i, 1)) ▸ hxw) hp
        · simp [h2]

/-- The Dehornoy `σ`-positive cone `dehornoyPositiveCone n` is a left positive cone on
`TauCeti.BraidGroup n`. -/
theorem isLeftPositiveCone_dehornoyPositiveCone (n : ℕ) :
    Group.IsLeftPositiveCone (dehornoyPositiveCone n) :=
  Group.isLeftPositiveCone_iff.mpr
    ⟨fun _ _ ha hb ↦ dehornoyPositiveCone_mul_mem ha hb,
      one_notMem_dehornoyPositiveCone n, dehornoy_trichotomy n⟩

/-- **Dehornoy's left-orderability theorem** (Dehornoy 1994): for every `n : ℕ`, Artin's braid
group `TauCeti.BraidGroup n` admits a left-invariant linear order (`Group.IsLeftOrderable`),
proved unconditionally under standard Lean axioms via handle reduction and Larue acyclicity. -/
theorem isLeftOrderable_of_handleReduction (n : ℕ) :
    Group.IsLeftOrderable (TauCeti.BraidGroup n) :=
  Group.isLeftOrderable_iff_exists_leftPositiveCone.mpr
    ⟨dehornoyPositiveCone n, isLeftPositiveCone_dehornoyPositiveCone n⟩

end PaperLib.BraidGroup
