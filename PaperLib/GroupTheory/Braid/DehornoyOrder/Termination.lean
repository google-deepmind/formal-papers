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
# Termination of Dehornoy Handle Reduction and Trichotomy

This module proves termination of permitted Dehornoy handle reduction, Dehornoy's comparison
trichotomy, and the left positive cone property of `dehornoyPositiveCone n` for all finite-strand
Artin braid groups `TauCeti.BraidGroup n` unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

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
  ∃ w : BraidWord n, BraidWord.toBraid w = b ∧ ∀ x ∈ w, i < x.fst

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
  refine ⟨w.reverse.map fun x ↦ (x.fst, -x.snd), BraidWord.toBraid_reverse_map_neg w,
    fun y hy ↦ ?_⟩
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
  · obtain ⟨hrF, hrx⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrF, ltAt_trans hrx hxy⟩
  · have hmem : x ∈ F.filter (fun r ↦ LtAt i r y) := Finset.mem_filter.mpr ⟨hxF, hxy⟩
    rw [← heq] at hmem
    obtain ⟨_, hxx⟩ := Finset.mem_filter.mp hmem
    exact ltAt_irrefl i x hxx

private lemma hUp_lt_of_ltAt {n : ℕ} {F : Finset (BraidGroup n)} {i : Fin (n - 1)}
    {x y : BraidGroup n} (hyF : y ∈ F) (hxy : LtAt i x y) :
    hUp F i y < hUp F i x := by
  classical
  dsimp only [hUp]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hrF, hyr⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrF, ltAt_trans hxy hyr⟩
  · have hmem : y ∈ F.filter (fun r ↦ LtAt i x r) := Finset.mem_filter.mpr ⟨hyF, hxy⟩
    rw [← heq] at hmem
    obtain ⟨_, hyy⟩ := Finset.mem_filter.mp hmem
    exact ltAt_irrefl i y hyy

/-! ### 2. Level-`i` Spine Decomposition and Peak-Valley Potential -/

private def joinSegs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs : List (ℤˣ × BraidWord n)) : BraidWord n :=
  u₀ ++ segs.flatMap fun s ↦ (i, s.fst) :: s.snd

private def segsToBraid {n : ℕ} (i : Fin (n - 1)) (segs : List (ℤˣ × BraidWord n)) :
    BraidGroup n :=
  BraidWord.toBraid (segs.flatMap fun s ↦ (i, s.fst) :: s.snd)

private lemma joinSegs_nil {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n) :
    joinSegs i u₀ [] = u₀ := by
  simp [joinSegs]

private lemma joinSegs_cons {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (ε : ℤˣ) (u : BraidWord n) (rest : List (ℤˣ × BraidWord n)) :
    joinSegs i u₀ ((ε, u) :: rest) = u₀ ++ [(i, ε)] ++ joinSegs i u rest := by
  simp [joinSegs, List.flatMap_cons, List.append_assoc]

private lemma joinSegs_append_segs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs₁ segs₂ : List (ℤˣ × BraidWord n)) :
    joinSegs i u₀ (segs₁ ++ segs₂) =
      joinSegs i u₀ segs₁ ++ segs₂.flatMap fun s ↦ (i, s.fst) :: s.snd := by
  simp [joinSegs, List.flatMap_append, List.append_assoc]

private lemma toBraid_joinSegs {n : ℕ} (i : Fin (n - 1)) (u₀ : BraidWord n)
    (segs : List (ℤˣ × BraidWord n)) :
    BraidWord.toBraid (joinSegs i u₀ segs) = BraidWord.toBraid u₀ * segsToBraid i segs := by
  rw [joinSegs, segsToBraid, BraidWord.toBraid_append]

private lemma exists_joinSegs {n : ℕ} (i : Fin (n - 1)) (w : BraidWord n)
    (hle : ∀ x ∈ w, i ≤ x.fst) :
    ∃ (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n)),
      w = joinSegs i u₀ segs ∧ (∀ x ∈ u₀, i < x.fst) ∧ (∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst) := by
  induction w with
  | nil =>
    exact ⟨[], [], by simp [joinSegs], by simp, by simp⟩
  | cons x t ih =>
    obtain ⟨u₀, segs, rfl, hu₀, hsegs⟩ := ih fun y hy ↦ hle y (List.mem_cons_of_mem _ hy)
    by_cases hxi : x.fst = i
    · refine ⟨[], (x.snd, u₀) :: segs, ?_, by simp, ?_⟩
      · rcases x with ⟨x1, x2⟩; dsimp only at hxi; subst x1
        simp [joinSegs]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hu₀
        · exact hsegs s hs'
    · have hgt : i < x.fst := lt_of_le_of_ne (hle x List.mem_cons_self) (Ne.symm hxi)
      refine ⟨x :: u₀, segs, by simp [joinSegs], ?_, hsegs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hgt
      · exact hu₀ y hy'

private lemma le_fst_of_mem_joinSegs {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)} (hu₀ : ∀ x ∈ u₀, i < x.fst)
    (hsegs : ∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst) :
    ∀ x ∈ joinSegs i u₀ segs, i ≤ x.fst := by
  intro x hx
  rw [joinSegs, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx0 | ⟨s, hs, hxs⟩
  · exact le_of_lt (hu₀ x hx0)
  · rcases List.mem_cons.mp hxs with rfl | hxs'
    · exact le_rfl
    · exact le_of_lt (hsegs s hs x hxs')

private lemma mem_joinSegs_eq_i_sign {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)} {δ : ℤˣ}
    (hall : ∀ x ∈ joinSegs i u₀ segs, x.fst = i → x.snd = δ) :
    ∀ s ∈ segs, s.fst = δ := by
  intro s hs
  have hmem : (i, s.fst) ∈ joinSegs i u₀ segs := by
    rw [joinSegs, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_cons_self⟩)
  exact hall (i, s.fst) hmem rfl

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
        Nat.add_sub_cancel_left a.length 1, List.drop_succ_cons, List.drop_zero,
        List.append_assoc, List.drop_append_of_le_length (by omega), ← List.append_assoc] at hdrop
      exact hdrop
    · exfalso
      have hidx : a.length < (p ++ h).length := by rw [List.length_append]; omega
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
      (∀ x ∈ h, x.fst ≠ i) →
      (∃ p' q', u₀ = p' ++ h ++ q') ∨ (∃ s ∈ segs, ∃ p' q', s.snd = p' ++ h ++ q') := by
  intro u₀ segs
  induction segs generalizing u₀ with
  | nil =>
    intro p h q heq _
    rw [joinSegs_nil] at heq
    exact Or.inl ⟨p, q, heq⟩
  | cons s rest ih =>
    intro p h q heq hno
    rw [joinSegs, List.flatMap_cons, List.cons_append] at heq
    have hsep : ¬ ((i, s.fst).fst ≠ i) := by simp
    rcases split_around_sep (fun x : Fin (n - 1) × ℤˣ ↦ x.fst ≠ i) u₀
        (s.snd ++ rest.flatMap fun s' ↦ (i, s'.fst) :: s'.snd) (i, s.fst) hsep p h q heq hno with
      hleft | ⟨p₁, q₁, hright⟩
    · exact Or.inl hleft
    · rw [← joinSegs] at hright
      rcases ih s.snd p₁ h q₁ hright hno with hs2 | ⟨s', hs', hrest⟩
      · exact Or.inr ⟨s, List.mem_cons_self, hs2⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ hs', hrest⟩

private lemma handleFree_joinSegs_of_same_sign {n : ℕ} {i : Fin (n - 1)} {u₀ : BraidWord n}
    {segs : List (ℤˣ × BraidWord n)}
    (hu₀_gt : ∀ x ∈ u₀, i < x.fst) (hsegs_gt : ∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst)
    (hu₀_hf : HandleFree u₀) (hsegs_hf : ∀ s ∈ segs, HandleFree s.snd)
    (hsame : (∀ s ∈ segs, s.fst = 1) ∨ (∀ s ∈ segs, s.fst = -1)) :
    HandleFree (joinSegs i u₀ segs) := by
  rw [handleFree_iff]
  rintro p h q j heq hhat
  rcases isHandleAt_iff.mp hhat with ⟨ε, v, rfl, hv⟩
  have hj_ge : i ≤ j :=
    le_fst_of_mem_joinSegs hu₀_gt hsegs_gt (j, ε) (by rw [heq]; simp)
  rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
  · have hsign_of : ∀ η : ℤˣ, (i, η) ∈ joinSegs i u₀ segs → ∃ s ∈ segs, s.fst = η := by
      intro η hmem
      rw [joinSegs, List.mem_append, List.mem_flatMap] at hmem
      rcases hmem with h0 | ⟨s, hs, hxs⟩
      · exact absurd (hu₀_gt (i, η) h0) (lt_irrefl i)
      · rcases List.mem_cons.mp hxs with heq' | hxs'
        · obtain ⟨_, hη⟩ := Prod.mk.inj heq'
          exact ⟨s, hs, hη.symm⟩
        · exact absurd (hsegs_gt s hs (i, η) hxs') (lt_irrefl i)
    obtain ⟨s₁, hs₁, hε1⟩ := hsign_of ε (by rw [heq]; simp)
    obtain ⟨s₂, hs₂, hε2⟩ := hsign_of (-ε) (by rw [heq]; simp)
    rcases hsame with h1 | hm1
    · have h1' : ε = 1 := hε1.symm.trans (h1 s₁ hs₁)
      have h2' : -ε = 1 := hε2.symm.trans (h1 s₂ hs₂)
      rw [h1'] at h2'; simp at h2'
    · have h1' : ε = -1 := hε1.symm.trans (hm1 s₁ hs₁)
      have h2' : -ε = -1 := hε2.symm.trans (hm1 s₂ hs₂)
      rw [h1'] at h2'; simp at h2'
  · have hno : ∀ x ∈ (j, ε) :: v ++ [(j, -ε)], x.fst ≠ i := by
      intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ne_of_gt hj_gt
      · exact ne_of_gt (lt_trans hj_gt (hv x hx))
      · exact ne_of_gt hj_gt
    rcases subword_no_i_in_joinSegs u₀ segs p ((j, ε) :: v ++ [(j, -ε)]) q heq hno with
      ⟨p', q', hu₀_eq⟩ | ⟨s, hs, p', q', hs_eq⟩
    · exact handleFree_iff.mp hu₀_hf p' _ q' j hu₀_eq (isHandleAt_mk j ε hv)
    · exact handleFree_iff.mp (hsegs_hf s hs) p' _ q' j hs_eq (isHandleAt_mk j ε hv)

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
    ∀ p ∈ spine i (BraidWord.toBraid u₀) segs, p.snd ∈ F := by
  induction segs generalizing u₀ with
  | nil => simp [spine]
  | cons s rest ih =>
    rcases s with ⟨ε, u⟩
    intro p hp
    simp only [spine, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have hpre : u₀ ++ [(i, ε)] <+: joinSegs i u₀ ((ε, u) :: rest) := by
        rw [joinSegs_cons]
        exact List.prefix_append _ _
      obtain ⟨h1, h2⟩ := inInterval_iff.mp hint (u₀ ++ [(i, ε)]) hpre
      rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one] at h1 h2
      exact hF _ h1 h2
    · have hjoin : joinSegs i u₀ ((ε, u) :: rest) = joinSegs i (u₀ ++ [(i, ε)] ++ u) rest := by
        rw [joinSegs_cons, joinSegs, joinSegs]
        simp only [List.append_assoc]
      have hbase : BraidWord.toBraid (u₀ ++ [(i, ε)] ++ u) =
          BraidWord.toBraid u₀ * sigma i ^ (ε : ℤ) * BraidWord.toBraid u := by
        simp [BraidWord.toBraid_append, BraidWord.toBraid_cons, mul_assoc]
      rw [hjoin] at hint
      rw [← hbase] at hp'
      exact ih hint p hp'

private lemma spine_getLast_above {n : ℕ} {i : Fin (n - 1)} (base : BraidGroup n)
    {segs : List (ℤˣ × BraidWord n)} (hgt : ∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst)
    (hne : spine i base segs ≠ []) :
    ∃ h : BraidGroup n, AboveAt i h ∧
      ((spine i base segs).getLast hne).snd * h = base * segsToBraid i segs := by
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
    {segs : List (ℤˣ × BraidWord n)} {δ : ℤˣ} (hδ : ∀ s ∈ segs, s.fst = δ) :
    ∀ p ∈ spine i base segs, p.fst = δ := by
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
    joinSegs i (appendToJoin u₀ segs r).fst (appendToJoin u₀ segs r).snd =
        joinSegs i u₀ segs ++ r ∧
      spine i (BraidWord.toBraid (appendToJoin u₀ segs r).fst) (appendToJoin u₀ segs r).snd =
        spine i (BraidWord.toBraid u₀) segs ∧
      ((∀ x ∈ u₀, i < x.fst) → (∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst) → (∀ x ∈ r, i < x.fst) →
        (∀ x ∈ (appendToJoin u₀ segs r).fst, i < x.fst) ∧
          (∀ s ∈ (appendToJoin u₀ segs r).snd, ∀ x ∈ s.snd, i < x.fst)) := by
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
  if a.fst = 1 ∧ b.fst = -1 then 1 + hDown F i a.snd
  else if a.fst = -1 ∧ b.fst = 1 then 1 + hUp F i a.snd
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
    {M : List (ℤˣ × BraidGroup n)} {δ : ℤˣ} (hM : ∀ p ∈ M, p.fst = δ) :
    spinePot F i M = 0 := by
  induction M with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have ha : a.fst = δ := hM a List.mem_cons_self
      have hb : b.fst = δ := hM b (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1ne : (1 : ℤˣ) ≠ -1 := by decide
      have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
      have hp : pairWeight F i a b = 0 := by
        rw [pairWeight, ha, hb]
        rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [h1ne, hm1ne]
      simp only [spinePot, hp, zero_add]
      exact ih fun p hp' ↦ hM p (List.mem_cons_of_mem _ hp')

/-- Boundary drop when replacing `[(ε, g₁), (-ε, g₂)]` by the empty list `[]`. -/
private lemma boundaryWeight_replace_nil_lt {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (L R : List (ℤˣ × BraidGroup n)) (ε : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hL_lt : ∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).snd < hUp F i g₁)) :
    boundaryWeight F i L R <
      boundaryWeight F i L [(ε, g₁), (-ε, g₂)] + pairWeight F i (ε, g₁) (-ε, g₂) +
        boundaryWeight F i [(ε, g₁), (-ε, g₂)] R := by
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
  rcases L with _ | ⟨a₀, l'⟩
  · simp only [boundaryWeight, List.getLast?_nil, pairWeight]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
  · have hLne : a₀ :: l' ≠ [] := List.cons_ne_nil a₀ l'
    let a := (a₀ :: l').getLast hLne
    have hLgl : (a₀ :: l').getLast? = some a := List.getLast?_eq_some_getLast hLne
    obtain ⟨ha_down, ha_up⟩ :
        (ε = 1 → hDown F i a.snd < hDown F i g₁) ∧
        (ε = -1 → hUp F i a.snd < hUp F i g₁) := hL_lt hLne
    rcases R with _ | ⟨b, r'⟩
    · simp only [boundaryWeight, hLgl, List.head?_nil, List.head?_cons, pairWeight]
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
    · simp only [boundaryWeight, hLgl, List.head?_cons, List.getLast?_cons_cons,
        List.getLast?_singleton, pairWeight]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · have _ := ha_down rfl
        rcases Int.units_eq_one_or a.fst with ha1 | ha1 <;>
          rcases Int.units_eq_one_or b.fst with hb1 | hb1 <;>
          simp only [ha1, hb1, h1ne, hm1ne, true_and, false_and, ↓reduceIte] <;> omega
      · have _ := ha_up rfl
        rcases Int.units_eq_one_or a.fst with ha1 | ha1 <;>
          rcases Int.units_eq_one_or b.fst with hb1 | hb1 <;>
          simp only [ha1, hb1, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega

/-- Same-sign case (`δ = ε`) of `boundaryWeight_replace_cons_lt`: left boundary weight is unchanged
and the right boundary weight drops below `pairWeight F i (ε, g₁) (-ε, g₂)`. -/
private lemma boundaryWeight_replace_cons_same_lt {n : ℕ} (F : Finset (BraidGroup n))
    (i : Fin (n - 1)) (L R : List (ℤˣ × BraidGroup n)) (m₀ : ℤˣ × BraidGroup n)
    (m' : List (ℤˣ × BraidGroup n)) (ε : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hM_hd : m₀.fst = ε)
    (hmLast_sign : ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).fst = ε)
    (hmLast_down : hDown F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hDown F i g₂)
    (hmLast_up : hUp F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hUp F i g₂)
    (hg₂_lt : (ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
      (ε = -1 → hUp F i g₂ < hUp F i g₁)) :
    boundaryWeight F i L (m₀ :: m') + boundaryWeight F i (m₀ :: m') R <
      boundaryWeight F i L [(ε, g₁), (-ε, g₂)] + pairWeight F i (ε, g₁) (-ε, g₂) +
        boundaryWeight F i [(ε, g₁), (-ε, g₂)] R := by
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
  have hMgl : (m₀ :: m').getLast? = some ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil m₀ m')
  have hbwL : boundaryWeight F i L (m₀ :: m') = boundaryWeight F i L [(ε, g₁), (-ε, g₂)] := by
    cases hL : L.getLast? with
    | none => simp [boundaryWeight, hL]
    | some a => simp [boundaryWeight, hL, pairWeight, hM_hd]
  rw [hbwL]
  suffices hR : boundaryWeight F i (m₀ :: m') R < pairWeight F i (ε, g₁) (-ε, g₂) by omega
  obtain ⟨hg₂_down, hg₂_up⟩ := hg₂_lt
  rcases R with _ | ⟨b, r'⟩
  · simp only [boundaryWeight, hMgl, List.head?_nil, pairWeight]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
  · simp only [boundaryWeight, hMgl, List.head?_cons, pairWeight, hmLast_sign,
      hmLast_down, hmLast_up]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have _ := hg₂_down rfl
      rcases Int.units_eq_one_or b.fst with hb1 | hb1 <;>
        simp only [hb1, h1ne, true_and, false_and, ↓reduceIte] <;> omega
    · have _ := hg₂_up rfl
      rcases Int.units_eq_one_or b.fst with hb1 | hb1 <;>
        simp only [hb1, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega

/-- Opposite-sign case (`δ = -ε`) of `boundaryWeight_replace_cons_lt`: right boundary weight is
unchanged and the left boundary weight drops below `pairWeight F i (ε, g₁) (-ε, g₂)`. -/
private lemma boundaryWeight_replace_cons_opp_lt {n : ℕ} (F : Finset (BraidGroup n))
    (i : Fin (n - 1)) (L R : List (ℤˣ × BraidGroup n)) (m₀ : ℤˣ × BraidGroup n)
    (m' : List (ℤˣ × BraidGroup n)) (ε : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hM_hd : m₀.fst = -ε)
    (hmLast_sign : ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).fst = -ε)
    (hmLast_down : hDown F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hDown F i g₂)
    (hmLast_up : hUp F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hUp F i g₂)
    (hL_lt : ∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).snd < hUp F i g₁)) :
    boundaryWeight F i L (m₀ :: m') + boundaryWeight F i (m₀ :: m') R <
      boundaryWeight F i L [(ε, g₁), (-ε, g₂)] + pairWeight F i (ε, g₁) (-ε, g₂) +
        boundaryWeight F i [(ε, g₁), (-ε, g₂)] R := by
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hm1ne : (-1 : ℤˣ) ≠ 1 := by decide
  have hMgl : (m₀ :: m').getLast? = some ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')) :=
    List.getLast?_eq_some_getLast (List.cons_ne_nil m₀ m')
  have hbwR : boundaryWeight F i (m₀ :: m') R = boundaryWeight F i [(ε, g₁), (-ε, g₂)] R := by
    cases hR : R.head? with
    | none => simp [boundaryWeight, hR]
    | some b =>
      simp [boundaryWeight, hMgl, hR, pairWeight, hmLast_sign, hmLast_down, hmLast_up]
  rw [hbwR]
  suffices hL : boundaryWeight F i L (m₀ :: m') < pairWeight F i (ε, g₁) (-ε, g₂) by omega
  rcases L with _ | ⟨a₀, l'⟩
  · simp only [boundaryWeight, List.getLast?_nil, pairWeight]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega
  · have hLne : a₀ :: l' ≠ [] := List.cons_ne_nil a₀ l'
    let a := (a₀ :: l').getLast hLne
    have hLgl : (a₀ :: l').getLast? = some a := List.getLast?_eq_some_getLast hLne
    obtain ⟨ha_down, ha_up⟩ :
      (ε = 1 → hDown F i a.snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i a.snd < hUp F i g₁) := hL_lt hLne
    simp only [boundaryWeight, hLgl, List.head?_cons, pairWeight, hM_hd]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have _ := ha_down rfl
      rcases Int.units_eq_one_or a.fst with ha1 | ha1 <;>
        simp only [ha1, hm1ne, true_and, false_and, ↓reduceIte] <;> omega
    · have _ := ha_up rfl
      rcases Int.units_eq_one_or a.fst with ha1 | ha1 <;>
        simp only [ha1, h1ne, hm1ne, true_and, false_and, ↓reduceIte, neg_neg] <;> omega

/-- Boundary drop when replacing `[(ε, g₁), (-ε, g₂)]` by a non-empty constant-sign block `M`. -/
private lemma boundaryWeight_replace_cons_lt {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (L R : List (ℤˣ × BraidGroup n)) (m₀ : ℤˣ × BraidGroup n) (m' : List (ℤˣ × BraidGroup n))
    (ε δ : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hM_hd : m₀.fst = δ)
    (hmLast_sign : ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).fst = δ)
    (hmLast_down : hDown F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hDown F i g₂)
    (hmLast_up : hUp F i ((m₀ :: m').getLast (List.cons_ne_nil m₀ m')).snd = hUp F i g₂)
    (hL_lt : ∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).snd < hUp F i g₁))
    (hg₂_lt : (ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
      (ε = -1 → hUp F i g₂ < hUp F i g₁)) :
    boundaryWeight F i L (m₀ :: m') + boundaryWeight F i (m₀ :: m') R <
      boundaryWeight F i L [(ε, g₁), (-ε, g₂)] + pairWeight F i (ε, g₁) (-ε, g₂) +
        boundaryWeight F i [(ε, g₁), (-ε, g₂)] R := by
  by_cases hδε : δ = ε
  · exact boundaryWeight_replace_cons_same_lt F i L R m₀ m' ε g₁ g₂
      (hδε ▸ hM_hd) (hδε ▸ hmLast_sign) hmLast_down hmLast_up hg₂_lt
  · have hδ_neg : δ = -ε := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;> simp_all
    exact boundaryWeight_replace_cons_opp_lt F i L R m₀ m' ε g₁ g₂
      (hδ_neg ▸ hM_hd) (hδ_neg ▸ hmLast_sign) hmLast_down hmLast_up hL_lt

private lemma spinePot_replace_lt {n : ℕ} (F : Finset (BraidGroup n)) (i : Fin (n - 1))
    (L M R : List (ℤˣ × BraidGroup n)) (ε δ : ℤˣ) (g₁ g₂ : BraidGroup n)
    (hM_sign : ∀ p ∈ M, p.fst = δ)
    (hM_last : ∀ hne : M ≠ [],
      hDown F i (M.getLast hne).snd = hDown F i g₂ ∧
      hUp F i (M.getLast hne).snd = hUp F i g₂)
    (hL_lt : ∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).snd < hUp F i g₁))
    (hg₂_lt : (ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
      (ε = -1 → hUp F i g₂ < hUp F i g₁)) :
    spinePot F i (L ++ M ++ R) < spinePot F i (L ++ [(ε, g₁), (-ε, g₂)] ++ R) := by
  have hrhs : spinePot F i (L ++ [(ε, g₁), (-ε, g₂)] ++ R) =
      spinePot F i L + boundaryWeight F i L [(ε, g₁), (-ε, g₂)] +
        pairWeight F i (ε, g₁) (-ε, g₂) +
        boundaryWeight F i [(ε, g₁), (-ε, g₂)] R + spinePot F i R := by
    rw [List.append_assoc, spinePot_append, spinePot_append]
    have hbwL : boundaryWeight F i L ([(ε, g₁), (-ε, g₂)] ++ R) =
        boundaryWeight F i L [(ε, g₁), (-ε, g₂)] := by
      simp [boundaryWeight]
    rw [hbwL]
    simp only [spinePot, add_zero]
    omega
  rcases M with _ | ⟨m₀, m'⟩
  · rw [List.append_nil, spinePot_append, hrhs]
    have hdrop := boundaryWeight_replace_nil_lt F i L R ε g₁ g₂ hL_lt
    omega
  · have hMne : m₀ :: m' ≠ [] := List.cons_ne_nil m₀ m'
    have hM0 : spinePot F i (m₀ :: m') = 0 := spinePot_eq_zero_of_const_sign F i hM_sign
    obtain ⟨hmLast_down, hmLast_up⟩ := hM_last hMne
    have hlhs : spinePot F i (L ++ m₀ :: m' ++ R) =
        spinePot F i L + boundaryWeight F i L (m₀ :: m') +
          boundaryWeight F i (m₀ :: m') R + spinePot F i R := by
      rw [List.append_assoc, spinePot_append, spinePot_append, hM0, zero_add]
      have hbw1 : boundaryWeight F i L (m₀ :: m' ++ R) = boundaryWeight F i L (m₀ :: m') := by
        simp [boundaryWeight]
      rw [hbw1]
      omega
    rw [hlhs, hrhs]
    have hdrop := boundaryWeight_replace_cons_lt F i L R m₀ m' ε δ g₁ g₂
      (hM_sign m₀ List.mem_cons_self) (hM_sign _ (List.getLast_mem hMne))
      hmLast_down hmLast_up hL_lt hg₂_lt
    omega

/-! ### 3. Termination of Handle Reduction by Double Induction -/

private lemma all_same_sign_or_exists_adj_opp {n : ℕ} (segs : List (ℤˣ × BraidWord n)) :
    ((∀ s ∈ segs, s.fst = 1) ∨ (∀ s ∈ segs, s.fst = -1)) ∨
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
    (hgt : ∀ x ∈ u, i < x.fst) (hhf : HandleFree u) :
    (∀ x ∈ u, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1) ∨
      (∀ x ∈ u, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = -1) := by
  by_cases hlt : (i : ℕ) + 1 < n - 1
  · let j : Fin (n - 1) := ⟨(i : ℕ) + 1, hlt⟩
    have hle : ∀ x ∈ u, j ≤ x.fst := fun x hx ↦
      Fin.le_def.mpr (Nat.succ_le_of_lt (hgt x hx))
    by_cases hp : (j, (1 : ℤˣ)) ∈ u
    · refine Or.inl fun x hx hadj ↦ ?_
      have hxj : x.fst = j := Fin.ext hadj
      rcases Int.units_eq_one_or x.snd with h2 | h2
      · exact h2
      · exfalso
        have hm : (j, (-1 : ℤˣ)) ∈ u := (Prod.ext hxj h2 : x = (j, -1)) ▸ hx
        obtain ⟨p, h, q, hu_eq, hh⟩ := exists_handle_of_both_signs hle hp hm
        exact handleFree_iff.mp hhf p h q j hu_eq hh
    · refine Or.inr fun x hx hadj ↦ ?_
      have hxj : x.fst = j := Fin.ext hadj
      rcases Int.units_eq_one_or x.snd with h2 | h2
      · exact absurd ((Prod.ext hxj h2 : x = (j, 1)) ▸ hx) hp
      · exact h2
  · refine Or.inl fun x _ hadj ↦ ?_
    have := x.fst.isLt
    omega

private lemma mem_reduceBody_eq_i_sign {n : ℕ} {i : Fin (n - 1)} {ε δ : ℤˣ} {v : BraidWord n}
    (hgt : ∀ x ∈ v, i < x.fst) (hδ : ∀ x ∈ v, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = δ) :
    ∀ y ∈ reduceBody i ε v, y.fst = i → y.snd = δ := by
  intro y hy hyi
  rcases mem_reduceBody_iff.mp hy with ⟨x, hxv, hyx⟩
  have hx := hgt x hxv
  by_cases hadj : (x.fst : ℕ) = (i : ℕ) + 1
  · rw [reduceLetter_of_eq_add_one i ε hadj] at hyx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hyx
    rcases hyx with rfl | rfl | rfl
    · exact absurd (hyi ▸ hx) (lt_irrefl i)
    · exact hδ x hxv hadj
    · exact absurd (hyi ▸ hx) (lt_irrefl i)
  · rw [reduceLetter_of_ne_add_one i ε hadj, List.mem_singleton] at hyx
    subst hyx
    exact absurd (hyi ▸ hx) (lt_irrefl i)

private lemma reduceBlocks_handleFree {n : ℕ} {i : Fin (n - 1)}
    (ihAbove : ∀ (z₁ z₂ : BraidGroup n) (u : BraidWord n),
      (∀ x ∈ u, (i : ℕ) + 1 ≤ (x.fst : ℕ)) → InInterval z₁ z₂ u →
        ∃ u' : BraidWord n, BraidWord.toBraid u' = BraidWord.toBraid u ∧
          (∀ x ∈ u', (i : ℕ) + 1 ≤ (x.fst : ℕ)) ∧ InInterval z₁ z₂ u' ∧ HandleFree u') :
    ∀ (segs : List (ℤˣ × BraidWord n)) (u₀ : BraidWord n) (z₁ z₂ : BraidGroup n),
      (∀ x ∈ u₀, i < x.fst) → (∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst) →
      InInterval z₁ z₂ (joinSegs i u₀ segs) →
      ∃ (u₀' : BraidWord n) (segs' : List (ℤˣ × BraidWord n)),
        BraidWord.toBraid u₀' = BraidWord.toBraid u₀ ∧
        BraidWord.toBraid (joinSegs i u₀' segs') = BraidWord.toBraid (joinSegs i u₀ segs) ∧
        (∀ base : BraidGroup n, spine i base segs' = spine i base segs) ∧
        (∀ x ∈ u₀', i < x.fst) ∧ (∀ s ∈ segs', ∀ x ∈ s.snd, i < x.fst) ∧
        HandleFree u₀' ∧ (∀ s ∈ segs', HandleFree s.snd) ∧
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
    rw [joinSegs_cons, List.append_assoc, inInterval_append_iff, inInterval_append_iff] at hint
    rcases hint with ⟨hint_u₀, hint_sig, hint_rest⟩
    obtain ⟨u₀', hb₀, hge₀, hint_u₀', hhf₀⟩ :=
      ihAbove z₁ z₂ u₀ (fun x hx ↦ Nat.succ_le_of_lt (hu₀ x hx)) hint_u₀
    obtain ⟨u', rest', hbu, hbj, hsp, hu'_gt, hrest'_gt, hhfu, hhfrest, hint_rest'⟩ :=
      ih u _ _ (hsegs (ε, u) List.mem_cons_self)
        (fun t ht ↦ hsegs t (List.mem_cons_of_mem _ ht)) hint_rest
    refine ⟨u₀', (ε, u') :: rest', hb₀, ?_,
      fun base ↦ by simp only [spine, hbu]; exact congrArg _ (hsp _),
      fun x hx ↦ Nat.lt_of_succ_le (hge₀ x hx),
      fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hu'_gt) (hrest'_gt t), hhf₀,
      fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hhfu) (hhfrest t), ?_⟩
    · rw [joinSegs_cons, joinSegs_cons, BraidWord.toBraid_append, BraidWord.toBraid_append,
        BraidWord.toBraid_append, BraidWord.toBraid_append, hb₀, hbj]
    · rw [joinSegs_cons, List.append_assoc, inInterval_append_iff, inInterval_append_iff]
      exact ⟨hint_u₀', by rwa [hb₀], by rwa [hb₀]⟩

private lemma eq_nil_of_ge_sub_one {n i0 : ℕ} {w : BraidWord n}
    (hi0 : n - 1 ≤ i0) (hge : ∀ x ∈ w, i0 ≤ (x.fst : ℕ)) : w = [] := by
  cases w with
  | nil => rfl
  | cons x _ =>
    have h1 : i0 ≤ (x.fst : ℕ) := hge x List.mem_cons_self
    have h2 : (x.fst : ℕ) < n - 1 := x.fst.isLt
    omega

/-- Height comparison bounds on `L.getLast` and `g₂` against `g₁` used by `spinePot_replace_lt`. -/
private lemma spine_reduce_bounds {n : ℕ} {F : Finset (BraidGroup n)} {i : Fin (n - 1)}
    {u₀' u_s : BraidWord n} {segs₁ : List (ℤˣ × BraidWord n)} {R : List (ℤˣ × BraidGroup n)}
    {ε : ℤˣ}
    (hsegs₁_gt : ∀ s ∈ segs₁, ∀ x ∈ s.snd, i < x.fst)
    (hus_gt : ∀ x ∈ u_s, i < x.fst)
    (hold_mem :
      let a := BraidWord.toBraid (joinSegs i u₀' segs₁)
      let g₁ := a * sigma i ^ (ε : ℤ)
      let g₂ := g₁ * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
      ∀ p ∈ spine i (BraidWord.toBraid u₀') segs₁ ++ [(ε, g₁), (-ε, g₂)] ++ R, p.snd ∈ F) :
    let a := BraidWord.toBraid (joinSegs i u₀' segs₁)
    let g₁ := a * sigma i ^ (ε : ℤ)
    let g₂ := g₁ * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
    let L := spine i (BraidWord.toBraid u₀') segs₁
    (∀ hne : L ≠ [],
      (ε = 1 → hDown F i (L.getLast hne).snd < hDown F i g₁) ∧
      (ε = -1 → hUp F i (L.getLast hne).snd < hUp F i g₁)) ∧
    ((ε = 1 → hDown F i g₂ < hDown F i g₁) ∧
      (ε = -1 → hUp F i g₂ < hUp F i g₁)) := by
  intro a g₁ g₂ L
  constructor
  · intro hne
    obtain ⟨h, hh, heq⟩ := spine_getLast_above (BraidWord.toBraid u₀') hsegs₁_gt hne
    rw [← toBraid_joinSegs] at heq
    have hLmem : (L.getLast hne).snd ∈ F :=
      hold_mem (L.getLast hne)
        (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem hne)))
    refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
    · have hg₁_eq : g₁ = (L.getLast hne).snd * h * sigma i := by
        dsimp only [g₁, a]; rw [← heq, hε, Units.val_one, zpow_one]
      exact hDown_lt_of_ltAt hLmem (hg₁_eq ▸ ltAt_mul_above_sigma _ hh)
    · have hg₁_eq : g₁ = (L.getLast hne).snd * h * (sigma i)⁻¹ := by
        dsimp only [g₁, a]; rw [← heq, hε, Units.val_neg, Units.val_one, zpow_neg_one]
      exact hUp_lt_of_ltAt hLmem (hg₁_eq ▸ ltAt_mul_above_sigma_inv _ hh)
  · have hg₂_mem : g₂ ∈ F :=
      hold_mem (-ε, g₂) (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hus_above : AboveAt i (BraidWord.toBraid u_s) := ⟨u_s, rfl, hus_gt⟩
    refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
    · have hg₂_eq : g₂ = g₁ * BraidWord.toBraid u_s * (sigma i)⁻¹ := by
        dsimp only [g₂]; rw [hε, Units.val_one, zpow_neg_one]
      exact hDown_lt_of_ltAt hg₂_mem (hg₂_eq ▸ ltAt_mul_above_sigma_inv g₁ hus_above)
    · have hg₂_eq : g₂ = g₁ * BraidWord.toBraid u_s * sigma i := by
        dsimp only [g₂]; rw [hε, Units.val_neg, Units.val_one, neg_neg, zpow_one]
      exact hUp_lt_of_ltAt hg₂_mem (hg₂_eq ▸ ltAt_mul_above_sigma g₁ hus_above)

/-- Splices the reduced interior decomposition `(r₀, rsegs)` and trailing block `u_next` back into
the level-`i` spine decomposition, preserving the word, strict index bounds, and spliced spine. -/
private lemma spine_splice {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ}
    {u₀' u_s u_next r₀ : BraidWord n}
    {segs₁ segs₂ rsegs : List (ℤˣ × BraidWord n)}
    (hu₀'_gt : ∀ x ∈ u₀', i < x.fst)
    (hsegs₁_gt : ∀ s ∈ segs₁, ∀ x ∈ s.snd, i < x.fst)
    (hus_gt : ∀ x ∈ u_s, i < x.fst)
    (hunext_gt : ∀ x ∈ u_next, i < x.fst)
    (hsegs₂_gt : ∀ s ∈ segs₂, ∀ x ∈ s.snd, i < x.fst)
    (hr_eq : reduceBody i ε u_s = joinSegs i r₀ rsegs)
    (hr₀_gt : ∀ x ∈ r₀, i < x.fst) (hrsegs_gt : ∀ s ∈ rsegs, ∀ x ∈ s.snd, i < x.fst) :
    let a := BraidWord.toBraid (joinSegs i u₀' segs₁)
    let g₂ := a * sigma i ^ (ε : ℤ) * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
    ∃ (u₀'' : BraidWord n) (segs'' : List (ℤˣ × BraidWord n)),
      joinSegs i u₀'' segs'' =
          joinSegs i u₀' segs₁ ++ reduceBody i ε u_s ++
            (u_next ++ segs₂.flatMap fun s ↦ (i, s.fst) :: s.snd) ∧
        (∀ x ∈ u₀'', i < x.fst) ∧
        (∀ s ∈ segs'', ∀ x ∈ s.snd, i < x.fst) ∧
        spine i (BraidWord.toBraid u₀'') segs'' =
          spine i (BraidWord.toBraid u₀') segs₁ ++
            spine i (a * BraidWord.toBraid r₀) rsegs ++
            spine i (g₂ * BraidWord.toBraid u_next) segs₂ := by
  intro a g₂
  let p₁ := appendToJoin u₀' segs₁ r₀
  obtain ⟨hjoin₁, hspine₁, hgt₁_fn⟩ := appendToJoin_spec i u₀' segs₁ r₀
  obtain ⟨hp₁_u₀, hp₁_segs⟩ := hgt₁_fn hu₀'_gt hsegs₁_gt hr₀_gt
  let p₂ := appendToJoin p₁.fst (p₁.snd ++ rsegs) u_next
  obtain ⟨hjoin₂, hspine₂, hgt₂_fn⟩ := appendToJoin_spec i p₁.fst (p₁.snd ++ rsegs) u_next
  have hp₁r_gt : ∀ s ∈ p₁.snd ++ rsegs, ∀ x ∈ s.snd, i < x.fst := fun s hs ↦
    (List.mem_append.mp hs).elim (hp₁_segs s) (hrsegs_gt s)
  obtain ⟨hp₂_u₀, hp₂_segs⟩ := hgt₂_fn hp₁_u₀ hp₁r_gt hunext_gt
  have hbase_p₁ : BraidWord.toBraid p₁.fst * segsToBraid i p₁.snd = a * BraidWord.toBraid r₀ := by
    rw [← toBraid_joinSegs, hjoin₁, BraidWord.toBraid_append]
  have hred_braid : a * BraidWord.toBraid r₀ * segsToBraid i rsegs = g₂ := by
    rw [mul_assoc, ← toBraid_joinSegs, ← hr_eq, toBraid_reduceBody ε hus_gt]
    simp only [g₂, zpow_neg, mul_assoc]
  have hbase_p₂ : BraidWord.toBraid p₂.fst * segsToBraid i p₂.snd =
      g₂ * BraidWord.toBraid u_next := by
    rw [← toBraid_joinSegs, hjoin₂, BraidWord.toBraid_append, toBraid_joinSegs,
      segsToBraid, List.flatMap_append, BraidWord.toBraid_append, ← segsToBraid,
      ← segsToBraid, ← mul_assoc, hbase_p₁, hred_braid]
  refine ⟨p₂.fst, p₂.snd ++ segs₂, ?_, hp₂_u₀,
    fun s hs ↦ (List.mem_append.mp hs).elim (hp₂_segs s) (hsegs₂_gt s), ?_⟩
  · rw [joinSegs_append_segs, hjoin₂, joinSegs_append_segs, hjoin₁]
    simp only [List.append_assoc]
    congr 1
    rw [← List.append_assoc, ← joinSegs, ← hr_eq]
  · rw [spine_append, hbase_p₂, hspine₂, spine_append, hspine₁, hbase_p₁]

/-- Splitting identity for a spine containing an adjacent opposite-sign pair. -/
private lemma spine_split_adj_opp {n : ℕ} (i : Fin (n - 1)) (u₀' u_s u_next : BraidWord n)
    (segs₁ segs₂ : List (ℤˣ × BraidWord n)) (ε : ℤˣ) :
    let a := BraidWord.toBraid (joinSegs i u₀' segs₁)
    let g₁ := a * sigma i ^ (ε : ℤ)
    let g₂ := g₁ * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
    spine i (BraidWord.toBraid u₀') (segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂) =
      spine i (BraidWord.toBraid u₀') segs₁ ++ [(ε, g₁), (-ε, g₂)] ++
        spine i (g₂ * BraidWord.toBraid u_next) segs₂ := by
  intro a g₁ g₂
  rw [spine_append, List.append_assoc]
  congr 1
  rw [← toBraid_joinSegs]
  simp only [spine, List.cons_append, List.nil_append, Units.val_neg, a, g₁, g₂]

/-- The last vertex of the reduced interior spine `M` has the same `hDown`/`hUp` heights as `g₂`. -/
private lemma spine_reduced_last_heights {n : ℕ} (F : Finset (BraidGroup n)) {i : Fin (n - 1)}
    {a : BraidGroup n} {ε : ℤˣ} {u_s r₀ : BraidWord n} {rsegs : List (ℤˣ × BraidWord n)}
    (hus_gt : ∀ x ∈ u_s, i < x.fst) (hr_eq : reduceBody i ε u_s = joinSegs i r₀ rsegs)
    (hrsegs_gt : ∀ s ∈ rsegs, ∀ x ∈ s.snd, i < x.fst)
    (hne : spine i (a * BraidWord.toBraid r₀) rsegs ≠ []) :
    let g₂ := a * sigma i ^ (ε : ℤ) * BraidWord.toBraid u_s * sigma i ^ (-ε : ℤ)
    hDown F i ((spine i (a * BraidWord.toBraid r₀) rsegs).getLast hne).snd = hDown F i g₂ ∧
      hUp F i ((spine i (a * BraidWord.toBraid r₀) rsegs).getLast hne).snd = hUp F i g₂ := by
  intro g₂
  obtain ⟨h, hh, heq⟩ := spine_getLast_above (a * BraidWord.toBraid r₀) hrsegs_gt hne
  have hred_braid : a * BraidWord.toBraid r₀ * segsToBraid i rsegs = g₂ := by
    rw [mul_assoc, ← toBraid_joinSegs, ← hr_eq, toBraid_reduceBody ε hus_gt]
    simp only [g₂, zpow_neg, mul_assoc]
  rw [hred_braid] at heq; rw [← heq]
  exact ⟨(hDown_mul_above F _ hh).symm, (hUp_mul_above F _ hh).symm⟩

/-- Executes one permitted `σᵢ`-handle reduction on a spine decomposition with an adjacent
opposite-sign pair, strictly decreasing `spinePot` while preserving braid and interval bounds. -/
private lemma spine_reduce_step {n : ℕ} {F : Finset (BraidGroup n)} {i : Fin (n - 1)}
    {z₁ z₂ : BraidGroup n} (hF : ∀ y, PosLe z₁ y → PosLe y z₂ → y ∈ F)
    {u₀' u_s u_next : BraidWord n} {segs₁ segs₂ : List (ℤˣ × BraidWord n)} {ε : ℤˣ}
    (hu₀'_gt : ∀ x ∈ u₀', i < x.fst)
    (hsegs'_gt : ∀ s ∈ segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂, ∀ x ∈ s.snd, i < x.fst)
    (hhf_us : HandleFree u_s)
    (hint' : InInterval z₁ z₂ (joinSegs i u₀' (segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂))) :
    ∃ (u₀'' : BraidWord n) (segs'' : List (ℤˣ × BraidWord n)),
      BraidWord.toBraid (joinSegs i u₀'' segs'') =
          BraidWord.toBraid (joinSegs i u₀' (segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂)) ∧
        (∀ x ∈ u₀'', i < x.fst) ∧ (∀ s ∈ segs'', ∀ x ∈ s.snd, i < x.fst) ∧
        InInterval z₁ z₂ (joinSegs i u₀'' segs'') ∧
        spinePot F i (spine i (BraidWord.toBraid u₀'') segs'') <
          spinePot F i (spine i (BraidWord.toBraid u₀')
            (segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂)) := by
  have hsegs₁_gt : ∀ s ∈ segs₁, ∀ x ∈ s.snd, i < x.fst :=
    fun s hs ↦ hsegs'_gt s (List.mem_append_left _ hs)
  have hus_gt : ∀ x ∈ u_s, i < x.fst :=
    hsegs'_gt (ε, u_s) (List.mem_append_right _ List.mem_cons_self)
  have hunext_gt : ∀ x ∈ u_next, i < x.fst :=
    hsegs'_gt (-ε, u_next) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hsegs₂_gt : ∀ s ∈ segs₂, ∀ x ∈ s.snd, i < x.fst := fun s hs ↦
    hsegs'_gt s (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
  have hperm := permitted_of_handleFree_above hus_gt hhf_us
  let δ : ℤˣ := by
    classical
    exact if ∀ x ∈ u_s, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = 1 then 1 else -1
  have hδ : ∀ x ∈ u_s, (x.fst : ℕ) = (i : ℕ) + 1 → x.snd = δ := by
    dsimp only [δ]
    split_ifs with h1
    · exact h1
    · exact hperm.resolve_left h1
  have hdecomp : joinSegs i u₀' (segs₁ ++ (ε, u_s) :: (-ε, u_next) :: segs₂) =
      joinSegs i u₀' segs₁ ++ ((i, ε) :: u_s ++ [(i, -ε)]) ++
        (u_next ++ segs₂.flatMap fun s ↦ (i, s.fst) :: s.snd) := by
    simp [joinSegs, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  obtain ⟨r₀, rsegs, hr_eq, hr₀_gt, hrsegs_gt⟩ :=
    exists_joinSegs i (reduceBody i ε u_s)
      (le_fst_of_mem_reduceBody fun x hx ↦ le_of_lt (hus_gt x hx))
  obtain ⟨u₀'', segs'', hjoin'', hu₀''_gt, hsegs''_gt, hsp_new⟩ :=
    spine_splice hu₀'_gt hsegs₁_gt hus_gt hunext_gt hsegs₂_gt hr_eq hr₀_gt hrsegs_gt
  have hsp_old := spine_split_adj_opp i u₀' u_s u_next segs₁ segs₂ ε
  have hold_mem := hsp_old ▸ spine_mem_finset hF hint'
  obtain ⟨hL_lt, hg₂_lt⟩ := spine_reduce_bounds hsegs₁_gt hus_gt hold_mem
  refine ⟨u₀'', segs'', ?_, hu₀''_gt, hsegs''_gt,
    hjoin''.symm ▸ inInterval_replace_handle hus_gt hperm (hdecomp ▸ hint'), ?_⟩
  · rw [hjoin'', hdecomp]
    simp only [BraidWord.toBraid_append, toBraid_reduceBody_eq_handle ε hus_gt]
  · rw [hsp_old, hsp_new]
    exact spinePot_replace_lt F i _ _ _ ε δ _ _
      (spine_sign_mem (mem_joinSegs_eq_i_sign (hr_eq ▸ mem_reduceBody_eq_i_sign hus_gt hδ)))
      (fun hne ↦ spine_reduced_last_heights F hus_gt hr_eq hrsegs_gt hne) hL_lt hg₂_lt

/-- Inner strong induction on `spinePot` eliminating all `σᵢ`-handles at level `i`. -/
private lemma exists_handleFree_at_level {n : ℕ} {i : Fin (n - 1)} {z₁ z₂ : BraidGroup n}
    {F : Finset (BraidGroup n)} (hF : ∀ y, PosLe z₁ y → PosLe y z₂ → y ∈ F)
    (ihAbove : ∀ (a₁ a₂ : BraidGroup n) (u : BraidWord n),
      (∀ x ∈ u, (i : ℕ) + 1 ≤ (x.fst : ℕ)) → InInterval a₁ a₂ u →
        ∃ u' : BraidWord n, BraidWord.toBraid u' = BraidWord.toBraid u ∧
          (∀ x ∈ u', (i : ℕ) + 1 ≤ (x.fst : ℕ)) ∧ InInterval a₁ a₂ u' ∧ HandleFree u') :
    ∀ (m : ℕ) (u₀ : BraidWord n) (segs : List (ℤˣ × BraidWord n)),
      (∀ x ∈ u₀, i < x.fst) → (∀ s ∈ segs, ∀ x ∈ s.snd, i < x.fst) →
      InInterval z₁ z₂ (joinSegs i u₀ segs) →
      spinePot F i (spine i (BraidWord.toBraid u₀) segs) = m →
      ∃ w' : BraidWord n, BraidWord.toBraid w' = BraidWord.toBraid (joinSegs i u₀ segs) ∧
        (∀ x ∈ w', i ≤ x.fst) ∧ InInterval z₁ z₂ w' ∧ HandleFree w' := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro u₀ segs hu₀ hsegs hint_j hm
    obtain ⟨u₀', segs', hbu₀', hbj, hsp_all, hu₀'_gt, hsegs'_gt, hhfu₀', hhfsegs', hint'⟩ :=
      reduceBlocks_handleFree ihAbove segs u₀ z₁ z₂ hu₀ hsegs hint_j
    have hsp : spine i (BraidWord.toBraid u₀') segs' = spine i (BraidWord.toBraid u₀) segs := by
      rw [hbu₀']; exact hsp_all (BraidWord.toBraid u₀)
    rcases all_same_sign_or_exists_adj_opp segs' with hsame |
      ⟨segs₁, segs₂, ε, u_s, u_next, rfl⟩
    · exact ⟨joinSegs i u₀' segs', hbj, le_fst_of_mem_joinSegs hu₀'_gt hsegs'_gt, hint',
        handleFree_joinSegs_of_same_sign hu₀'_gt hsegs'_gt hhfu₀' hhfsegs' hsame⟩
    · have hhf_us : HandleFree u_s :=
        hhfsegs' (ε, u_s) (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨u₀'', segs'', hbj'', hu₀''_gt, hsegs''_gt, hint'', hpot_lt⟩ :=
        spine_reduce_step hF hu₀'_gt hsegs'_gt hhf_us hint'
      rw [hsp, hm] at hpot_lt
      obtain ⟨w', hw'_b, hw'_ge, hw'_int, hw'_hf⟩ :=
        ihm _ hpot_lt u₀'' segs'' hu₀''_gt hsegs''_gt hint'' rfl
      exact ⟨w', hw'_b.trans (hbj''.trans hbj), hw'_ge, hw'_int, hw'_hf⟩

private lemma exists_handleFree_of_ge {n : ℕ} :
    ∀ (k : ℕ) (i0 : ℕ), n - 1 ≤ i0 + k →
      ∀ (z₁ z₂ : BraidGroup n) (w : BraidWord n),
        (∀ x ∈ w, i0 ≤ (x.fst : ℕ)) → InInterval z₁ z₂ w →
        ∃ w' : BraidWord n, BraidWord.toBraid w' = BraidWord.toBraid w ∧
          (∀ x ∈ w', i0 ≤ (x.fst : ℕ)) ∧ InInterval z₁ z₂ w' ∧ HandleFree w' := by
  intro k
  induction k with
  | zero =>
    intro i0 hi0 z₁ z₂ w hge hint
    have hnil : w = [] := eq_nil_of_ge_sub_one (by omega) hge
    subst hnil
    exact ⟨[], rfl, by simp, hint, handleFree_nil⟩
  | succ k ihk =>
    intro i0 hi0 z₁ z₂ w hge hint
    by_cases hilt : i0 < n - 1
    · let i : Fin (n - 1) := ⟨i0, hilt⟩
      have ihAbove : ∀ (a₁ a₂ : BraidGroup n) (u : BraidWord n),
          (∀ x ∈ u, (i : ℕ) + 1 ≤ (x.fst : ℕ)) → InInterval a₁ a₂ u →
          ∃ u' : BraidWord n, BraidWord.toBraid u' = BraidWord.toBraid u ∧
            (∀ x ∈ u', (i : ℕ) + 1 ≤ (x.fst : ℕ)) ∧ InInterval a₁ a₂ u' ∧ HandleFree u' :=
        fun a₁ a₂ u ↦ ihk (i0 + 1) (by omega) a₁ a₂ u
      let F : Finset (BraidGroup n) := (finite_interval z₁ z₂).toFinset
      have hF : ∀ y, PosLe z₁ y → PosLe y z₂ → y ∈ F :=
        fun y h1 h2 ↦ (Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩
      obtain ⟨u₀, segs, rfl, hu₀, hsegs⟩ := exists_joinSegs i w (fun x hx ↦ hge x hx)
      obtain ⟨w', hb, hle', hint', hhf'⟩ :=
        exists_handleFree_at_level hF ihAbove _ u₀ segs hu₀ hsegs hint rfl
      exact ⟨w', hb, fun x hx ↦ hle' x hx, hint', hhf'⟩
    · have hnil : w = [] := eq_nil_of_ge_sub_one (by omega) hge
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

/-! ### 4. Dehornoy Trichotomy and Left Positive Cone -/

private lemma exists_min_idx_of_ne_nil {n : ℕ} {w : BraidWord n} (hw : w ≠ []) :
    ∃ i : Fin (n - 1), (∃ x ∈ w, x.fst = i) ∧ ∀ x ∈ w, i ≤ x.fst := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a.fst, ⟨a, List.mem_singleton_self _, rfl⟩,
        fun x hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl⟩
    | cons b t' =>
      obtain ⟨j, ⟨y, hy, hyj⟩, hle⟩ := ih (List.cons_ne_nil b t')
      rcases le_total a.fst j with haj | hja
      · refine ⟨a.fst, ⟨a, List.mem_cons_self, rfl⟩, fun x hx ↦ ?_⟩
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
      rcases Int.units_eq_one_or x.snd with h2 | h2
      · exact h2
      · exfalso
        have hm : (i, (-1 : ℤˣ)) ∈ w := (Prod.ext hxi h2 : x = (i, -1)) ▸ hx
        obtain ⟨p, h, q, heq, hh⟩ := exists_handle_of_both_signs hle hp hm
        exact handleFree_iff.mp hhf p h q i heq hh
    · let wInv : BraidWord n := w.reverse.map fun x ↦ (x.fst, -x.snd)
      have hwInv_toBraid : BraidWord.toBraid wInv = b⁻¹ := by
        rw [← hto]
        exact BraidWord.toBraid_reverse_map_neg w
      refine Or.inr (Or.inr (mem_dehornoyPositiveCone_iff.mpr
        ⟨wInv, hwInv_toBraid, (isSigmaPositiveWord_iff wInv).mpr
          ⟨i, (isSigmaPositiveAt_iff i wInv).mpr ⟨?_, ?_, ?_⟩⟩⟩))
      · exact ⟨(x₀.fst, -x₀.snd), List.mem_map.mpr ⟨x₀, List.mem_reverse.mpr hx₀, rfl⟩, hx₀i⟩
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hle x (List.mem_reverse.mp hx)
      · intro y hy hyi
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxw : x ∈ w := List.mem_reverse.mp hx
        rcases Int.units_eq_one_or x.snd with h2 | h2
        · exact absurd ((Prod.ext hyi h2 : x = (i, 1)) ▸ hxw) hp
        · simp [h2]

/-- The Dehornoy `σ`-positive cone `dehornoyPositiveCone n` is a left positive cone on
`TauCeti.BraidGroup n`. -/
theorem isLeftPositiveCone_dehornoyPositiveCone (n : ℕ) :
    Group.IsLeftPositiveCone (dehornoyPositiveCone n) :=
  Group.isLeftPositiveCone_iff.mpr
    ⟨fun _ _ ha hb ↦ dehornoyPositiveCone_mul_mem ha hb,
      one_notMem_dehornoyPositiveCone n, dehornoy_trichotomy n⟩

end PaperLib.BraidGroup
