module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.WalkEnumeration

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Outer-Cycle Block of Imprimitivity for Generalized Petersen Graphs

This module proves the Frucht–Graver–Watkins outer-cycle block-of-imprimitivity theorem
(`SimpleGraph.gp_aut_maps_outer_or_inner`, Frucht, Graver, and Watkins 1971) for generalized
Petersen graphs `SimpleGraph.generalizedPetersenGraph n k` (`1 ≤ k`, `2 * k < n`) away from
the seven sporadic parameter pairs `SimpleGraph.IsSporadicGPAutPair`:
`(4, 1)`, `(5, 2)`, `(8, 3)`, `(10, 2)`, `(10, 3)`, `(12, 5)`, and `(24, 5)`.

Every automorphism of a non-sporadic `GP(n, k)` maps the outer rim either entirely into the
outer rim or entirely into the inner rim, proved by separating the `m`-step injective path counts
along outer-rim, spoke, and inner-star edges (`m = 2, 6, 9` for `(3, 1), (13, 5), (26, 5)` and
`m = 7` via symbolic literal factoring for all other non-sporadic pairs).

## Main declarations

* `SimpleGraph.IsSporadicGPAutPair`, `SimpleGraph.isSporadicGPAutPair_def`,
  `SimpleGraph.isSporadicGPAutPair_iff`, `SimpleGraph.instDecidableRelIsSporadicGPAutPair`.
* `SimpleGraph.gp_aut_maps_outer_or_inner`.

## References

* Yousef Bagheri, Alireza Moghadamfar, Farzaneh Ramezani, *Concerning Some Properties of Signed
  Graphs Associated With Specific Graphs*, arXiv:1909.06819 (2019) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Sporadic Parameter Pairs -/

section SporadicPairs

/-- The seven sporadic parameter pairs `(n, k)` (`1 ≤ k`, `2 * k < n`) for which
`Aut(GP(n, k))` strictly exceeds the standard dihedral or extended dihedral group. -/
@[expose]
def IsSporadicGPAutPair (n k : ℕ) : Prop :=
  (n, k) = (4, 1) ∨ (n, k) = (5, 2) ∨ (n, k) = (8, 3) ∨
    (n, k) = (10, 2) ∨ (n, k) = (10, 3) ∨ (n, k) = (12, 5) ∨ (n, k) = (24, 5)

/-- Definitional unfolding of `SimpleGraph.IsSporadicGPAutPair`. -/
theorem isSporadicGPAutPair_def (n k : ℕ) :
    IsSporadicGPAutPair n k ↔
      (n, k) = (4, 1) ∨ (n, k) = (5, 2) ∨ (n, k) = (8, 3) ∨
        (n, k) = (10, 2) ∨ (n, k) = (10, 3) ∨ (n, k) = (12, 5) ∨ (n, k) = (24, 5) :=
  Iff.rfl

/-- Componentwise expansion of `SimpleGraph.IsSporadicGPAutPair`. -/
@[simp, grind =]
theorem isSporadicGPAutPair_iff (n k : ℕ) :
    IsSporadicGPAutPair n k ↔
      (n = 4 ∧ k = 1) ∨ (n = 5 ∧ k = 2) ∨ (n = 8 ∧ k = 3) ∨
        (n = 10 ∧ k = 2) ∨ (n = 10 ∧ k = 3) ∨ (n = 12 ∧ k = 5) ∨ (n = 24 ∧ k = 5) := by
  simp [IsSporadicGPAutPair]

/-- Decidability of `SimpleGraph.IsSporadicGPAutPair`. -/
instance instDecidableRelIsSporadicGPAutPair : DecidableRel IsSporadicGPAutPair := fun n k ↦
  inferInstanceAs (Decidable ((n, k) = (4, 1) ∨ (n, k) = (5, 2) ∨ (n, k) = (8, 3) ∨
    (n, k) = (10, 2) ∨ (n, k) = (10, 3) ∨ (n, k) = (12, 5) ∨ (n, k) = (24, 5)))

end SporadicPairs

/-! ### 2. Seven-Step Symbolic Path-Count Separation and Imprimitivity -/

section OuterBlockOfImprimitivity

private def litO : List (ℕ × List ℕ × ℕ) :=
  [(32, [16, 24, 25, 26], 1), (30, [11, 16, 24, 25], 2),
   (43, [16, 24, 25, 30, 31, 35, 36, 39, 40], 2), (17, [11, 12, 16, 24], 1),
   (0, [11, 16, 24, 25], 2), (4, [2, 4, 7, 11, 16, 24, 30, 35, 39], 2),
   (41, [16, 17, 24, 26, 30, 32, 35, 37], 2), (8, [5, 8, 12, 16, 17, 24, 30, 35], 2),
   (38, [16, 17, 18, 24, 27, 30, 33], 2), (13, [9, 13, 16, 17, 18, 24, 30], 2),
   (34, [16, 17, 18, 19, 24, 28], 2), (19, [14, 16, 17, 18, 19, 24], 2),
   (29, [16, 17, 18, 19, 20], 1), (8, [11, 12, 16, 24], 1),
   (1, [2, 4, 7, 11, 16, 24, 30, 35, 39], 2), (17, [16, 24, 25, 26], 1),
   (36, [16, 24, 25, 30, 31, 35, 36, 39, 40], 2), (3, [5, 8, 12, 16, 17, 24, 30, 35], 2),
   (32, [16, 17, 24, 26, 30, 32, 35, 37], 2), (6, [9, 13, 16, 17, 18, 24, 30], 2),
   (27, [16, 17, 18, 24, 27, 30, 33], 2), (10, [14, 16, 17, 18, 19, 24], 2),
   (19, [16, 17, 18, 19, 24, 28], 2), (15, [16, 17, 18, 19, 20], 1),
   (43, [16, 24, 25, 30, 31, 35, 36, 40], 2), (11, [4, 7, 11, 16, 24, 25, 30, 35], 2),
   (41, [16, 17, 24, 26, 30, 32, 37], 2), (17, [8, 12, 16, 17, 24, 26, 30], 2),
   (38, [16, 17, 18, 24, 27, 33], 1), (27, [13, 16, 17, 18, 24, 27], 2),
   (1, [2, 4, 7, 11, 16, 24, 30, 35], 2), (25, [11, 16, 24, 25, 30, 31, 35, 36], 2),
   (3, [5, 8, 12, 16, 17, 24, 30], 2), (17, [12, 16, 17, 24, 26, 30, 32], 2),
   (6, [9, 13, 16, 17, 18, 24], 1), (13, [13, 16, 17, 18, 24, 27], 2),
   (43, [16, 24, 25, 30, 31, 36, 40], 1), (25, [7, 11, 16, 24, 25, 30, 31], 2),
   (32, [12, 16, 17, 24, 26, 30, 32], 2), (1, [2, 4, 7, 11, 16, 24, 30], 1),
   (11, [7, 11, 16, 24, 25, 30, 31], 2), (8, [8, 12, 16, 17, 24, 26, 30], 2),
   (36, [11, 16, 24, 25, 30, 31, 35, 36], 2), (4, [4, 7, 11, 16, 24, 25, 30, 35], 2),
   (46, [24, 30, 35, 39, 42, 44, 45], 1), (4, [2, 4, 7, 11, 16, 24, 30, 35], 2),
   (8, [5, 8, 12, 16, 17, 24, 30], 2), (13, [9, 13, 16, 17, 18, 24], 1),
   (36, [16, 24, 25, 30, 31, 35, 36, 40], 2), (32, [16, 17, 24, 26, 30, 32, 37], 2),
   (27, [16, 17, 18, 24, 27, 33], 1), (4, [2, 4, 7, 11, 16, 24, 30], 1),
   (36, [16, 24, 25, 30, 31, 36, 40], 1), (44, [24, 30, 35, 39, 42, 44, 45], 1)]

private def litS : List (ℕ × List ℕ × ℕ) :=
  [(27, [16, 17, 24, 25, 26, 27], 4), (11, [11, 12, 16, 17, 24, 25], 4),
   (32, [16, 24, 25, 30, 31, 32], 2), (30, [7, 16, 24, 25, 30, 31], 2),
   (36, [16, 24, 25, 30, 31, 35, 36], 2), (13, [11, 12, 13, 16, 17, 24], 4),
   (25, [11, 16, 17, 24, 25, 26], 4), (8, [7, 8, 11, 16, 24, 30], 2),
   (30, [7, 11, 16, 24, 30, 31], 2), (4, [4, 7, 11, 16, 24, 30, 35], 2),
   (32, [16, 17, 24, 26, 30, 31, 32], 2), (8, [7, 8, 12, 16, 17, 24, 30], 2),
   (27, [16, 17, 18, 24, 25, 26, 27], 2), (13, [11, 12, 13, 16, 17, 18, 24], 2),
   (21, [16, 17, 18, 19, 20, 21], 2), (32, [16, 24, 25, 26, 31], 2),
   (30, [11, 16, 24, 25, 31], 2), (36, [16, 24, 25, 30, 31, 36], 4),
   (17, [11, 12, 16, 24, 25], 2), (0, [11, 16, 24, 25], 4),
   (11, [7, 11, 16, 24, 25, 30], 4), (32, [16, 17, 24, 25, 26, 32], 2),
   (17, [11, 12, 16, 17, 24, 26], 2), (29, [16, 17, 18, 19, 20, 24], 2),
   (30, [7, 11, 16, 24, 25], 2), (8, [7, 11, 12, 16, 24], 2),
   (4, [4, 7, 11, 16, 24, 30], 4), (17, [11, 16, 24, 25, 26], 2),
   (25, [11, 16, 24, 25, 30, 31], 4), (8, [8, 11, 12, 16, 17, 24], 2),
   (17, [12, 16, 17, 24, 25, 26], 2), (15, [16, 17, 18, 19, 20, 24], 2),
   (34, [16, 17, 18, 19, 24, 30], 2), (10, [16, 17, 18, 19, 24, 30], 2),
   (38, [16, 17, 18, 24, 30, 35], 2), (6, [16, 17, 18, 24, 30, 35], 2),
   (41, [16, 17, 24, 30, 35, 39], 2), (3, [16, 17, 24, 30, 35, 39], 2),
   (43, [16, 24, 30, 35, 39, 42], 2), (1, [16, 24, 30, 35, 39, 42], 2),
   (44, [24, 30, 35, 39, 42, 44], 2)]

private def litI : List (ℕ × List ℕ × ℕ) :=
  [(32, [16, 24, 25, 31], 1), (17, [11, 16, 24, 25], 2),
   (29, [16, 17, 18, 19, 24, 25, 26, 27, 28], 2), (30, [7, 11, 16, 24], 1),
   (0, [11, 16, 24, 25], 2), (13, [11, 12, 13, 14, 16, 17, 18, 19, 24], 2),
   (34, [16, 17, 18, 24, 30, 31, 32, 33], 2), (8, [7, 8, 9, 16, 17, 18, 24, 30], 2),
   (38, [16, 17, 24, 30, 35, 36, 37], 2), (4, [4, 5, 16, 17, 24, 30, 35], 2),
   (41, [16, 24, 30, 35, 39, 40], 2), (39, [2, 16, 24, 30, 35, 39], 2),
   (43, [24, 30, 35, 39, 42], 1), (8, [7, 11, 16, 24], 1),
   (15, [11, 12, 13, 14, 16, 17, 18, 19, 24], 2), (30, [16, 24, 25, 31], 1),
   (27, [16, 17, 18, 19, 24, 25, 26, 27, 28], 2), (10, [7, 8, 9, 16, 17, 18, 24, 30], 2),
   (32, [16, 17, 18, 24, 30, 31, 32, 33], 2), (6, [4, 5, 16, 17, 24, 30, 35], 2),
   (36, [16, 17, 24, 30, 35, 36, 37], 2), (3, [2, 16, 24, 30, 35, 39], 2),
   (39, [16, 24, 30, 35, 39, 40], 2), (1, [24, 30, 35, 39, 42], 1),
   (29, [16, 17, 18, 24, 25, 26, 27, 28], 2), (11, [11, 12, 13, 16, 17, 18, 24, 25], 2),
   (34, [16, 17, 24, 30, 31, 32, 33], 2), (30, [7, 8, 16, 17, 24, 30, 31], 2),
   (38, [16, 24, 30, 35, 36, 37], 1), (36, [4, 16, 24, 30, 35, 36], 2),
   (15, [11, 12, 13, 14, 16, 17, 18, 24], 2), (25, [11, 16, 17, 18, 24, 25, 26, 27], 2),
   (10, [7, 8, 9, 16, 17, 24, 30], 2), (30, [7, 16, 17, 24, 30, 31, 32], 2),
   (6, [4, 5, 16, 24, 30, 35], 1), (4, [4, 16, 24, 30, 35, 36], 2),
   (29, [16, 17, 24, 25, 26, 27, 28], 1), (25, [11, 12, 16, 17, 24, 25, 26], 2),
   (32, [7, 16, 17, 24, 30, 31, 32], 2), (15, [11, 12, 13, 14, 16, 17, 24], 1),
   (11, [11, 12, 16, 17, 24, 25, 26], 2), (8, [7, 8, 16, 17, 24, 30, 31], 2),
   (27, [11, 16, 17, 18, 24, 25, 26, 27], 2), (13, [11, 12, 13, 16, 17, 18, 24, 25], 2),
   (23, [16, 17, 18, 19, 20, 21, 22], 1), (13, [11, 12, 13, 14, 16, 17, 18, 24], 2),
   (8, [7, 8, 9, 16, 17, 24, 30], 2), (4, [4, 5, 16, 24, 30, 35], 1),
   (27, [16, 17, 18, 24, 25, 26, 27, 28], 2), (32, [16, 17, 24, 30, 31, 32, 33], 2),
   (36, [16, 24, 30, 35, 36, 37], 1), (13, [11, 12, 13, 14, 16, 17, 24], 1),
   (27, [16, 17, 24, 25, 26, 27, 28], 1), (21, [16, 17, 18, 19, 20, 21, 22], 1)]

private lemma allValidO :
    gpAllValidWalks47 (gpRawUnpruned false 1 0 7 0 0 false [(0, 0, false)]) = true := by
  decide

private lemma allValidS :
    gpAllValidWalks47 (gpRawUnpruned true 0 0 7 0 0 false [(0, 0, false)]) = true := by
  decide

private lemma allValidI :
    gpAllValidWalks47 (gpRawUnpruned true 0 1 7 0 0 true [(0, 0, true)]) = true := by
  decide

private lemma litO_eq :
    gpGroupWalks (gpRawUnpruned false 1 0 7 0 0 false [(0, 0, false)]) = litO := by
  decide

private lemma litS_eq :
    gpGroupWalks (gpRawUnpruned true 0 0 7 0 0 false [(0, 0, false)]) = litS := by
  decide

private lemma litI_eq :
    gpGroupWalks (gpRawUnpruned true 0 1 7 0 0 true [(0, 0, true)]) = litI := by
  decide

private def sepPts (nzPts : List ℕ) : Bool :=
  let cO := gpEvalLit litO nzPts
  let cS := gpEvalLit litS nzPts
  let cI := gpEvalLit litI nzPts
  (cS != cO && cS != cI) || (cO != cS && cO != cI) || (cI != cS && cI != cO)

private def byBNat : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(0, [(1, 24), (2, 30), (3, 35), (4, 39), (5, 42), (6, 44), (7, 45), (8, 46)], []),
   (1, [(0, 16), (1, 25), (2, 31), (3, 36), (4, 40), (5, 43)],
     [(1, 11), (2, 7), (3, 4), (4, 2), (5, 1)]),
   (2, [(0, 17), (1, 26), (2, 32), (3, 37), (4, 41)], [(1, 12), (2, 8), (3, 5), (4, 3)]),
   (3, [(0, 18), (1, 27), (2, 33), (3, 38)], [(1, 13), (2, 9), (3, 6)]),
   (4, [(0, 19), (1, 28), (2, 34)], [(1, 14), (2, 10)]),
   (5, [(0, 20), (1, 29)], [(1, 15)]),
   (6, [(0, 21)], []), (7, [(0, 22)], []), (8, [(0, 23)], [])]

private def nzModFast (n k : ℕ) : List ℕ :=
  byBNat.foldl (fun acc (b, posL, negL) ↦
    let r := (b * k) % n
    let acc1 :=
      if r == 0 then
        posL.foldl (fun a2 p ↦ if p.1 % n == 0 then p.2 :: a2 else a2) acc
      else if n ≤ r + 8 then
        posL.foldl (fun a2 p ↦ if (r + p.1) % n == 0 then p.2 :: a2 else a2) acc
      else acc
    if r ≤ 8 || n ≤ 8 then
      negL.foldl (fun a2 p ↦ if r == (p.1 % n) then p.2 :: a2 else a2) acc1
    else acc1) []

private lemma contains_foldl_push (l : List (ℕ × ℕ)) (f : ℕ → Bool) (init : List ℕ) (i : ℕ) :
    (l.foldl (fun a2 p ↦ if f p.1 then p.2 :: a2 else a2) init).contains i = true ↔
      init.contains i = true ∨ ∃ p ∈ l, p.2 = i ∧ f p.1 = true := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    by_cases hf : f p.1 = true
    · simp only [hf, ↓reduceIte, ih, List.contains_cons, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons]
      constructor
      · rintro ((rfl | hinit) | ⟨q, hq, rfl, hqf⟩)
        · exact Or.inr ⟨p, Or.inl rfl, rfl, hf⟩
        · exact Or.inl hinit
        · exact Or.inr ⟨q, Or.inr hq, rfl, hqf⟩
      · rintro (hinit | ⟨q, rfl | hq, rfl, hqf⟩)
        · exact Or.inl (Or.inr hinit)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨q, hq, rfl, hqf⟩
    · have hfb : f p.1 = false := Bool.eq_false_iff.mpr hf
      simp only [hfb, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro (hinit | ⟨q, hq, rfl, hqf⟩)
        · exact Or.inl hinit
        · exact Or.inr ⟨q, Or.inr hq, rfl, hqf⟩
      · rintro (hinit | ⟨q, rfl | hq, rfl, hqf⟩)
        · exact Or.inl hinit
        · exact absurd hqf (by simp [hfb])
        · exact Or.inr ⟨q, hq, rfl, hqf⟩

private lemma contains_foldl_byBNat (n k : ℕ) (i : ℕ) :
    (nzModFast n k).contains i = true ↔
      ∃ row ∈ byBNat,
        let b := row.1
        let r := (b * k) % n
        (∃ p ∈ row.2.1, p.2 = i ∧
          (if r == 0 then p.1 % n == 0
           else if n ≤ r + 8 then (r + p.1) % n == 0
           else false) = true) ∨
        (∃ p ∈ row.2.2, p.2 = i ∧
          (if r ≤ 8 || n ≤ 8 then r == (p.1 % n) else false) = true) := by
  let step : List ℕ → ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) → List ℕ :=
    fun acc (b, posL, negL) ↦
      let r := (b * k) % n
      let acc1 :=
        if r == 0 then
          posL.foldl (fun a2 p ↦ if p.1 % n == 0 then p.2 :: a2 else a2) acc
        else if n ≤ r + 8 then
          posL.foldl (fun a2 p ↦ if (r + p.1) % n == 0 then p.2 :: a2 else a2) acc
        else acc
      if r ≤ 8 || n ≤ 8 then
        negL.foldl (fun a2 p ↦ if r == (p.1 % n) then p.2 :: a2 else a2) acc1
      else acc1
  have hstep : ∀ (acc : List ℕ) (row : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
      (step acc row).contains i = true ↔
        acc.contains i = true ∨
          (let b := row.1
           let r := (b * k) % n
           (∃ p ∈ row.2.1, p.2 = i ∧
             (if r == 0 then p.1 % n == 0
              else if n ≤ r + 8 then (r + p.1) % n == 0
              else false) = true) ∨
           (∃ p ∈ row.2.2, p.2 = i ∧
             (if r ≤ 8 || n ≤ 8 then r == (p.1 % n) else false) = true)) := by
    intro acc ⟨b, posL, negL⟩
    dsimp [step]
    split_ifs with hrn h0 hle h0' hle'
    · rw [contains_foldl_push negL (fun x ↦ b * k % n == x % n),
        contains_foldl_push posL (fun x ↦ x % n == 0)]
      simp [or_assoc]
    · rw [contains_foldl_push negL (fun x ↦ b * k % n == x % n),
        contains_foldl_push posL (fun x ↦ (b * k % n + x) % n == 0)]
      simp [or_assoc]
    · rw [contains_foldl_push negL (fun x ↦ b * k % n == x % n)]
      simp
    · rw [contains_foldl_push posL (fun x ↦ x % n == 0)]
      simp
    · rw [contains_foldl_push posL (fun x ↦ (b * k % n + x) % n == 0)]
      simp
    · simp
  suffices h : ∀ (L : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (acc : List ℕ),
      (L.foldl step acc).contains i = true ↔
        acc.contains i = true ∨
          ∃ row ∈ L,
            let b := row.1
            let r := (b * k) % n
            (∃ p ∈ row.2.1, p.2 = i ∧
              (if r == 0 then p.1 % n == 0
               else if n ≤ r + 8 then (r + p.1) % n == 0
               else false) = true) ∨
            (∃ p ∈ row.2.2, p.2 = i ∧
              (if r ≤ 8 || n ≤ 8 then r == (p.1 % n) else false) = true) by
    simpa [nzModFast, step] using h byBNat []
  intro L
  induction L with
  | nil => simp
  | cons row rows ih =>
    intro acc
    simp only [List.foldl_cons, ih, hstep, List.mem_cons]
    constructor
    · rintro ((hacc | hrow) | ⟨r', hr', hcond⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨row, Or.inl rfl, hrow⟩
      · exact Or.inr ⟨r', Or.inr hr', hcond⟩
    · rintro (hacc | ⟨r', rfl | hr', hcond⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hcond)
      · exact Or.inr ⟨r', hr', hcond⟩

private lemma byBNat_mem_pts46 :
    (byBNat.all fun (b, posL, negL) ↦
      posL.all (fun (x, i) ↦ x ≤ 8 && gpPts46Idx.contains (((x : ℤ), (b : ℤ)), i)) &&
      negL.all (fun (x, i) ↦
        1 ≤ x && x ≤ 5 && gpPts46Idx.contains ((-(x : ℤ), (b : ℤ)), i))) = true := by
  decide

private lemma pts46_mem_byBNat :
    (gpPts46Idx.all fun ((a, b), i) ↦
      byBNat.any fun (bn, posL, negL) ↦
        b == (bn : ℤ) &&
          ((a ≥ 0 && posL.any fun (x, j) ↦ a == (x : ℤ) && j == i) ||
           (a < 0 && negL.any fun (x, j) ↦ -a == (x : ℤ) && j == i))) = true := by
  decide

private lemma gpRelMod_eq_true_iff (n k : ℕ) (a b : ℤ) :
    gpRelMod n k a b = true ↔ (n : ℤ) ∣ a + b * (k : ℤ) :=
  beq_iff_eq.trans Int.dvd_iff_emod_eq_zero.symm

private lemma condPos_eq_relMod {n k : ℕ} (hn : 1 ≤ n) (b x : ℕ) (hx : x ≤ 8) :
    (let r := (b * k) % n
     if r == 0 then x % n == 0
     else if n ≤ r + 8 then (r + x) % n == 0
     else false) = gpRelMod n k (x : ℤ) (b : ℤ) := by
  dsimp only
  have heq : (b * k + x) % n = ((b * k) % n + x) % n := (Nat.mod_add_mod (b * k) n x).symm
  have hrel : gpRelMod n k (x : ℤ) (b : ℤ) = true ↔ (b * k + x) % n = 0 := by
    rw [gpRelMod_eq_true_iff]
    rw [show (x : ℤ) + (b : ℤ) * (k : ℤ) = ((b * k + x : ℕ) : ℤ) by push_cast; ring,
      Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  rw [Bool.eq_iff_iff, hrel, heq]
  set r := (b * k) % n
  have hr_lt : r < n := Nat.mod_lt (b * k) (by omega)
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp only [beq_iff_eq, hr0, ↓reduceIte]
    by_cases hle : n ≤ r + 8
    · simp [hle]
    · have hlt : r + x < n := by omega
      simp [hle, Nat.mod_eq_of_lt hlt, hr0]

private lemma condNeg_eq_relMod {n k : ℕ} (hn : 1 ≤ n) (b x : ℕ) (hx1 : 1 ≤ x) (hx5 : x ≤ 5) :
    (let r := (b * k) % n
     if r ≤ 8 || n ≤ 8 then r == (x % n) else false) = gpRelMod n k (-(x : ℤ)) (b : ℤ) := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  have hrel : gpRelMod n k (-(x : ℤ)) (b : ℤ) = true ↔ (b * k) % n = x % n := by
    rw [gpRelMod_eq_true_iff]
    rw [show -(x : ℤ) + (b : ℤ) * (k : ℤ) = ((b * k : ℕ) : ℤ) - ((x : ℕ) : ℤ) by push_cast; ring,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff' x (b * k) n).trans eq_comm
  rw [Bool.eq_iff_iff, hrel]
  set r := (b * k) % n
  by_cases hrn : r ≤ 8 ∨ n ≤ 8
  · simp [hrn]
  · have h9r : 9 ≤ r := by omega
    have h9n : 9 ≤ n := by omega
    have hxn : x % n = x := Nat.mod_eq_of_lt (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hrn, ↓reduceIte, Bool.false_eq_true, hxn,
      false_iff]
    omega

private lemma mem_nzModFast_iff {n k : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (nzModFast n k).contains i = true ↔
      ∃ p ∈ gpPts46Idx, p.2 = i ∧ gpRelMod n k p.1.1 p.1.2 = true := by
  rw [contains_foldl_byBNat n k i]
  constructor
  · rintro ⟨⟨b, posL, negL⟩, hrow, hpos | hneg⟩
    · have hrow' := List.all_eq_true.mp byBNat_mem_pts46 (b, posL, negL) hrow
      simp only [Bool.and_eq_true] at hrow'
      rcases hpos with ⟨⟨x, j⟩, hp, rfl, hcond⟩
      have hp' := List.all_eq_true.mp hrow'.1 (x, j) hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hp'
      rw [condPos_eq_relMod hn b x hp'.1] at hcond
      exact ⟨(((x : ℤ), (b : ℤ)), j), hp'.2, rfl, hcond⟩
    · have hrow' := List.all_eq_true.mp byBNat_mem_pts46 (b, posL, negL) hrow
      simp only [Bool.and_eq_true] at hrow'
      rcases hneg with ⟨⟨x, j⟩, hp, rfl, hcond⟩
      have hp' := List.all_eq_true.mp hrow'.2 (x, j) hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hp'
      rw [condNeg_eq_relMod hn b x hp'.1.1 hp'.1.2] at hcond
      exact ⟨(((-(x : ℤ), (b : ℤ)), j)), hp'.2, rfl, hcond⟩
  · rintro ⟨⟨⟨a, b⟩, j⟩, hmem, rfl, hrel⟩
    have hspec := List.all_eq_true.mp pts46_mem_byBNat ((a, b), j) hmem
    rw [List.any_eq_true] at hspec
    obtain ⟨⟨bn, posL, negL⟩, hrow, hchk⟩ := hspec
    have hrow' := List.all_eq_true.mp byBNat_mem_pts46 (bn, posL, negL) hrow
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hchk hrow'
    rcases hchk with ⟨rfl, ⟨_, ⟨x, j'⟩, hxmem, rfl, rfl⟩ | ⟨_, ⟨x, j'⟩, hxmem, hxa, rfl⟩⟩
    · have hx' := List.all_eq_true.mp hrow'.1 (x, j') hxmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
      refine ⟨(bn, posL, negL), hrow, Or.inl ⟨(x, j'), hxmem, rfl, ?_⟩⟩
      rwa [condPos_eq_relMod hn bn x hx'.1]
    · have hx' := List.all_eq_true.mp hrow'.2 (x, j') hxmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
      have ha_eq : a = -(x : ℤ) := by omega
      subst ha_eq
      refine ⟨(bn, posL, negL), hrow, Or.inr ⟨(x, j'), hxmem, rfl, ?_⟩⟩
      rwa [condNeg_eq_relMod hn bn x hx'.1.1 hx'.1.2]

private def isSporadicBool (n k : ℕ) : Bool :=
  (n == 4 && k == 1) || (n == 5 && k == 2) || (n == 8 && k == 3) ||
    (n == 10 && k == 2) || (n == 10 && k == 3) || (n == 12 && k == 5) || (n == 24 && k == 5)

private lemma isSporadicBool_eq_false {n k : ℕ} (h : ¬ IsSporadicGPAutPair n k) :
    isSporadicBool n k = false := by
  rw [isSporadicGPAutPair_iff] at h
  cases hval : isSporadicBool n k
  · rfl
  · simp only [isSporadicBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hval
    tauto

private def checkRangeLit (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun n ↦
    (List.range' 1 ((n - 1) / 2)).all fun k ↦
      if !isSporadicBool n k ∧
          !((n == 3 && k == 1) || (n == 13 && k == 5) || (n == 26 && k == 5)) then
        sepPts (nzModFast n k)
      else true

private lemma chkLit_3_20 : checkRangeLit 3 20 = true := by decide

private lemma chkLit_23_11 : checkRangeLit 23 11 = true := by decide

private lemma chkLit_34_9 : checkRangeLit 34 9 = true := by decide

private lemma chkLit_43_8 : checkRangeLit 43 8 = true := by decide

private lemma chkLit_51_7 : checkRangeLit 51 7 = true := by decide

private lemma chkLit_58_7 : checkRangeLit 58 7 = true := by decide

private lemma sepPts_nzModFast_lt_65 {n k : ℕ} (hn65 : n < 65) (hk : 1 ≤ k)
    (hnk : 2 * k < n) (hns : ¬ IsSporadicGPAutPair n k)
    (hne : ¬ ((n = 3 ∧ k = 1) ∨ (n = 13 ∧ k = 5) ∨ (n = 26 ∧ k = 5))) :
    sepPts (nzModFast n k) = true := by
  have hsp : isSporadicBool n k = false := isSporadicBool_eq_false hns
  have hk_range : k ∈ List.range' 1 ((n - 1) / 2) :=
    List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩
  have extract : ∀ lo len, checkRangeLit lo len = true → lo ≤ n → n < lo + len →
      sepPts (nzModFast n k) = true := by
    intro lo len hchk hlo hhi
    simp only [checkRangeLit, List.all_eq_true] at hchk
    have hspec := hchk n (List.mem_range'_1.mpr ⟨hlo, hhi⟩) k hk_range
    simpa [hsp, hne, or_assoc] using hspec
  by_cases h23 : n < 23
  · exact extract 3 20 chkLit_3_20 (by omega) h23
  · by_cases h34 : n < 34
    · exact extract 23 11 chkLit_23_11 (by omega) h34
    · by_cases h43 : n < 43
      · exact extract 34 9 chkLit_34_9 (by omega) h43
      · by_cases h51 : n < 51
        · exact extract 43 8 chkLit_43_8 (by omega) h51
        · by_cases h58 : n < 58
          · exact extract 51 7 chkLit_51_7 (by omega) h58
          · exact extract 58 7 chkLit_58_7 (by omega) hn65

private def relGen (a₀ b₀ a b : ℤ) : Bool :=
  if a₀ == 0 && b₀ == 0 then a == 0 && b == 0
  else if a₀ != 0 then a % a₀ == 0 && (a / a₀) * b₀ == b
  else b % b₀ == 0 && (b / b₀) * a₀ == a

private lemma relGen_zero (a₀ b₀ : ℤ) : relGen a₀ b₀ 0 0 = true := by
  dsimp only [relGen]; split_ifs <;> simp

private lemma relGen_iff_exists_mul (a₀ b₀ a b : ℤ) :
    relGen a₀ b₀ a b = true ↔ ∃ q : ℤ, a = q * a₀ ∧ b = q * b₀ := by
  dsimp only [relGen]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
    rcases h1 with ⟨rfl, rfl⟩
    simp only [mul_zero, exists_const]
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1 h2 ⊢
    constructor
    · rintro ⟨hmod, hmul⟩
      refine ⟨a / a₀, ?_, hmul.symm⟩
      have hdiv := Int.mul_ediv_add_emod a a₀
      rw [hmod, add_zero, mul_comm] at hdiv; exact hdiv.symm
    · rintro ⟨q, rfl, rfl⟩
      exact ⟨Int.mul_emod_left q a₀, by rw [Int.mul_ediv_cancel _ h2]⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true, bne_eq_false_iff_eq] at h1 h2 ⊢
    subst h2
    have hb0 : b₀ ≠ 0 := fun hb ↦ by simp [hb] at h1
    constructor
    · rintro ⟨hmod, hmul⟩
      refine ⟨b / b₀, ?_, ?_⟩
      · simpa [zero_mul] using hmul.symm
      · have hdiv := Int.mul_ediv_add_emod b b₀
        rw [hmod, add_zero, mul_comm] at hdiv; exact hdiv.symm
    · rintro ⟨q, rfl, rfl⟩
      exact ⟨Int.mul_emod_left q b₀, by simp [Int.mul_ediv_cancel _ hb0]⟩

private lemma relGen_symm (a₀ b₀ a b : ℤ) : relGen a₀ b₀ (-a) (-b) = relGen a₀ b₀ a b := by
  rw [Bool.eq_iff_iff, relGen_iff_exists_mul, relGen_iff_exists_mul]
  refine ⟨fun ⟨q, h1, h2⟩ ↦ ⟨-q, ?_, ?_⟩, fun ⟨q, h1, h2⟩ ↦ ⟨-q, ?_, ?_⟩⟩
  · calc a = -(-a) := (neg_neg a).symm
      _ = -(q * a₀) := congrArg Neg.neg h1
      _ = -q * a₀ := by ring
  · calc b = -(-b) := (neg_neg b).symm
      _ = -(q * b₀) := congrArg Neg.neg h2
      _ = -q * b₀ := by ring
  · calc -a = -(q * a₀) := congrArg Neg.neg h1
      _ = -q * a₀ := by ring
  · calc -b = -(q * b₀) := congrArg Neg.neg h2
      _ = -q * b₀ := by ring

private def gpCanonicalGens : List (ℤ × ℤ) :=
  (0, 0) :: ((List.range' 1 8).flatMap fun (b₀ : ℕ) ↦
    (List.range' 0 (17 - 2 * b₀)).filterMap fun (t : ℕ) ↦
      let a₀ : ℤ := (t : ℤ) - (8 - (b₀ : ℤ))
      if a₀ == 0 && b₀ == 1 then none else some (a₀, (b₀ : ℤ)))

private lemma mem_gpCanonicalGens_of_pos {a₀ b₀ : ℤ} (hb0 : 0 < b₀)
    (hsum : a₀.natAbs + b₀.natAbs ≤ 8) (hne : ¬ (a₀ = 0 ∧ b₀ = 1)) :
    (a₀, b₀) ∈ gpCanonicalGens := by
  rw [gpCanonicalGens, List.mem_cons]
  right
  rw [List.mem_flatMap]
  have hmem_b : b₀.natAbs ∈ List.range' 1 8 := by simp only [List.mem_range'_1]; omega
  refine ⟨b₀.natAbs, hmem_b, ?_⟩
  rw [List.mem_filterMap]
  have hb_eq : (b₀.natAbs : ℤ) = b₀ := Int.natAbs_of_nonneg (by omega)
  have hmem_t :
      (a₀ + (8 - (b₀.natAbs : ℤ))).natAbs ∈ List.range' 0 (17 - 2 * b₀.natAbs) := by
    simp only [List.mem_range'_1, hb_eq]; omega
  refine ⟨(a₀ + (8 - (b₀.natAbs : ℤ))).natAbs, hmem_t, ?_⟩
  have hnn : 0 ≤ a₀ + (8 - (b₀.natAbs : ℤ)) := by omega
  have ha_eq : ((a₀ + (8 - (b₀.natAbs : ℤ))).natAbs : ℤ) - (8 - (b₀.natAbs : ℤ)) = a₀ := by
    rw [Int.natAbs_of_nonneg hnn]; ring
  dsimp only
  rw [ha_eq, hb_eq]
  have hcond : (a₀ == 0 && b₀.natAbs == 1) = false := by
    by_cases ha : a₀ = 0
    · have hb1 : b₀.natAbs ≠ 1 := by omega
      simp [ha, hb1]
    · simp [ha]
  simp [hcond]

private def nzGenPts (a₀ b₀ : ℤ) : List ℕ :=
  gpPts46Idx.filterMap fun (p, i) ↦ if relGen a₀ b₀ p.1 p.2 then some i else none

private lemma mem_nzGenPts_iff (a₀ b₀ : ℤ) (i : ℕ) :
    (nzGenPts a₀ b₀).contains i = true ↔
      ∃ p ∈ gpPts46Idx, p.2 = i ∧ relGen a₀ b₀ p.1.1 p.1.2 = true := by
  rw [List.contains_iff_mem, nzGenPts, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, j⟩, hp, hj⟩
    dsimp only at hj
    split_ifs at hj with hr
    exact ⟨(p, j), hp, Option.some.inj hj, hr⟩
  · rintro ⟨⟨p, j⟩, hp, rfl, hr⟩
    exact ⟨(p, j), hp, by simp [hr]⟩

private lemma checkCanonicalGens :
    gpCanonicalGens.all (fun p ↦ sepPts (nzGenPts p.1 p.2)) = true := by
  decide

private lemma relMod_collinear {n k : ℕ} (hn65 : 65 ≤ n) {a₁ b₁ a₂ b₂ : ℤ}
    (hs₁ : a₁.natAbs + b₁.natAbs ≤ 8) (hs₂ : a₂.natAbs + b₂.natAbs ≤ 8)
    (hr₁ : gpRelMod n k a₁ b₁ = true) (hr₂ : gpRelMod n k a₂ b₂ = true) :
    a₁ * b₂ = b₁ * a₂ := by
  rw [gpRelMod_eq_true_iff] at hr₁ hr₂
  have hdvd : (n : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
    have heq : a₁ * b₂ - a₂ * b₁ = (a₁ + b₁ * (k : ℤ)) * b₂ - (a₂ + b₂ * (k : ℤ)) * b₁ := by
      ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hr₁ b₂) (dvd_mul_of_dvd_left hr₂ b₁)
  have h1 : (a₁ * b₂ - a₂ * b₁).natAbs ≤
      (a₁.natAbs + b₁.natAbs) * (a₂.natAbs + b₂.natAbs) := by
    calc (a₁ * b₂ - a₂ * b₁).natAbs
        ≤ (a₁ * b₂).natAbs + (a₂ * b₁).natAbs := Int.natAbs_sub_le _ _
      _ = a₁.natAbs * b₂.natAbs + a₂.natAbs * b₁.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ (a₁.natAbs + b₁.natAbs) * (a₂.natAbs + b₂.natAbs) := by
          simp only [add_mul, mul_add]
          rw [Nat.mul_comm b₁.natAbs a₂.natAbs]; omega
  have habs : (a₁ * b₂ - a₂ * b₁).natAbs < n := by
    have h2 : (a₁.natAbs + b₁.natAbs) * (a₂.natAbs + b₂.natAbs) ≤ 64 := Nat.mul_le_mul hs₁ hs₂
    omega
  rw [mul_comm b₁ a₂]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using habs))

private lemma exists_gen_relMod_eq {n k : ℕ} (hn65 : 65 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n) :
    ∃ p ∈ gpCanonicalGens, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ 8 →
      gpRelMod n k a b = relGen p.1 p.2 a b := by
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-8 : ℤ) 8).filter
      (fun p ↦ p.1.natAbs + p.2.natAbs ≤ 8 ∧ gpRelMod n k p.1 p.2 = true)
  have hmemS : ∀ a b : ℤ, (a, b) ∈ S ↔ a.natAbs + b.natAbs ≤ 8 ∧ gpRelMod n k a b = true := by
    intro a b
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
    rintro ⟨hsum, _⟩; omega
  let S' : Finset (ℤ × ℤ) := S.filter (fun p ↦ p ≠ (0, 0))
  by_cases hne : S'.Nonempty
  · obtain ⟨⟨a₁, b₁⟩, hp₁, hmin⟩ :=
      Finset.exists_min_image S' (fun p ↦ p.1.natAbs + p.2.natAbs) hne
    simp only [S', Finset.mem_filter, hmemS, ne_eq, Prod.mk.injEq, not_and] at hp₁ hmin
    rcases hp₁ with ⟨⟨hsum₁, hr₁⟩, hnz₁⟩
    have hb1_ne : b₁ ≠ 0 := by
      intro hb0; subst hb0
      rw [gpRelMod_eq_true_iff, zero_mul, add_zero] at hr₁
      have ha0 : a₁ = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hr₁ (by simpa using show a₁.natAbs < n by omega)
      exact hnz₁ ha0 rfl
    obtain ⟨a₀, b₀, hb0_pos, hsum₀, hr₀, hmin₀⟩ :
        ∃ a₀ b₀ : ℤ, 0 < b₀ ∧ a₀.natAbs + b₀.natAbs ≤ 8 ∧ gpRelMod n k a₀ b₀ = true ∧
          (∀ a b : ℤ, a.natAbs + b.natAbs ≤ 8 → gpRelMod n k a b = true →
            ¬ (a = 0 ∧ b = 0) → a₀.natAbs + b₀.natAbs ≤ a.natAbs + b.natAbs) := by
      rcases lt_or_gt_of_ne hb1_ne with hb_neg | hb_pos
      · refine ⟨-a₁, -b₁, by omega, by simpa using hsum₁, ?_, fun a b hs hr hnz ↦ ?_⟩
        · simpa [gpRelMod_symm] using hr₁
        · simpa using hmin (a, b) ⟨⟨hs, hr⟩, fun h ↦ hnz (Prod.mk.inj h)⟩
      · exact ⟨a₁, b₁, hb_pos, hsum₁, hr₁, fun a b hs hr hnz ↦
          hmin (a, b) ⟨⟨hs, hr⟩, fun h ↦ hnz (Prod.mk.inj h)⟩⟩
    have hnot01 : ¬ (a₀ = 0 ∧ b₀ = 1) := by
      rintro ⟨rfl, rfl⟩
      rw [gpRelMod_eq_true_iff, zero_add, one_mul] at hr₀
      have hk0 : (k : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hr₀ (by simpa using show k < n by omega)
      omega
    refine ⟨(a₀, b₀), mem_gpCanonicalGens_of_pos hb0_pos hsum₀ hnot01, fun a b hs ↦ ?_⟩
    rw [Bool.eq_iff_iff, relGen_iff_exists_mul]
    constructor
    · intro hr
      have hcol : a * b₀ = b * a₀ := relMod_collinear hn65 hs hsum₀ hr hr₀
      let q := b / b₀
      let r := b % b₀
      have hdiv : b₀ * q + r = b := Int.mul_ediv_add_emod b b₀
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg b (by omega)
      have hr_lt : r < b₀ := by
        simpa [abs_of_pos hb0_pos] using Int.emod_lt b (ne_of_gt hb0_pos)
      let a' := a - q * a₀
      let b' := r
      have ha'b0 : a' * b₀ = r * a₀ := by
        calc (a - q * a₀) * b₀ = a * b₀ - q * (a₀ * b₀) := by ring
          _ = b * a₀ - q * (b₀ * a₀) := by rw [hcol, mul_comm a₀ b₀]
          _ = (b - b₀ * q) * a₀ := by ring
          _ = r * a₀ := by rw [← hdiv]; ring
      have ha'_le : a'.natAbs ≤ a₀.natAbs := by
        by_cases ha0 : a₀ = 0
        · rw [ha0, mul_zero] at ha'b0
          rw [(mul_eq_zero.mp ha'b0).resolve_right (by omega)]
          exact Nat.zero_le _
        · have hmul_abs : (a' * b₀).natAbs = (r * a₀).natAbs := congrArg Int.natAbs ha'b0
          rw [Int.natAbs_mul, Int.natAbs_mul] at hmul_abs
          have h1 : r.natAbs < b₀.natAbs := by omega
          have h2 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha0
          have hmul_lt : a'.natAbs * b₀.natAbs < a₀.natAbs * b₀.natAbs := by
            rw [hmul_abs, mul_comm r.natAbs a₀.natAbs]
            exact Nat.mul_lt_mul_of_pos_left h1 h2
          exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul_lt)
      have hb'_lt : b'.natAbs < b₀.natAbs := by omega
      have hsum' : a'.natAbs + b'.natAbs ≤ 8 := by omega
      have hr' : gpRelMod n k a' b' = true := by
        rw [gpRelMod_eq_true_iff] at hr hr₀ ⊢
        have heq' : a' + b' * (k : ℤ) = (a + b * (k : ℤ)) - q * (a₀ + b₀ * (k : ℤ)) := by
          dsimp [a', b']; rw [← hdiv]; ring
        rw [heq']; exact dvd_sub hr (dvd_mul_of_dvd_right hr₀ q)
      have hzero' : a' = 0 ∧ b' = 0 := by
        by_contra hnz'
        have hle' := hmin₀ a' b' hsum' hr' hnz'
        omega
      dsimp only [b'] at hzero'
      refine ⟨q, sub_eq_zero.mp hzero'.1, ?_⟩
      dsimp only; rw [← hdiv, hzero'.2, add_zero, mul_comm]
    · rintro ⟨q, rfl, rfl⟩
      rw [gpRelMod_eq_true_iff] at hr₀ ⊢
      rw [show q * a₀ + q * b₀ * (k : ℤ) = q * (a₀ + b₀ * (k : ℤ)) by ring]
      exact dvd_mul_of_dvd_right hr₀ q
  · refine ⟨(0, 0), List.mem_cons_self, fun a b hs ↦ ?_⟩
    rw [Bool.eq_iff_iff, relGen_iff_exists_mul]
    simp only [mul_zero, exists_const]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · by_contra hnz
      exact hne ⟨(a, b), Finset.mem_filter.mpr ⟨(hmemS a b).mpr ⟨hs, hr⟩,
        fun h ↦ hnz (Prod.mk.inj h)⟩⟩
    · rintro ⟨rfl, rfl⟩; exact gpRelMod_zero n k

private def gpPathSepAt (rel : ℤ → ℤ → Bool) (m : ℕ) : Bool :=
  let cO := gpCountPathsAux rel false 1 0 m (0, 0, false) none [(0, 0, false)]
  let cS := gpCountPathsAux rel true 0 0 m (0, 0, false) none [(0, 0, false)]
  let cI := gpCountPathsAux rel true 0 1 m (0, 0, true) none [(0, 0, true)]
  (cS != cO && cS != cI) || (cO != cS && cO != cI) || (cI != cS && cI != cO)

private lemma gp_sep_3_1 : gpPathSepAt (gpRelMod 3 1) 2 = true := by decide

private lemma gp_sep_13_5 : gpPathSepAt (gpRelMod 13 5) 6 = true := by decide

private lemma gp_sep_26_5 : gpPathSepAt (gpRelMod 26 5) 9 = true := by decide

private lemma gp_path_count_separation {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k) :
    ∃ m : ℕ, 2 ≤ m ∧
      let cO := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inl 1) m)
      let cS := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inr 0) m)
      let cI := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
        (.inr 0) (.inr (k : ZMod n)) m)
      (cS ≠ cO ∧ cS ≠ cI) ∨ (cO ≠ cS ∧ cO ≠ cI) ∨ (cI ≠ cS ∧ cI ≠ cO) := by
  have hn3 : 3 ≤ n := by omega
  have hevO : ∀ m, Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
      (.inl 0) (.inl 1) m) =
      gpCountPathsAux (gpRelMod n k) false 1 0 m (0, 0, false) none [(0, 0, false)] := by
    intro m
    simpa using card_simplePathTuple_eq_gpCountPathsAux hn3 hk hnk false false 1 0 m
  have hevS : ∀ m, Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
      (.inl 0) (.inr 0) m) =
      gpCountPathsAux (gpRelMod n k) true 0 0 m (0, 0, false) none [(0, 0, false)] := by
    intro m
    simpa using card_simplePathTuple_eq_gpCountPathsAux hn3 hk hnk false true 0 0 m
  have hevI : ∀ m, Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
      (.inr 0) (.inr (k : ZMod n)) m) =
      gpCountPathsAux (gpRelMod n k) true 0 1 m (0, 0, true) none [(0, 0, true)] := by
    intro m
    simpa using card_simplePathTuple_eq_gpCountPathsAux hn3 hk hnk true true 0 1 m
  by_cases hspec : (n = 3 ∧ k = 1) ∨ (n = 13 ∧ k = 5) ∨ (n = 26 ∧ k = 5)
  · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨2, by decide, ?_⟩
      rw [hevO 2, hevS 2, hevI 2]; simpa [gpPathSepAt, or_assoc] using gp_sep_3_1
    · refine ⟨6, by decide, ?_⟩
      rw [hevO 6, hevS 6, hevI 6]; simpa [gpPathSepAt, or_assoc] using gp_sep_13_5
    · refine ⟨9, by decide, ?_⟩
      rw [hevO 9, hevS 9, hevI 9]; simpa [gpPathSepAt, or_assoc] using gp_sep_26_5
  · refine ⟨7, by decide, ?_⟩
    rw [hevO 7, hevS 7, hevI 7]
    rw [gpCountPathsAux_eq_unpruned (gpRelMod n k) (gpRelMod_zero n k) false 1 0 7 (0, 0, false)
        none [(0, 0, false)] List.mem_cons_self (fun _ h ↦ by cases h),
      gpCountPathsAux_eq_unpruned (gpRelMod n k) (gpRelMod_zero n k) true 0 0 7 (0, 0, false)
        none [(0, 0, false)] List.mem_cons_self (fun _ h ↦ by cases h),
      gpCountPathsAux_eq_unpruned (gpRelMod n k) (gpRelMod_zero n k) true 0 1 7 (0, 0, true)
        none [(0, 0, true)] List.mem_cons_self (fun _ h ↦ by cases h)]
    by_cases hn65 : n < 65
    · have hsep := sepPts_nzModFast_lt_65 hn65 hk hnk hns hspec
      rw [gpEvalLit_eq_countPathsAux_7 (gpRelMod n k) (gpRelMod_zero n k) (gpRelMod_symm n k)
          (nzModFast n k) (mem_nzModFast_iff (by omega)) false false 1 0 litO
          allValidO litO_eq,
        gpEvalLit_eq_countPathsAux_7 (gpRelMod n k) (gpRelMod_zero n k) (gpRelMod_symm n k)
          (nzModFast n k) (mem_nzModFast_iff (by omega)) false true 0 0 litS
          allValidS litS_eq,
        gpEvalLit_eq_countPathsAux_7 (gpRelMod n k) (gpRelMod_zero n k) (gpRelMod_symm n k)
          (nzModFast n k) (mem_nzModFast_iff (by omega)) true true 0 1 litI
          allValidI litI_eq]
      simpa [sepPts, or_assoc] using hsep
    · obtain ⟨p, hp_mem, hagree⟩ := exists_gen_relMod_eq (by omega) hk hnk
      have hchk := List.all_eq_true.mp checkCanonicalGens p hp_mem
      have hcongr : ∀ sr er ea eb, ea.natAbs + eb.natAbs ≤ 1 →
          gpCountPathsUnpruned (gpRelMod n k) er ea eb 7 (0, 0, sr) [(0, 0, sr)] =
            gpCountPathsUnpruned (relGen p.1 p.2) er ea eb 7 (0, 0, sr) [(0, 0, sr)] := by
        intro sr er ea eb heb
        rw [← gpCountPathsAux_eq_unpruned (gpRelMod n k) (gpRelMod_zero n k) er ea eb 7
            (0, 0, sr) none [(0, 0, sr)] List.mem_cons_self (fun _ h ↦ by cases h),
          ← gpCountPathsAux_eq_unpruned (relGen p.1 p.2) (relGen_zero p.1 p.2) er ea eb 7
            (0, 0, sr) none [(0, 0, sr)] List.mem_cons_self (fun _ h ↦ by cases h),
          gpCountPathsAux_root_eq_card (gpRelMod n k) (gpRelMod_zero n k),
          gpCountPathsAux_root_eq_card (relGen p.1 p.2) (relGen_zero p.1 p.2)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun dirs ↦
          gpValidDirs_congr (gpRelMod n k) (relGen p.1 p.2) sr er ea eb
            (fun a b hab ↦ hagree a b (by omega)) dirs)
      rw [hcongr false false 1 0 (by decide), hcongr false true 0 0 (by decide),
        hcongr true true 0 1 (by decide),
        gpEvalLit_eq_countPathsAux_7 (relGen p.1 p.2) (relGen_zero p.1 p.2) (relGen_symm p.1 p.2)
          (nzGenPts p.1 p.2) (mem_nzGenPts_iff p.1 p.2) false false 1 0 litO
          allValidO litO_eq,
        gpEvalLit_eq_countPathsAux_7 (relGen p.1 p.2) (relGen_zero p.1 p.2) (relGen_symm p.1 p.2)
          (nzGenPts p.1 p.2) (mem_nzGenPts_iff p.1 p.2) false true 0 0 litS
          allValidS litS_eq,
        gpEvalLit_eq_countPathsAux_7 (relGen p.1 p.2) (relGen_zero p.1 p.2) (relGen_symm p.1 p.2)
          (nzGenPts p.1 p.2) (mem_nzGenPts_iff p.1 p.2) true true 0 1 litI
          allValidI litI_eq]
      simpa [sepPts, or_assoc] using hchk

private lemma card_simplePathTuple_outer_edge {n k : ℕ} [NeZero n] (j j' : ZMod n)
    (hadj : (generalizedPetersenGraph n k).Adj (.inl j) (.inl j')) (m : ℕ) :
    Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl j) (.inl j') m) =
      Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inl 1) m) := by
  rw [generalizedPetersenGraph_adj_inl_inl] at hadj
  rcases hadj.2 with rfl | rfl
  · have h := card_simplePathTuple_iso (gpShift n k (-j)) (.inl j) (.inl (j + 1)) m
    simpa [add_comm] using h.symm
  · rw [card_simplePathTuple_comm]
    have h := card_simplePathTuple_iso (gpShift n k (-j')) (.inl j') (.inl (j' + 1)) m
    simpa [add_comm] using h.symm

private lemma card_simplePathTuple_inner_edge {n k : ℕ} [NeZero n] (j j' : ZMod n)
    (hadj : (generalizedPetersenGraph n k).Adj (.inr j) (.inr j')) (m : ℕ) :
    Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inr j) (.inr j') m) =
      Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
        (.inr 0) (.inr (k : ZMod n)) m) := by
  rw [generalizedPetersenGraph_adj_inr_inr] at hadj
  rcases hadj.2 with rfl | rfl
  · have h := card_simplePathTuple_iso (gpShift n k (-j)) (.inr j) (.inr (j + k)) m
    simpa [add_comm] using h.symm
  · rw [card_simplePathTuple_comm]
    have h := card_simplePathTuple_iso (gpShift n k (-j')) (.inr j') (.inr (j' + k)) m
    simpa [add_comm] using h.symm

private lemma card_simplePathTuple_spoke_edge {n k : ℕ} [NeZero n] (j j' : ZMod n)
    (hadj : (generalizedPetersenGraph n k).Adj (.inl j) (.inr j')) (m : ℕ) :
    Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl j) (.inr j') m) =
      Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inr 0) m) := by
  rw [generalizedPetersenGraph_adj_inl_inr] at hadj
  subst hadj
  have h := card_simplePathTuple_iso (gpShift n k (-j)) (.inl j) (.inr j) m
  simpa using h.symm

private lemma card_simplePathTuple_spoke_edge_symm {n k : ℕ} [NeZero n] (j j' : ZMod n)
    (hadj : (generalizedPetersenGraph n k).Adj (.inr j) (.inl j')) (m : ℕ) :
    Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inr j) (.inl j') m) =
      Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inr 0) m) := by
  rw [card_simplePathTuple_comm]
  exact card_simplePathTuple_spoke_edge j' j hadj.symm m

/-- **Frucht–Graver–Watkins outer-cycle block of imprimitivity**: whenever `1 ≤ k`, `2 * k < n`,
and `(n, k)` is not one of the seven sporadic pairs, every automorphism of `GP(n, k)` maps
the outer rim either entirely into the outer rim or entirely into the inner rim. -/
theorem gp_aut_maps_outer_or_inner {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hns : ¬ IsSporadicGPAutPair n k)
    (φ : generalizedPetersenGraph n k ≃g generalizedPetersenGraph n k) :
    (∀ j : ZMod n, ∃ j' : ZMod n, φ (.inl j) = .inl j') ∨
      (∀ j : ZMod n, ∃ j' : ZMod n, φ (.inl j) = .inr j') := by
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, _, hsep⟩ := gp_path_count_separation hk hnk hns
  dsimp only at hsep
  set cO := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inl 1) m)
  set cS := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k) (.inl 0) (.inr 0) m)
  set cI := Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
    (.inr 0) (.inr (k : ZMod n)) m)
  rcases hsep with ⟨hSO, hSI⟩ | ⟨hOS, hOI⟩ | ⟨hIS, hIO⟩
  · -- Spokes are preserved, so non-spokes cannot cross between rings
    have hsame_ring : ∀ j : ZMod n,
        (φ (.inl j)).isLeft = (φ (.inl (j + 1))).isLeft := by
      intro j
      have hadj0 : (generalizedPetersenGraph n k).Adj (.inl j) (.inl (j + 1)) :=
        generalizedPetersenGraph_adj_outer_add hn3 j
      have hadj := φ.map_adj_iff.mpr hadj0
      have hcnt : Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
          (φ (.inl j)) (φ (.inl (j + 1))) m) = cO := by
        rw [card_simplePathTuple_iso φ]
        exact card_simplePathTuple_outer_edge j (j + 1) hadj0 m
      rcases hx : φ (.inl j) with a | a <;> rcases hy : φ (.inl (j + 1)) with b | b
      · rfl
      · rw [hx, hy] at hadj hcnt
        rw [card_simplePathTuple_spoke_edge a b hadj m] at hcnt
        exact absurd hcnt hSO
      · rw [hx, hy] at hadj hcnt
        rw [card_simplePathTuple_spoke_edge_symm a b hadj m] at hcnt
        exact absurd hcnt hSO
      · rfl
    have hnat : ∀ t : ℕ, (φ (.inl (t : ZMod n))).isLeft = (φ (.inl 0)).isLeft := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h := (hsame_ring (t : ZMod n)).symm
        push_cast at h ⊢
        exact h.trans ih
    rcases h0 : φ (.inl 0) with a | a
    · refine Or.inl fun j ↦ ?_
      have hj := hnat j.val
      rw [ZMod.natCast_zmod_val, h0, Sum.isLeft_inl] at hj
      rcases hfj : φ (.inl j) with b | b
      · exact ⟨b, rfl⟩
      · simp [hfj] at hj
    · refine Or.inr fun j ↦ ?_
      have hj := hnat j.val
      rw [ZMod.natCast_zmod_val, h0, Sum.isLeft_inr] at hj
      rcases hfj : φ (.inl j) with b | b
      · simp [hfj] at hj
      · exact ⟨b, rfl⟩
  · -- Outer edges are preserved
    refine Or.inl fun j ↦ ?_
    have hadj0 : (generalizedPetersenGraph n k).Adj (.inl j) (.inl (j + 1)) :=
      generalizedPetersenGraph_adj_outer_add hn3 j
    have hadj := φ.map_adj_iff.mpr hadj0
    have hcnt : Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
        (φ (.inl j)) (φ (.inl (j + 1))) m) = cO := by
      rw [card_simplePathTuple_iso φ]
      exact card_simplePathTuple_outer_edge j (j + 1) hadj0 m
    rcases hx : φ (.inl j) with a | a
    · exact ⟨a, rfl⟩
    · rcases hy : φ (.inl (j + 1)) with b | b
      · rw [hx, hy] at hadj hcnt
        rw [card_simplePathTuple_spoke_edge_symm a b hadj m] at hcnt
        exact absurd hcnt.symm hOS
      · rw [hx, hy] at hadj hcnt
        rw [card_simplePathTuple_inner_edge a b hadj m] at hcnt
        exact absurd hcnt.symm hOI
  · -- Inner edges are preserved, hence inner vertices map bijectively to inner vertices
    have hinr : ∀ j : ZMod n, ∃ j' : ZMod n, φ (.inr j) = .inr j' := by
      intro j
      have hadj0 : (generalizedPetersenGraph n k).Adj (.inr j) (.inr (j + (k : ZMod n))) :=
        generalizedPetersenGraph_adj_inner_add hk hnk j
      have hadj := φ.map_adj_iff.mpr hadj0
      have hcnt : Fintype.card (SimplePathTuple (generalizedPetersenGraph n k)
          (φ (.inr j)) (φ (.inr (j + (k : ZMod n)))) m) = cI := by
        rw [card_simplePathTuple_iso φ]
        exact card_simplePathTuple_inner_edge j (j + (k : ZMod n)) hadj0 m
      rcases hx : φ (.inr j) with a | a
      · rcases hy : φ (.inr (j + (k : ZMod n))) with b | b
        · rw [hx, hy] at hadj hcnt
          rw [card_simplePathTuple_outer_edge a b hadj m] at hcnt
          exact absurd hcnt.symm hIO
        · rw [hx, hy] at hadj hcnt
          rw [card_simplePathTuple_spoke_edge a b hadj m] at hcnt
          exact absurd hcnt.symm hIS
      · exact ⟨a, rfl⟩
    choose f hf using hinr
    have hfinj : Function.Injective f := fun x y hxy ↦ by
      have hinj : φ (.inr x) = φ (.inr y) := by rw [hf x, hf y, hxy]
      exact Sum.inr.inj (φ.injective hinj)
    have hfsurj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩ |>.2
    refine Or.inl fun j ↦ ?_
    rcases hfj : φ (.inl j) with a | a
    · exact ⟨a, rfl⟩
    · obtain ⟨j', rfl⟩ := hfsurj a
      have hinj : φ (.inl j) = φ (.inr j') := hfj.trans (hf j').symm
      exact absurd (φ.injective hinj) (by simp)

end OuterBlockOfImprimitivity

end SimpleGraph
