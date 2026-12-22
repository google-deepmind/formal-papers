module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Lift
import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import Mathlib.Tactic.FinCases

/-!
# Minimal Symmetry Orbits and Generalized 4-Connectivity of Hypercubes

This module verifies the Lin--Zhang theorem
(`SimpleGraph.generalizedConnectivity_hypercubeGraph_four`) that `κ₄(Q_n) = n - 1` for all `2 ≤ n`
(and hence `κ₃(Q_n) = n - 1` for `3 ≤ n` via
`SimpleGraph.generalizedConnectivity_hypercubeGraph_three`) by combining:

1. Bitwise discovery-order verification of `16` canonical minimal $4$-terminal orbits in
   dimensions `2 ≤ d ≤ 7`;
2. Exhaustive verification that all `128` distinct-row $4$-terminal column masks map into one
   of the `16` canonical minimal orbits under the `24` row permutations preserving row `0`;
3. Strong induction on `n` using constant-coordinate (`SimpleGraph.lift_const`) and
   duplicate-coordinate (`SimpleGraph.lift_duplicate`) Steiner-tree lifting.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

section MinimalOrbits

/-! ### 1. Bitwise discovery-order tree checker and 16 canonical minimal orbits -/

private def pow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | _ => 128

private def bitAt (n k : ℕ) : Bool := (n / pow2 k) % 2 == 1

private def setBitNat (a k : ℕ) : ℕ := if bitAt a k then a else a + pow2 k

private def isCubeEdgeNat (d u v : ℕ) : Bool :=
  u < 2 ^ d && v < 2 ^ d && (List.range d).countP (fun b ↦ bitAt u b != bitAt v b) == 1

private def canonPair (u v : ℕ) : ℕ × ℕ := if u ≤ v then (u, v) else (v, u)

private def treeVerts (r : ℕ) (es : List (ℕ × ℕ)) : List ℕ := r :: es.map Prod.fst

private def checkTreeAux (d : ℕ) (seen : List ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (c, p) :: rest =>
    p ∈ seen && !(c ∈ seen) && isCubeEdgeNat d c p && checkTreeAux d (c :: seen) rest

private def checkTree (d : ℕ) (S : List ℕ) (t : ℕ × List (ℕ × ℕ)) : Bool :=
  t.1 < 2 ^ d && checkTreeAux d [t.1] t.2 && S.all (fun s ↦ s ∈ treeVerts t.1 t.2)

private def treesDisjoint (S : List ℕ) (r₁ : ℕ) (e₁ : List (ℕ × ℕ))
    (r₂ : ℕ) (e₂ : List (ℕ × ℕ)) : Bool :=
  let v₁ := treeVerts r₁ e₁; let v₂ := treeVerts r₂ e₂
  let ce₁ := e₁.map fun ab ↦ canonPair ab.1 ab.2
  let ce₂ := e₂.map fun ab ↦ canonPair ab.1 ab.2
  v₁.all (fun x ↦ !(x ∈ v₂) || x ∈ S) && ce₁.all (fun e ↦ !(e ∈ ce₂))

private def pairwiseTreesDisjoint (S : List ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (r, es) :: rest =>
    rest.all (fun t ↦ treesDisjoint S r es t.1 t.2) && pairwiseTreesDisjoint S rest

private def checkTreeFamily (d : ℕ) (S : List ℕ) (trees : List (ℕ × List (ℕ × ℕ))) : Bool :=
  S.length == 4 && S.Nodup && S.all (fun s ↦ decide (s < 2 ^ d)) &&
    trees.length == d - 1 && trees.all (checkTree d S) && pairwiseTreesDisjoint S trees

private def sigBool (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b1 != b0 then 1 else 0) + (if b2 != b0 then 2 else 0) + (if b3 != b0 then 4 else 0)

private def colBit (c : ℕ) : Fin 4 → Bool
  | 0 => false | 1 => bitAt c 0 | 2 => bitAt c 1 | 3 => bitAt c 2

private def colsMask (cols : List ℕ) : ℕ :=
  (List.range 7).foldl
    (fun acc c ↦ if decide ((c + 1) ∈ cols) then setBitNat acc c else acc) 0

private structure OrbitSpec where
  d : ℕ
  mask : ℕ
  cols : List ℕ
  S : List ℕ
  trees : List (ℕ × List (ℕ × ℕ))

private def checkOrbitSpec (o : OrbitSpec) : Bool :=
  decide (2 ≤ o.d) && o.cols.length == o.d && o.cols.Nodup &&
    o.cols.all (fun c ↦ decide (1 ≤ c) && decide (c ≤ 7)) &&
    colsMask o.cols == o.mask && o.S.head? == some 0 &&
    checkTreeFamily o.d o.S o.trees &&
    (List.range o.d).all fun bi ↦
      match o.S[1]?, o.S[2]?, o.S[3]?, o.cols[bi]? with
      | some s1, some s2, some s3, some col =>
        sigBool false (bitAt s1 bi) (bitAt s2 bi) (bitAt s3 bi) == col
      | _, _, _, _ => false

private def canonOrbits : List OrbitSpec := [
  ⟨2, 20, [3, 5], [0, 3, 1, 2], [(0, [(2, 0), (1, 0), (3, 1)])]⟩,
  ⟨3, 11, [1, 2, 4], [0, 1, 2, 4], [
    (0, [(2, 0), (4, 0), (3, 2), (1, 3)]), (1, [(0, 1), (5, 1), (4, 5), (6, 4), (2, 6)])]⟩,
  ⟨3, 19, [1, 2, 5], [0, 5, 2, 4], [
    (0, [(2, 0), (4, 0), (5, 4)]), (5, [(1, 5), (0, 1), (3, 1), (2, 3), (6, 2), (4, 6)])]⟩,
  ⟨3, 21, [1, 3, 5], [0, 7, 2, 4], [
    (0, [(2, 0), (4, 0), (3, 2), (7, 3)]), (7, [(6, 7), (2, 6), (4, 6), (5, 4), (1, 5), (0, 1)])]⟩,
  ⟨3, 52, [3, 5, 6], [0, 3, 5, 6], [
    (0, [(2, 0), (6, 2), (3, 2), (4, 0), (5, 4)]), (3, [(7, 3), (5, 7), (6, 7), (1, 3), (0, 1)])]⟩,
  ⟨4, 15, [1, 2, 3, 4], [0, 5, 6, 8], [
    (0, [(8, 0), (4, 0), (5, 4), (6, 4)]),
    (5, [(7, 5), (6, 7), (1, 5), (0, 1), (9, 1), (8, 9)]),
    (6, [(2, 6), (0, 2), (10, 2), (8, 10), (12, 8), (13, 12), (5, 13)])]⟩,
  ⟨4, 23, [1, 2, 3, 5], [0, 13, 6, 8], [
    (0, [(8, 0), (2, 0), (6, 2), (12, 8), (13, 12)]),
    (13, [(9, 13), (8, 9), (1, 9), (0, 1), (5, 1), (7, 5), (6, 7)]),
    (6, [(4, 6), (0, 4), (14, 6), (10, 14), (8, 10), (15, 14), (13, 15)])]⟩,
  ⟨4, 75, [1, 2, 4, 7], [0, 9, 10, 12], [
    (0, [(8, 0), (10, 8), (12, 8), (9, 8)]),
    (9, [(11, 9), (10, 11), (13, 9), (12, 13), (2, 10), (0, 2)]),
    (10, [(14, 10), (12, 14), (4, 12), (0, 4), (1, 0), (9, 1)])]⟩,
  ⟨4, 51, [1, 2, 5, 6], [0, 5, 10, 12], [
    (0, [(8, 0), (10, 8), (12, 8), (1, 0), (5, 1)]),
    (5, [(4, 5), (0, 4), (12, 4), (14, 12), (10, 14)]),
    (10, [(2, 10), (0, 2), (3, 2), (7, 3), (5, 7), (13, 5), (12, 13)])]⟩,
  ⟨4, 53, [1, 3, 5, 6], [0, 7, 10, 12], [
    (0, [(8, 0), (10, 8), (12, 8), (2, 0), (3, 2), (7, 3)]),
    (7, [(6, 7), (14, 6), (10, 14), (12, 14), (4, 6), (0, 4)]),
    (10, [(11, 10), (15, 11), (7, 15), (13, 15), (12, 13), (5, 7), (1, 5), (0, 1)])]⟩,
  ⟨5, 31, [1, 2, 3, 4, 5], [0, 21, 6, 24], [
    (0, [(8, 0), (24, 8), (2, 0), (6, 2), (7, 6), (5, 7), (21, 5)]),
    (21, [(17, 21), (25, 17), (24, 25), (16, 24), (0, 16), (18, 16), (22, 18), (6, 22)]),
    (6, [(4, 6), (0, 4), (20, 4), (21, 20), (28, 20), (24, 28)]),
    (24, [(26, 24), (10, 26), (14, 10), (6, 14), (11, 10), (9, 11), (1, 9), (0, 1), (13, 9),
      (29, 13), (21, 29)])]⟩,
  ⟨5, 79, [1, 2, 3, 4, 7], [0, 21, 22, 24], [
    (0, [(8, 0), (24, 8), (2, 0), (6, 2), (22, 6), (20, 22), (21, 20)]),
    (21, [(23, 21), (22, 23), (5, 21), (1, 5), (0, 1), (9, 1), (25, 9), (24, 25)]),
    (22, [(18, 22), (16, 18), (24, 16), (0, 16), (17, 16), (21, 17)]),
    (24, [(26, 24), (30, 26), (22, 30), (28, 24), (29, 28), (21, 29), (12, 28), (4, 12), (0, 4)])]⟩,
  ⟨5, 55, [1, 2, 3, 5, 6], [0, 13, 22, 24], [
    (0, [(8, 0), (24, 8), (9, 8), (13, 9), (4, 0), (20, 4), (22, 20)]),
    (13, [(29, 13), (28, 29), (24, 28), (16, 24), (0, 16), (18, 16), (22, 18)]),
    (22, [(6, 22), (2, 6), (0, 2), (10, 2), (26, 10), (24, 26), (14, 6), (12, 14), (13, 12)]),
    (24, [(25, 24), (17, 25), (1, 17), (0, 1), (5, 1), (13, 5), (7, 5), (23, 7), (22, 23)])]⟩,
  ⟨6, 63, [1, 2, 3, 4, 5, 6], [0, 21, 38, 56], [
    (0, [(4, 0), (5, 4), (21, 5), (6, 4), (38, 6), (8, 0), (24, 8), (56, 24)]),
    (21, [(17, 21), (1, 17), (0, 1), (49, 17), (57, 49), (56, 57), (3, 1), (35, 3), (34, 35),
      (38, 34)]),
    (38, [(36, 38), (32, 36), (0, 32), (48, 32), (56, 48), (52, 36), (53, 52), (21, 53)]),
    (56, [(40, 56), (42, 40), (46, 42), (38, 46), (10, 42), (2, 10), (0, 2), (18, 2), (19, 18),
      (23, 19), (21, 23)]),
    (0, [(16, 0), (20, 16), (21, 20), (28, 20), (60, 28), (56, 60), (62, 60), (54, 62),
      (38, 54)])]⟩,
  ⟨6, 95, [1, 2, 3, 4, 5, 7], [0, 53, 38, 56], [
    (0, [(2, 0), (6, 2), (38, 6), (32, 0), (48, 32), (56, 48), (52, 48), (53, 52)]),
    (53, [(61, 53), (57, 61), (56, 57), (24, 56), (8, 24), (0, 8), (55, 53), (39, 55), (38, 39)]),
    (38, [(36, 38), (4, 36), (0, 4), (37, 36), (53, 37), (44, 36), (40, 44), (56, 40)]),
    (56, [(60, 56), (62, 60), (54, 62), (38, 54), (22, 54), (18, 22), (16, 18), (0, 16),
      (17, 16), (21, 17), (53, 21)]),
    (0, [(1, 0), (33, 1), (49, 33), (53, 49), (35, 33), (34, 35), (38, 34), (42, 34), (58, 42),
      (56, 58)])]⟩,
  ⟨7, 127, [1, 2, 3, 4, 5, 6, 7], [0, 85, 102, 120], [
    (0, [(4, 0), (5, 4), (69, 5), (85, 69), (68, 4), (100, 68), (102, 100), (96, 100),
      (104, 96), (120, 104)]),
    (85, [(81, 85), (65, 81), (1, 65), (0, 1), (80, 81), (88, 80), (120, 88), (2, 0), (6, 2),
      (70, 6), (102, 70)]),
    (102, [(103, 102), (101, 103), (117, 101), (85, 117), (116, 117), (124, 116), (120, 124),
      (97, 101), (33, 97), (32, 33), (0, 32)]),
    (120, [(122, 120), (106, 122), (110, 106), (102, 110), (98, 102), (66, 98), (64, 66),
      (0, 64), (82, 66), (86, 82), (84, 86), (85, 84)]),
    (0, [(16, 0), (17, 16), (21, 17), (85, 21), (48, 16), (56, 48), (120, 56), (52, 48),
      (36, 52), (38, 36), (102, 38)]),
    (85, [(87, 85), (119, 87), (118, 119), (102, 118), (114, 118), (112, 114), (120, 112),
      (50, 114), (34, 50), (42, 34), (10, 42), (8, 10), (0, 8)])]⟩
]

private lemma canonOrbits_ok : canonOrbits.all checkOrbitSpec = true := by decide

private abbrev Perm4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def permApp (p : Perm4) : Fin 4 → Fin 4
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2

private def perms24 : List Perm4 := [
  (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
  (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
  (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
  (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)
]

private def mapCol (p : Perm4) (c : ℕ) : ℕ :=
  sigBool (colBit c (permApp p 0)) (colBit c (permApp p 1))
    (colBit c (permApp p 2)) (colBit c (permApp p 3))

private def applyPermMask (p : Perm4) (m : ℕ) : ℕ :=
  (List.range 7).foldl
    (fun acc c ↦ if bitAt m c then setBitNat acc (mapCol p (c + 1) - 1) else acc) 0

private def maskRowDiffers (m : ℕ) (r₁ r₂ : Fin 4) : Bool :=
  (List.range 7).any fun c ↦ bitAt m c && (colBit (c + 1) r₁ != colBit (c + 1) r₂)

private def distinctRows (m : ℕ) : Bool :=
  maskRowDiffers m 0 1 && maskRowDiffers m 0 2 && maskRowDiffers m 0 3 &&
    maskRowDiffers m 1 2 && maskRowDiffers m 1 3 && maskRowDiffers m 2 3

private def maskPermIdx : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 5, 1, 16, 1, 3, 0,
  0, 0, 0, 2, 2, 20, 2, 2, 0, 4, 0, 3, 10, 1, 3, 2, 4, 14, 8, 0, 0, 0, 2, 0, 4, 4, 5, 4, 4, 1, 3, 0,
  0, 0, 0, 18, 0, 12, 6, 21, 0, 12, 6, 0, 0, 13, 7, 0, 0, 14, 0, 19, 6, 12, 6, 22, 7, 15, 6, 1, 7,
    16, 6, 0,
  0, 0, 8, 18, 12, 12, 6, 20, 10, 12, 9, 3, 10, 12, 10, 2, 18, 14, 8, 18, 6, 12, 6, 18, 7, 14, 8,
    4, 7, 12, 6, 0
]

private def canonMasksList : List ℕ :=
  [20, 11, 19, 21, 52, 15, 23, 75, 51, 53, 31, 79, 55, 63, 95, 127]

private lemma canonMasksList_eq : canonMasksList = canonOrbits.map OrbitSpec.mask := by rfl

private def checkMaskEntry (m : ℕ) : Bool :=
  let p := perms24[maskPermIdx[m]!]!
  !distinctRows m || (p ∈ perms24 && applyPermMask p m ∈ canonMasksList)

private def checkMasksRange (lo len : ℕ) : Bool :=
  (List.range len).all fun k ↦ checkMaskEntry (lo + k)

private lemma perms24_inj_bool :
    (perms24.all fun p ↦ (List.finRange 4).all fun a ↦
      (List.finRange 4).all fun b ↦ !(permApp p a == permApp p b) || a == b) = true := by
  decide

private lemma perms24_inj : ∀ p ∈ perms24, Function.Injective (permApp p) := by
  intro p hp a b hab
  have h1 := List.all_eq_true.mp perms24_inj_bool p hp
  have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
  have h3 := List.all_eq_true.mp h2 b (List.mem_finRange b)
  simpa [hab] using h3

private lemma checkMasks_0 : checkMasksRange 0 16 = true := by decide

private lemma checkMasks_1 : checkMasksRange 16 16 = true := by decide

private lemma checkMasks_2 : checkMasksRange 32 16 = true := by decide

private lemma checkMasks_3 : checkMasksRange 48 16 = true := by decide

private lemma checkMasks_4 : checkMasksRange 64 16 = true := by decide

private lemma checkMasks_5 : checkMasksRange 80 16 = true := by decide

private lemma checkMasks_6 : checkMasksRange 96 16 = true := by decide

private lemma checkMasks_7 : checkMasksRange 112 16 = true := by decide

private lemma mask_covered_of_distinctRows {m : ℕ} (hm : m < 128) (hd : distinctRows m = true) :
    ∃ p ∈ perms24, ∃ o ∈ canonOrbits, applyPermMask p m = o.mask := by
  have hchk : checkMaskEntry m = true := by
    have hchunk (lo : ℕ) (hc : checkMasksRange lo 16 = true) (hlo : lo ≤ m) (hhi : m < lo + 16) :
        checkMaskEntry m = true := by
      have h := List.all_eq_true.mp hc (m - lo) (List.mem_range.mpr (by omega))
      simpa [checkMasksRange, show lo + (m - lo) = m by omega] using h
    by_cases h1 : m < 16
    · exact hchunk 0 checkMasks_0 (by omega) h1
    · by_cases h2 : m < 32
      · exact hchunk 16 checkMasks_1 (by omega) h2
      · by_cases h3 : m < 48
        · exact hchunk 32 checkMasks_2 (by omega) h3
        · by_cases h4 : m < 64
          · exact hchunk 48 checkMasks_3 (by omega) h4
          · by_cases h5 : m < 80
            · exact hchunk 64 checkMasks_4 (by omega) h5
            · by_cases h6 : m < 96
              · exact hchunk 80 checkMasks_5 (by omega) h6
              · by_cases h7 : m < 112
                · exact hchunk 96 checkMasks_6 (by omega) h7
                · exact hchunk 112 checkMasks_7 (by omega) hm
  simp only [checkMaskEntry, canonMasksList_eq, hd, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hp, hmem⟩ := hchk; obtain ⟨o, ho, heo⟩ := List.mem_map.mp hmem
  exact ⟨perms24[maskPermIdx[m]!]!, hp, o, ho, heo.symm⟩

/-! ### 2. Realizing verified tree families as `IsInternallyDisjointSteinerFamily` -/

private lemma pow2_eq {k : ℕ} (hk : k < 7) : pow2 k = 2 ^ k := by
  interval_cases k <;> rfl

private lemma bitAt_eq_testBit (n : ℕ) {k : ℕ} (hk : k < 7) : bitAt n k = n.testBit k := by
  simp only [bitAt, pow2_eq hk]
  induction k generalizing n with
  | zero => rw [Nat.testBit_zero]; apply Bool.eq_iff_iff.mpr; simp
  | succ k ih =>
    rw [Nat.testBit_succ, ← ih (n / 2) (by omega), pow_succ', ← Nat.div_div_eq_div_mul]

private lemma testBit_add_pow2_of_false :
    ∀ (k a r : ℕ), a.testBit k = false → (a + 2 ^ k).testBit r = (a.testBit r || decide (r = k))
  | 0, a, r, hf => by
    have ha : a % 2 = 0 := by simpa [Nat.testBit_zero] using hf
    cases r with
    | zero => simp [Nat.testBit_zero]; omega
    | succ s =>
      simp only [Nat.testBit_succ, Nat.succ_ne_zero, decide_false, Bool.or_false]
      congr 1; omega
  | k + 1, a, 0, _ => by
    simp [Nat.testBit_zero, pow_succ']
  | k + 1, a, s + 1, hf => by
    rw [Nat.testBit_succ] at hf
    simp only [Nat.testBit_succ, Nat.succ.injEq]
    have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by
      rw [pow_succ, Nat.add_mul_div_right _ _ (by decide)]
    rw [hdiv, testBit_add_pow2_of_false k (a / 2) s hf]

private lemma setBitNat_eq_lor (a : ℕ) {k : ℕ} (hk : k < 7) : setBitNat a k = a ||| 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_or, Nat.testBit_two_pow, setBitNat, bitAt_eq_testBit a hk]
  by_cases h : a.testBit k = true
  · simp only [h, ↓reduceIte]; cases hr : decide (k = r) <;> simp_all
  · have hf : a.testBit k = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, pow2_eq hk, testBit_add_pow2_of_false k a r hf]
    simp [eq_comm]

private lemma testBit_foldl_setBit (l : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ)
    (hf : ∀ x ∈ l, f x < 7) (acc k : ℕ) :
    (l.foldl (fun a c ↦ if P c then setBitNat a (f c) else a) acc).testBit k =
      (acc.testBit k || l.any (fun c ↦ P c && decide (f c = k))) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx))]
    cases P hd <;> simp [setBitNat_eq_lor _ (hf hd List.mem_cons_self), Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_assoc, eq_comm]

private lemma adj_binVec_of_isCubeEdgeNat {d u v : ℕ} (hd7 : d ≤ 7)
    (h : isCubeEdgeNat d u v = true) :
    (hypercubeGraph d).Adj (PaperLib.Nat.binVec d u) (PaperLib.Nat.binVec d v) := by
  simp only [isCubeEdgeNat, Bool.and_eq_true, beq_iff_eq, List.countP_eq_length_filter] at h
  have hlen := h.2
  obtain ⟨b, hb_eq⟩ := List.length_eq_one_iff.mp hlen
  have hb_mem : b ∈ (List.range d).filter fun b ↦ bitAt u b != bitAt v b := by rw [hb_eq]; simp
  simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hb_mem
  have hbd : b < 7 := hb_mem.1.trans_le hd7
  have hb_tb : u.testBit b ≠ v.testBit b := by
    simpa [bitAt_eq_testBit _ hbd] using hb_mem.2
  refine ⟨⟨b, hb_mem.1⟩, by simpa [PaperLib.Nat.binVec_apply] using hb_tb,
    fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hjd : (j : ℕ) < 7 := j.isLt.trans_le hd7
  have hj_mem : (j : ℕ) ∈ (List.range d).filter fun b ↦ bitAt u b != bitAt v b := by
    simp only [List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, bitAt_eq_testBit _ hjd]
    exact ⟨j.isLt, by simpa [PaperLib.Nat.binVec_apply] using hne⟩
  rw [hb_eq, List.mem_singleton] at hj_mem
  exact hj (Fin.ext hj_mem)

private lemma buildTree_of_checkTreeAux {d : ℕ} (hd7 : d ≤ 7) (es : List (ℕ × ℕ)) :
    ∀ (seen : List ℕ) (T₀ : (hypercubeGraph d).Subgraph) (E₀ : List (ℕ × ℕ)),
      checkTreeAux d seen es = true → T₀.coe.IsTree → (∀ x ∈ seen, x < 2 ^ d) →
      T₀.verts = PaperLib.Nat.binVec d '' {x | x ∈ seen} →
      T₀.edgeSet =
          (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
            {q | q ∈ E₀} →
      ∃ T : (hypercubeGraph d).Subgraph,
        T.coe.IsTree ∧
        T.verts = PaperLib.Nat.binVec d '' {x | x ∈ seen ∨ x ∈ es.map Prod.fst} ∧
        T.edgeSet =
          (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
            {q | q ∈ E₀ ∨ q ∈ es.map fun ab ↦ canonPair ab.1 ab.2} := by
  induction es with
  | nil =>
    intro seen T₀ E₀ _ hT₀ _ hverts hedges
    exact ⟨T₀, hT₀, by simpa using hverts, by simpa using hedges⟩
  | @cons hd rest ih =>
    rcases hd with ⟨c, p⟩; intro seen T₀ E₀ hchk hT₀ hseen hverts hedges
    simp only [checkTreeAux, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨hp_seen, hc_nseen⟩, hcp_edge⟩, hrest⟩ := hchk
    have hp_mem : p ∈ seen := by simpa using hp_seen
    have hc_nmem : c ∉ seen := by simpa using hc_nseen
    have hcp_lt := hcp_edge
    simp only [isCubeEdgeNat, Bool.and_eq_true, decide_eq_true_eq] at hcp_lt
    have hc_lt : c < 2 ^ d := hcp_lt.1.1
    have hdisj : Disjoint ({PaperLib.Nat.binVec d c} : Set (Fin d → Bool)) T₀.verts := by
      rw [Set.disjoint_left]; rintro _ rfl hmem; rw [hverts] at hmem
      obtain ⟨x, hx, heq⟩ := hmem
      exact hc_nmem (PaperLib.Nat.binVec_injOn d (hseen x hx) hc_lt heq ▸ hx)
    have hattach : ∀ x ∈ ({PaperLib.Nat.binVec d c} : Set (Fin d → Bool)),
        PaperLib.Nat.binVec d p ∈ T₀.verts ∧
          (hypercubeGraph d).Adj x (PaperLib.Nat.binVec d p) := by
      rintro _ rfl; exact ⟨hverts ▸ ⟨p, hp_mem, rfl⟩, adj_binVec_of_isCubeEdgeNat hd7 hcp_edge⟩
    let T₁ := attachLeaves T₀ {PaperLib.Nat.binVec d c}
      (fun _ ↦ PaperLib.Nat.binVec d p) hdisj hattach
    have hseen' : ∀ x ∈ c :: seen, x < 2 ^ d := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc_lt
      · exact hseen x hx'
    have hverts' : T₁.verts = PaperLib.Nat.binVec d '' {x | x ∈ c :: seen} := by
      rw [attachLeaves_verts, hverts]
      ext z; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        List.mem_cons]
      constructor
      · rintro (⟨x, hx, rfl⟩ | rfl)
        · exact ⟨x, Or.inr hx, rfl⟩
        · exact ⟨c, Or.inl rfl, rfl⟩
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨x, hx, rfl⟩
    have hedges' : T₁.edgeSet =
        (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
          {q | q ∈ canonPair c p :: E₀} := by
      rw [attachLeaves_edgeSet, hedges]; ext e
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq,
        Subtype.exists, Set.mem_singleton_iff, List.mem_cons]
      constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨_, rfl, rfl⟩)
        · exact ⟨q, Or.inr hq, rfl⟩
        · refine ⟨canonPair c p, Or.inl rfl, ?_⟩
          by_cases hcp : c ≤ p <;> simp [canonPair, hcp, Sym2.eq_swap]
      · rintro ⟨q, rfl | hq, rfl⟩
        · right; refine ⟨PaperLib.Nat.binVec d c, rfl, ?_⟩
          by_cases hcp : c ≤ p <;> simp [canonPair, hcp, Sym2.eq_swap]
        · exact Or.inl ⟨q, hq, rfl⟩
    obtain ⟨T, hT_tree, hT_verts, hT_edges⟩ :=
      ih (c :: seen) T₁ (canonPair c p :: E₀) hrest (isTree_attachLeaves hT₀ _ _ hdisj hattach)
        hseen' hverts' hedges'
    refine ⟨T, hT_tree, ?_, ?_⟩
    · convert hT_verts using 3; ext x; simp [or_left_comm, or_assoc]
    · convert hT_edges using 3; ext q; simp [or_comm, or_assoc]

private lemma checkTreeAux_edges_lt {d : ℕ} :
    ∀ (seen : List ℕ) (es : List (ℕ × ℕ)), checkTreeAux d seen es = true →
      (∀ x ∈ seen, x < 2 ^ d) → ∀ ab ∈ es, ab.1 < 2 ^ d ∧ ab.2 < 2 ^ d
  | _, [], _, _, _, hab => absurd hab List.not_mem_nil
  | seen, (c, p) :: tl, hc, hs, ab, hab => by
    simp only [checkTreeAux, Bool.and_eq_true, isCubeEdgeNat, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hab with rfl | hab'
    · exact hc.1.2.1
    · exact checkTreeAux_edges_lt (c :: seen) tl hc.2
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc.1.2.1.1
          · exact hs x hx')
        ab hab'

private lemma buildTree_of_checkTree {d : ℕ} (hd7 : d ≤ 7) {S : List ℕ} {r : ℕ}
    {es : List (ℕ × ℕ)} (h : checkTree d S (r, es) = true) :
    ∃ T : (hypercubeGraph d).Subgraph,
      (hypercubeGraph d).IsSteinerTree (PaperLib.Nat.binVec d '' {s | s ∈ S}) T ∧
      T.verts = PaperLib.Nat.binVec d '' {x | x ∈ treeVerts r es} ∧
      T.edgeSet =
        (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
          {q | q ∈ es.map fun ab ↦ canonPair ab.1 ab.2} ∧
      (∀ x ∈ treeVerts r es, x < 2 ^ d) ∧
      (∀ ab ∈ es, ab.1 < 2 ^ d ∧ ab.2 < 2 ^ d) := by
  simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hr_lt, haux⟩, hS⟩ := h
  let T₀ := (hypercubeGraph d).singletonSubgraph (PaperLib.Nat.binVec d r)
  have hedges₀ : T₀.edgeSet =
      (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
        {q | q ∈ ([] : List (ℕ × ℕ))} := by
    simp [T₀]
  obtain ⟨T, hT_tree, hT_verts, hT_edges⟩ :=
    buildTree_of_checkTreeAux hd7 es [r] T₀ [] haux (IsTree.coe_singletonSubgraph _ _)
      (by simpa using hr_lt) (by ext z; simp [T₀, eq_comm]) hedges₀
  have hedges_lt := checkTreeAux_edges_lt [r] es haux (by simpa using hr_lt)
  have hlt_all : ∀ x ∈ treeVerts r es, x < 2 ^ d := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hr_lt
    · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hx'; exact (hedges_lt ab hab).1
  have hverts' : T.verts = PaperLib.Nat.binVec d '' {x | x ∈ treeVerts r es} := by
    convert hT_verts using 3; ext x; simp [treeVerts]
  have hedges' : T.edgeSet =
      (fun q : ℕ × ℕ ↦ s(PaperLib.Nat.binVec d q.1, PaperLib.Nat.binVec d q.2)) ''
        {q | q ∈ es.map fun ab ↦ canonPair ab.1 ab.2} := by
    convert hT_edges using 3; ext q; simp
  refine ⟨T, ⟨hT_tree, hverts' ▸ Set.image_mono fun s hs ↦ by simpa using hS s hs⟩,
    hverts', hedges', hlt_all, hedges_lt⟩

private lemma pairwiseTreesDisjoint_get {S : List ℕ} :
    ∀ (l : List (ℕ × List (ℕ × ℕ))), pairwiseTreesDisjoint S l = true →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j →
        treesDisjoint S l[i].1 l[i].2 l[j].1 l[j].2 = true
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | (_, _) :: rest, h, 0, j + 1, _, hj, _ => by
    simp only [pairwiseTreesDisjoint, Bool.and_eq_true, List.all_eq_true] at h
    have hj' : j < rest.length := by simpa using hj
    exact h.1 (rest[j]'hj') (List.getElem_mem _)
  | (_, _) :: rest, h, i + 1, j + 1, hi, hj, hij => by
    simp only [pairwiseTreesDisjoint, Bool.and_eq_true] at h
    exact pairwiseTreesDisjoint_get rest h.2 (Nat.succ_lt_succ_iff.mp hi)
      (Nat.succ_lt_succ_iff.mp hj) (Nat.succ_lt_succ_iff.mp hij)
  | _ :: _, _, _ + 1, 0, _, _, hij => absurd hij (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, hij => absurd hij (lt_irrefl 0)

private lemma exists_family_of_checkTreeFamily {d : ℕ} (hd7 : d ≤ 7) {S : List ℕ}
    {trees : List (ℕ × List (ℕ × ℕ))} (h : checkTreeFamily d S trees = true) :
    ∃ T : Fin (d - 1) → (hypercubeGraph d).Subgraph,
      (hypercubeGraph d).IsInternallyDisjointSteinerFamily
        (PaperLib.Nat.binVec d '' {s | s ∈ S}) T := by
  simp only [checkTreeFamily, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, htrees⟩, hpair⟩ := h
  choose T_fn hT_steiner hT_verts hT_edges hT_lt hT_elt using
    fun i : Fin trees.length ↦ buildTree_of_checkTree hd7 (htrees trees[i] (List.getElem_mem _))
  let e : Fin (d - 1) ≃ Fin trees.length := finCongr hlen.symm
  refine ⟨fun i ↦ T_fn (e i), fun i ↦ hT_steiner (e i), fun i j hij ↦ ?_⟩
  have heij : e i ≠ e j := fun heq ↦ hij (e.injective heq)
  wlog hlt : (e i).val < (e j).val generalizing i j
  · have hgt : (e j).val < (e i).val :=
      lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_injective.ne heij.symm)
    have hsym := this j i hij.symm heij.symm hgt
    exact ⟨(Set.inter_comm _ _).trans hsym.1, hsym.2.symm⟩
  have hdj := pairwiseTreesDisjoint_get trees hpair (e i).isLt (e j).isLt hlt
  simp only [treesDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hdj
  refine ⟨Set.ext fun z ↦ ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hz ↦
      ⟨(hT_steiner (e i)).subset_verts hz, (hT_steiner (e j)).subset_verts hz⟩⟩, ?_⟩
  · dsimp only at hz1 hz2
    rw [hT_verts (e i)] at hz1; rw [hT_verts (e j)] at hz2
    obtain ⟨x₁, hx₁, hx₁eq⟩ := hz1; obtain ⟨x₂, hx₂, hx₂eq⟩ := hz2
    have hx12 : x₂ = x₁ := PaperLib.Nat.binVec_injOn d (hT_lt (e j) x₂ hx₂) (hT_lt (e i) x₁ hx₁)
      (hx₂eq.trans hx₁eq.symm)
    rw [hx12] at hx₂
    rcases hdj.1 x₁ hx₁ with hnot | hxS
    · exact absurd (by simpa using hx₂) (by simpa using hnot)
    · exact ⟨x₁, by simpa using hxS, hx₁eq⟩
  · rw [Set.disjoint_left]; intro ed hed1 hed2; dsimp only at hed1 hed2
    rw [hT_edges (e i)] at hed1; rw [hT_edges (e j)] at hed2
    obtain ⟨q₁, hq₁, hq₁eq⟩ := hed1; obtain ⟨q₂, hq₂, hq₂eq⟩ := hed2
    have hq_spec (k : Fin trees.length) {q : ℕ × ℕ}
        (hq : q ∈ trees[k].2.map fun ab ↦ canonPair ab.1 ab.2) :
        q.1 ≤ q.2 ∧ q.1 < 2 ^ d ∧ q.2 < 2 ^ d := by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
      obtain ⟨ha, hb⟩ := hT_elt k (a, b) hab
      by_cases hab_le : a ≤ b
      · simp [canonPair, hab_le, ha, hb]
      · simp [canonPair, hab_le, le_of_not_ge hab_le, ha, hb]
    have h1 := hq_spec (e i) hq₁; have h2 := hq_spec (e j) hq₂
    have heqe :
        s(PaperLib.Nat.binVec d q₁.1, PaperLib.Nat.binVec d q₁.2) =
          s(PaperLib.Nat.binVec d q₂.1, PaperLib.Nat.binVec d q₂.2) :=
      hq₁eq.trans hq₂eq.symm
    rw [Sym2.eq_iff] at heqe
    have hqeq : q₁ = q₂ := by
      rcases heqe with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (PaperLib.Nat.binVec_injOn d h1.2.1 h2.2.1 ha)
          (PaperLib.Nat.binVec_injOn d h1.2.2 h2.2.2 hb)
      · have h12 := PaperLib.Nat.binVec_injOn d h1.2.1 h2.2.2 ha
        have h21 := PaperLib.Nat.binVec_injOn d h1.2.2 h2.2.1 hb
        exact Prod.ext (by omega) (by omega)
    exact absurd (hqeq ▸ hq₂) (by simpa using hdj.2 q₁ hq₁)

/-! ### 3. Symmetry normalization, strong induction on `n`, and main theorems -/

private lemma bne_ne_bne_iff (a b c : Bool) : ((a != c) ≠ (b != c)) ↔ (a ≠ b) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma sigBool_bne_cancel (a b c d x : Bool) :
    sigBool (a != x) (b != x) (c != x) (d != x) = sigBool a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide

private def hypercubeBitFlip {n : ℕ} (f : Fin n → Bool) : hypercubeGraph n ≃g hypercubeGraph n where
  toFun x i := x i != f i
  invFun x i := x i != f i
  left_inv x := funext fun i ↦ by cases hx : x i <;> cases hf : f i <;> simp [hx, hf]
  right_inv x := funext fun i ↦ by cases hx : x i <;> cases hf : f i <;> simp [hx, hf]
  map_rel_iff' := fun {x y} ↦ by
    simp only [hypercubeGraph_adj_iff_existsUnique, Equiv.coe_fn_mk, bne_ne_bne_iff]

private noncomputable def snocEquiv {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) :=
  Equiv.ofBijective (Fin.lastCases i i.succAbove) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ ?_, rfl⟩
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast tb => simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                   exact absurd h.symm (Fin.succAbove_ne i tb)
    | cast ta =>
      induction b using Fin.lastCases with
      | last => simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                exact absurd h (Fin.succAbove_ne i ta)
      | cast tb => simp only [Fin.lastCases_castSucc] at h
                   exact congrArg Fin.castSucc (Fin.succAbove_right_injective h)

private lemma hammingGraphCongr_snocEquiv_snoc {m : ℕ} (i : Fin (m + 1))
    (y : Fin (m + 1) → Bool) :
    hammingGraphCongr (snocEquiv i) (Equiv.refl Bool)
      (Fin.snoc (fun t : Fin m ↦ y (i.succAbove t)) (y i)) = y := by
  have hsym : (hammingGraphCongr (snocEquiv i) (Equiv.refl Bool)).symm y =
      Fin.snoc (fun t : Fin m ↦ y (i.succAbove t)) (y i) := by
    ext k; rw [hammingGraphCongr_symm_apply]
    refine Fin.lastCases ?_ (fun t ↦ ?_) k
    · simp [snocEquiv]
    · simp [snocEquiv]
  rw [← hsym, RelIso.apply_symm_apply]

private def vecSig {n : ℕ} (v : Fin 4 → Fin n → Bool) (i : Fin n) : ℕ :=
  sigBool (v 0 i) (v 1 i) (v 2 i) (v 3 i)

private noncomputable def vecMask {n : ℕ} (v : Fin 4 → Fin n → Bool) : ℕ := by
  classical
  exact (List.range 7).foldl
    (fun acc c ↦ if decide (∃ i : Fin n, vecSig v i = c + 1) then setBitNat acc c else acc) 0

private lemma colBit_sigBool (b0 b1 b2 b3 : Bool) (r : Fin 4) :
    colBit (sigBool b0 b1 b2 b3) r =
      ((match r with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) != b0) := by
  revert b0 b1 b2 b3 r; decide

private lemma colBit_vecSig {n : ℕ} (v : Fin 4 → Fin n → Bool) (i : Fin n) (r : Fin 4) :
    colBit (vecSig v i) r = (v r i != v 0 i) := by
  have h := colBit_sigBool (v 0 i) (v 1 i) (v 2 i) (v 3 i) r
  fin_cases r <;> exact h

private lemma vecSig_le_seven {n : ℕ} (v : Fin 4 → Fin n → Bool) (i : Fin n) : vecSig v i ≤ 7 := by
  dsimp [vecSig, sigBool]
  cases v 0 i <;> cases v 1 i <;> cases v 2 i <;> cases v 3 i <;> decide

private lemma vecSig_eq_zero_iff {n : ℕ} {v : Fin 4 → Fin n → Bool} (i : Fin n) :
    vecSig v i = 0 ↔ ∀ r : Fin 4, v r i = v 0 i := by
  dsimp [vecSig, sigBool]
  constructor
  · intro h r
    fin_cases r <;> cases h0 : v 0 i <;> cases h1 : v 1 i <;> cases h2 : v 2 i <;>
      cases h3 : v 3 i <;> simp_all
  · intro h; simp [h 1, h 2, h 3]

private lemma vecMask_lt_128 {n : ℕ} (v : Fin 4 → Fin n → Bool) : vecMask v < 128 := by
  classical
  have hle : ∀ (l : List ℕ) (acc : ℕ), acc < 128 → (∀ x ∈ l, x < 7) →
      (l.foldl (fun a c ↦
        if decide (∃ i : Fin n, vecSig v i = c + 1) then setBitNat a c else a) acc) < 128 := by
    intro l; induction l with
    | nil => intro acc hacc _; exact hacc
    | cons hd tl ih =>
      intro acc hacc hl; simp only [List.foldl_cons]
      refine ih _ ?_ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      split_ifs
      · have hhd : hd < 7 := hl hd List.mem_cons_self
        rw [setBitNat_eq_lor acc hhd]
        exact Nat.or_lt_two_pow (n := 7) (by simpa using hacc)
          (Nat.pow_lt_pow_right (by decide) hhd)
      · exact hacc
  exact hle (List.range 7) 0 (by decide) (fun x hx ↦ List.mem_range.mp hx)

private lemma testBit_vecMask {n : ℕ} (v : Fin 4 → Fin n → Bool) (k : ℕ) :
    (vecMask v).testBit k = true ↔ k < 7 ∧ ∃ i : Fin n, vecSig v i = k + 1 := by
  classical
  have h := testBit_foldl_setBit (List.range 7) (fun c ↦ decide (∃ i : Fin n, vecSig v i = c + 1))
    (fun c ↦ c) (fun x hx ↦ List.mem_range.mp hx) 0 k
  dsimp only [vecMask]; rw [h]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, ⟨i, hi⟩, rfl⟩; exact ⟨hc, i, hi⟩
  · rintro ⟨hk, i, hi⟩; exact ⟨k, hk, ⟨i, hi⟩, rfl⟩

private lemma distinctRows_vecMask_of_inj {n : ℕ} {v : Fin 4 → Fin n → Bool}
    (hv : Function.Injective v) : distinctRows (vecMask v) = true := by
  have hdiff (r₁ r₂ : Fin 4) (hr : r₁ ≠ r₂) : maskRowDiffers (vecMask v) r₁ r₂ = true := by
    have hne : v r₁ ≠ v r₂ := fun h ↦ hr (hv h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v r₁ i ≠ v r₂ i := by
      by_contra! hall; exact hne (funext hall)
    have hpos : 1 ≤ vecSig v i := Nat.pos_of_ne_zero fun hz ↦ by
      have h0 := (vecSig_eq_zero_iff i).mp hz
      exact hi ((h0 r₁).trans (h0 r₂).symm)
    have hlt : vecSig v i - 1 < 7 := by have := vecSig_le_seven v i; omega
    simp only [maskRowDiffers, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    refine ⟨vecSig v i - 1, hlt, ?_, ?_⟩
    · rw [bitAt_eq_testBit _ hlt, testBit_vecMask]; exact ⟨hlt, i, by omega⟩
    · rw [Nat.sub_add_cancel hpos, colBit_vecSig, colBit_vecSig]
      cases hv1 : v r₁ i <;> cases hv2 : v r₂ i <;> cases hv0 : v 0 i <;> simp_all
  simp only [distinctRows, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hdiff 0 1 (by decide), hdiff 0 2 (by decide)⟩, hdiff 0 3 (by decide)⟩,
    hdiff 1 2 (by decide)⟩, hdiff 1 3 (by decide)⟩, hdiff 2 3 (by decide)⟩

private lemma sigBool_le_seven (b0 b1 b2 b3 : Bool) : sigBool b0 b1 b2 b3 ≤ 7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma applyPermMask_vecMask {n : ℕ} (v : Fin 4 → Fin n → Bool) {p : Perm4}
    (hp : Function.Injective (permApp p)) :
    applyPermMask p (vecMask v) = vecMask (v ∘ permApp p) := by
  have hsig : ∀ i : Fin n, vecSig (v ∘ permApp p) i = mapCol p (vecSig v i) := fun i ↦ by
    dsimp only [vecSig, Function.comp_apply, mapCol]
    rw [colBit_sigBool _ _ _ _ (permApp p 0), colBit_sigBool _ _ _ _ (permApp p 1),
      colBit_sigBool _ _ _ _ (permApp p 2), colBit_sigBool _ _ _ _ (permApp p 3)]
    have hcb (r : Fin 4) : (match permApp p r with
        | 0 => v 0 i | 1 => v 1 i | 2 => v 2 i | 3 => v 3 i) = v (permApp p r) i := by
      cases permApp p r using Fin.cases with
      | zero => rfl
      | succ k => fin_cases k <;> rfl
    rw [hcb 0, hcb 1, hcb 2, hcb 3, sigBool_bne_cancel]
  have hmap_pos : ∀ c, 1 ≤ c → c ≤ 7 → 1 ≤ mapCol p c ∧ mapCol p c ≤ 7 := fun c hc1 hc7 ↦ by
    have hle : mapCol p c ≤ 7 := sigBool_le_seven _ _ _ _
    have hne : mapCol p c ≠ 0 := fun hz ↦ by
      have hconst : ∀ r : Fin 4, colBit c (permApp p r) = colBit c (permApp p 0) := by
        intro r; dsimp [mapCol, sigBool] at hz
        fin_cases r <;> cases h0 : colBit c (permApp p 0) <;> cases h1 : colBit c (permApp p 1) <;>
          cases h2 : colBit c (permApp p 2) <;> cases h3 : colBit c (permApp p 3) <;> simp_all
      have hsurj := (Finite.injective_iff_bijective.mp hp).2
      have h0 : colBit c 0 = false := rfl
      obtain ⟨r0, hr0⟩ := hsurj 0
      have hsame : ∀ s : Fin 4, colBit c s = false := fun s ↦ by
        obtain ⟨rs, rfl⟩ := hsurj s
        exact (hconst rs).trans ((hconst r0).symm.trans (hr0 ▸ h0))
      have h1 := hsame 1; have h2 := hsame 2; have h3 := hsame 3
      simp only [colBit] at h1 h2 h3
      have hlt8 : c < 8 := by omega
      interval_cases c <;> simp_all [bitAt, pow2]
    exact ⟨Nat.pos_of_ne_zero hne, hle⟩
  apply Nat.eq_of_testBit_eq; intro k; apply Bool.eq_iff_iff.mpr
  have h1 := testBit_foldl_setBit (List.range 7) (fun c ↦ bitAt (vecMask v) c)
    (fun c ↦ mapCol p (c + 1) - 1)
    (fun c hc ↦ by
      have hcm := List.mem_range.mp hc
      have hle : mapCol p (c + 1) ≤ 7 := sigBool_le_seven _ _ _ _
      omega) 0 k
  dsimp only [applyPermMask]
  rw [h1, Nat.zero_testBit, Bool.false_or, List.any_eq_true, testBit_vecMask]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hmc, hck⟩
    rw [bitAt_eq_testBit _ hc, testBit_vecMask] at hmc
    obtain ⟨i, hi⟩ := hmc.2
    have hpos := hmap_pos (c + 1) (by omega) (by omega)
    refine ⟨by omega, i, ?_⟩
    rw [hsig, hi]; omega
  · rintro ⟨hk, i, hi⟩
    have hne : vecSig v i ≠ 0 := fun hz ↦ by
      have hcz : ∀ r : Fin 4, colBit 0 r = false := fun r ↦ by
        fin_cases r <;> decide
      have hm0 : mapCol p 0 = 0 := by simp [mapCol, hcz, sigBool]
      rw [hsig, hz, hm0] at hi; omega
    have h7 := vecSig_le_seven v i
    refine ⟨vecSig v i - 1, by omega, ?_, ?_⟩
    · rw [bitAt_eq_testBit _ (by omega : vecSig v i - 1 < 7), testBit_vecMask]
      exact ⟨by omega, i, by omega⟩
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne), ← hsig, hi]; omega

private lemma sigBool_false_inj {a₁ a₂ a₃ b₁ b₂ b₃ : Bool}
    (h : sigBool false a₁ a₂ a₃ = sigBool false b₁ b₂ b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp_all [sigBool]

private lemma localGeneralizedConnectivity_hammingGraph_eq {n : ℕ} (S : Set (Fin n → Bool)) :
    (hammingGraph (Fin n) Bool).localGeneralizedConnectivity S =
      (hypercubeGraph n).localGeneralizedConnectivity S := rfl

private lemma lift_drop_step {m : ℕ} (ih : ∀ k < m + 1, 2 ≤ k → ∀ S : Set (Fin k → Bool),
      S.ncard = 4 → k - 1 ≤ (hypercubeGraph k).localGeneralizedConnectivity S)
    {S₂ : Set (Fin (m + 1) → Bool)} (hS₂ : S₂.ncard = 4) (j : Fin (m + 1))
    (drop : (Fin (m + 1) → Bool) → (Fin m → Bool)) (hdrop_inj : Set.InjOn drop S₂)
    (liftFn : (Fin m → Bool) → (Fin (m + 1) → Bool))
    (hlift : ∀ {k : ℕ} {S : Set (Fin m → Bool)} {T : Fin k → (hypercubeGraph m).Subgraph},
      (hypercubeGraph m).IsInternallyDisjointSteinerFamily S T →
      ∃ T' : Fin (k + 1) → (hypercubeGraph (m + 1)).Subgraph,
        (hypercubeGraph (m + 1)).IsInternallyDisjointSteinerFamily (liftFn '' S) T')
    (hmatch : hammingGraphCongr (snocEquiv j) (Equiv.refl Bool) '' (liftFn '' (drop '' S₂)) = S₂) :
    m ≤ (hypercubeGraph (m + 1)).localGeneralizedConnectivity S₂ := by
  let S' : Set (Fin m → Bool) := drop '' S₂
  have hS'_card : S'.ncard = 4 := by rw [hdrop_inj.ncard_image, hS₂]
  have hm_le : 4 ≤ 2 ^ m := by
    have h := Set.ncard_le_ncard (Set.subset_univ S') (Set.toFinite _)
    rw [hS'_card, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi] at h
    simpa using h
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt; interval_cases m <;> norm_num at hm_le
  obtain ⟨T', hT'⟩ := exists_isInternallyDisjointSteinerFamily_of_le (by omega : 2 ≤ S'.ncard)
    (ih m (Nat.lt_succ_self m) hm2 S' hS'_card)
  obtain ⟨T'', hT''⟩ := hlift hT'
  let φ := hammingGraphCongr (snocEquiv j) (Equiv.refl Bool)
  have hfam := (φ.isInternallyDisjointSteinerFamily_iff (liftFn '' S') T'').mpr hT''
  rw [hmatch] at hfam
  have hle := le_localGeneralizedConnectivity (by rw [hS₂]; decide) hfam
  rw [localGeneralizedConnectivity_hammingGraph_eq] at hle
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hle

private lemma localGeneralizedConnectivity_hypercubeGraph_four (n : ℕ) (hn : 2 ≤ n) :
    ∀ S : Set (Fin n → Bool), S.ncard = 4 →
      n - 1 ≤ (hypercubeGraph n).localGeneralizedConnectivity S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    have hfinS : S.Finite := Set.toFinite S
    have hcard_fin : hfinS.toFinset.card = 4 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hS
    let eS := (Finset.equivFinOfCardEq hcard_fin).symm
    let v : Fin 4 → Fin n → Bool := fun r ↦ (eS r).val
    have hv_inj : Function.Injective v := fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)
    have hv_range : Set.range v = S := by
      ext x; constructor
      · rintro ⟨r, rfl⟩; exact (Set.Finite.mem_toFinset _).mp (eS r).property
      · intro hx; exact ⟨eS.symm ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩, by simp [v]⟩
    obtain ⟨p, hp_mem, o, ho_mem, hm_eq⟩ :=
      mask_covered_of_distinctRows (vecMask_lt_128 v) (distinctRows_vecMask_of_inj hv_inj)
    have hp_inj := perms24_inj p hp_mem
    let v₁ : Fin 4 → Fin n → Bool := v ∘ permApp p
    have hv₁_range : Set.range v₁ = S := by
      rw [← hv_range]; ext x; constructor
      · rintro ⟨r, rfl⟩; exact ⟨permApp p r, rfl⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨r', rfl⟩ := (Finite.injective_iff_bijective.mp hp_inj).2 r; exact ⟨r', rfl⟩
    let φ₀ := hypercubeBitFlip (v₁ 0)
    let v₂ : Fin 4 → Fin n → Bool := fun r ↦ φ₀ (v₁ r)
    let S₂ : Set (Fin n → Bool) := φ₀ '' S
    have hS₂_card : S₂.ncard = 4 := by rw [Set.ncard_image_of_injective _ φ₀.injective, hS]
    have hv₂_range : Set.range v₂ = S₂ := by
      ext x; simp [v₂, S₂, ← hv₁_range, Set.mem_image]
    have hv₂_zero : v₂ 0 = fun _ ↦ false := by ext i; simp [v₂, φ₀, hypercubeBitFlip]
    have hmask₂ : vecMask v₂ = o.mask := by
      have hsig2 : ∀ i : Fin n, vecSig v₂ i = vecSig v₁ i := fun i ↦ by
        dsimp only [vecSig, v₂, φ₀, hypercubeBitFlip, Equiv.coe_fn_mk]
        exact sigBool_bne_cancel (v₁ 0 i) (v₁ 1 i) (v₁ 2 i) (v₁ 3 i) (v₁ 0 i)
      have heq_mask : vecMask v₂ = vecMask v₁ := by
        apply Nat.eq_of_testBit_eq; intro k; apply Bool.eq_iff_iff.mpr
        simp only [testBit_vecMask, hsig2]
      rw [heq_mask, ← hm_eq]; exact (applyPermMask_vecMask v hp_inj).symm
    rw [← φ₀.localGeneralizedConnectivity_eq S]
    change n - 1 ≤ (hypercubeGraph n).localGeneralizedConnectivity S₂
    by_cases hconst : ∃ i : Fin n, ∀ r : Fin 4, v₂ r i = false
    · obtain ⟨i, hi⟩ := hconst
      rcases n with _ | m; · exact Fin.elim0 i
      let drop (x : Fin (m + 1) → Bool) : Fin m → Bool := fun t ↦ x (i.succAbove t)
      have hdrop_inj : Set.InjOn drop S₂ := fun x hx y hy hxy ↦ by
        rw [← hv₂_range] at hx hy; obtain ⟨rx, rfl⟩ := hx; obtain ⟨ry, rfl⟩ := hy
        ext k; rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨t, rfl⟩
        · exact (hi rx).trans (hi ry).symm
        · exact congrFun hxy t
      have hmatch : hammingGraphCongr (snocEquiv i) (Equiv.refl Bool) ''
          ((fun x ↦ Fin.snoc x false) '' (drop '' S₂)) = S₂ := by
        ext z; simp only [Set.mem_image]; constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          rw [← hv₂_range] at hx; obtain ⟨r, rfl⟩ := hx
          have h2 : Fin.snoc (drop (v₂ r)) false =
              Fin.snoc (α := fun _ ↦ Bool) (fun t ↦ v₂ r (i.succAbove t)) (v₂ r i) := by
            rw [hi r]
          rw [h2, hammingGraphCongr_snocEquiv_snoc, ← hv₂_range]; exact ⟨r, rfl⟩
        · intro hz; rw [← hv₂_range] at hz; obtain ⟨r, rfl⟩ := hz
          refine ⟨Fin.snoc (drop (v₂ r)) false,
            ⟨drop (v₂ r), ⟨v₂ r, hv₂_range ▸ ⟨r, rfl⟩, rfl⟩, rfl⟩, ?_⟩
          have h2 : Fin.snoc (drop (v₂ r)) false =
              Fin.snoc (α := fun _ ↦ Bool) (fun t ↦ v₂ r (i.succAbove t)) (v₂ r i) := by
            rw [hi r]
          rw [h2, hammingGraphCongr_snocEquiv_snoc]
      exact lift_drop_step ih hS₂_card i drop hdrop_inj _
        (fun {_ _ _} h ↦ lift_const false h) hmatch
    · by_cases hdup : ∃ i j : Fin n, i ≠ j ∧ ∀ r : Fin 4, v₂ r i = v₂ r j
      · obtain ⟨i, j, hij, heq_ij⟩ := hdup
        rcases n with _ | m; · exact Fin.elim0 i
        obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
        let drop (x : Fin (m + 1) → Bool) : Fin m → Bool := fun t ↦ x (j.succAbove t)
        have hdrop_inj : Set.InjOn drop S₂ := fun x hx y hy hxy ↦ by
          rw [← hv₂_range] at hx hy; obtain ⟨rx, rfl⟩ := hx; obtain ⟨ry, rfl⟩ := hy
          ext k; rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨t, rfl⟩
          · rw [← heq_ij rx, ← heq_ij ry, ← hi']; exact congrFun hxy i'
          · exact congrFun hxy t
        have hmatch : hammingGraphCongr (snocEquiv j) (Equiv.refl Bool) ''
            (dupLiftMap i' '' (drop '' S₂)) = S₂ := by
          ext z; simp only [Set.mem_image, dupLiftMap_def]; constructor
          · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            rw [← hv₂_range] at hx; obtain ⟨r, rfl⟩ := hx
            have he : drop (v₂ r) i' = v₂ r j := by simp [drop, hi', heq_ij r]
            rw [he, hammingGraphCongr_snocEquiv_snoc, ← hv₂_range]; exact ⟨r, rfl⟩
          · intro hz; rw [← hv₂_range] at hz; obtain ⟨r, rfl⟩ := hz
            refine ⟨Fin.snoc (drop (v₂ r)) (drop (v₂ r) i'),
              ⟨drop (v₂ r), ⟨v₂ r, hv₂_range ▸ ⟨r, rfl⟩, rfl⟩, rfl⟩, ?_⟩
            have he : drop (v₂ r) i' = v₂ r j := by simp [drop, hi', heq_ij r]
            rw [he, hammingGraphCongr_snocEquiv_snoc]
        exact lift_drop_step ih hS₂_card j drop hdrop_inj (dupLiftMap i')
          (fun {_ _ _} h ↦ lift_duplicate i' h) hmatch
      · push Not at hconst hdup
        have ho_ok := List.all_eq_true.mp canonOrbits_ok o ho_mem
        simp only [checkOrbitSpec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.all_eq_true] at ho_ok
        obtain ⟨⟨⟨⟨⟨⟨⟨_, hcols_len⟩, hcols_nodup⟩, hcols_rng⟩, hcols_mask⟩, hS0⟩, hfam_ok⟩,
          hcols_sig⟩ := ho_ok
        have hsig_inj : Function.Injective (vecSig v₂) := fun i j hij ↦ by
          by_contra hne
          obtain ⟨r, hr⟩ := hdup i j hne
          apply hr
          have hz := congrFun hv₂_zero
          have hci := colBit_vecSig v₂ i r; have hcj := colBit_vecSig v₂ j r
          rw [hz i] at hci; rw [hz j] at hcj
          have hi' : colBit (vecSig v₂ i) r = v₂ r i := by simpa using hci
          have hj' : colBit (vecSig v₂ j) r = v₂ r j := by simpa using hcj
          exact hi'.symm.trans ((congrArg (fun x ↦ colBit x r) hij).trans hj')
        have hsig_mem : ∀ i : Fin n, vecSig v₂ i ∈ o.cols := fun i ↦ by
          have hpos : 1 ≤ vecSig v₂ i := Nat.pos_of_ne_zero fun hz ↦ by
            obtain ⟨r, hr⟩ := hconst i
            exact hr (((vecSig_eq_zero_iff i).mp hz r).trans (congrFun hv₂_zero i))
          have h7 := vecSig_le_seven v₂ i
          have htb : o.mask.testBit (vecSig v₂ i - 1) = true := by
            rw [← hmask₂, testBit_vecMask]; exact ⟨by omega, i, by omega⟩
          dsimp only [colsMask] at hcols_mask
          have htb2 := testBit_foldl_setBit (List.range 7) (fun c ↦ decide (c + 1 ∈ o.cols))
            (fun c ↦ c) (fun x hx ↦ List.mem_range.mp hx) 0 (vecSig v₂ i - 1)
          rw [hcols_mask, htb] at htb2
          have htb3 : ((List.range 7).any fun c ↦
              decide (c + 1 ∈ o.cols) && decide (c = vecSig v₂ i - 1)) = true := by
            simpa using htb2.symm
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at htb3
          obtain ⟨c, _, hmem, hce⟩ := htb3; rwa [hce, Nat.sub_add_cancel hpos] at hmem
        have hcol_surj : ∀ c ∈ o.cols, ∃ i : Fin n, vecSig v₂ i = c := fun c hc ↦ by
          obtain ⟨hc1, hc7⟩ := hcols_rng c hc
          have htb : o.mask.testBit (c - 1) = true := by
            dsimp only [colsMask] at hcols_mask
            have htb2 := testBit_foldl_setBit (List.range 7) (fun c ↦ decide (c + 1 ∈ o.cols))
              (fun c ↦ c) (fun x hx ↦ List.mem_range.mp hx) 0 (c - 1)
            rw [← hcols_mask, htb2]
            simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨c - 1, by omega, by rwa [Nat.sub_add_cancel hc1], rfl⟩
          rw [← hmask₂, testBit_vecMask] at htb
          obtain ⟨_, i, hi⟩ := htb; exact ⟨i, by omega⟩
        let f : Fin n → Fin o.d := fun i ↦
          ⟨o.cols.idxOf (vecSig v₂ i),
            (List.idxOf_lt_length_iff.mpr (hsig_mem i)).trans_eq hcols_len⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun i₁ i₂ h ↦ hsig_inj ?_, fun k ↦ ?_⟩
          · have hidx : o.cols.idxOf (vecSig v₂ i₁) = o.cols.idxOf (vecSig v₂ i₂) :=
              congrArg Fin.val h
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsig_mem i₁))
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsig_mem i₂))
            rw [← h1, ← h2]; congr 1
          · obtain ⟨i, hi⟩ := hcol_surj o.cols[k.val] (List.getElem_mem _)
            refine ⟨i, Fin.ext ?_⟩
            simpa [f, hi] using hcols_nodup.idxOf_getElem k.val (by rw [hcols_len]; exact k.isLt)
        let τ : Fin n ≃ Fin o.d := Equiv.ofBijective f hf_bij
        have hτ_col : ∀ i : Fin n,
            o.cols[(τ i).val]'(by rw [hcols_len]; exact (τ i).isLt) = vecSig v₂ i :=
          fun i ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsig_mem i))
        have hn_eq_d : n = o.d := by simpa using Fintype.card_congr τ
        have hd7 : o.d ≤ 7 := by
          have hsub : o.cols.toFinset ⊆ Finset.Icc 1 7 := fun c hc ↦
            Finset.mem_Icc.mpr (hcols_rng c (List.mem_toFinset.mp hc))
          have hle := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hcols_nodup, hcols_len, Nat.card_Icc] at hle
          omega
        obtain ⟨T₀, hT₀⟩ := exists_family_of_checkTreeFamily hd7 hfam_ok
        let φ := hammingGraphCongr τ.symm (Equiv.refl Bool)
        have hS₀_img : φ '' (PaperLib.Nat.binVec o.d '' {s | s ∈ o.S}) = S₂ := by
          have hSlen : o.S.length = 4 := by
            simp only [checkTreeFamily, Bool.and_eq_true, beq_iff_eq] at hfam_ok
            exact hfam_ok.1.1.1.1.1
          have hs0_val : o.S[0]'(by omega) = 0 := by
            obtain ⟨x, xs, hS_eq⟩ : ∃ x xs, o.S = x :: xs := by
              cases hS' : o.S with
              | nil => simp [hS'] at hSlen
              | cons x xs => exact ⟨x, xs, rfl⟩
            simp only [hS_eq, List.head?_cons, Option.some.injEq] at hS0
            simp [hS_eq, hS0]
          have hv_match : ∀ r : Fin 4,
              φ (PaperLib.Nat.binVec o.d (o.S[r.val]'(by omega))) = v₂ r := by
            intro r; ext i
            simp only [φ, hammingGraphCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
            change PaperLib.Nat.binVec o.d o.S[r.val] (τ i) = v₂ r i
            have hspec := hcols_sig (τ i).val (List.mem_range.mpr (τ i).isLt)
            have hmat : o.S[1]? = some (o.S[1]'(by omega)) ∧ o.S[2]? = some (o.S[2]'(by omega)) ∧
                o.S[3]? = some (o.S[3]'(by omega)) ∧
                o.cols[(τ i).val]? =
                    some (o.cols[(τ i).val]'(by rw [hcols_len]; exact (τ i).isLt)) :=
              ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
                List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩
            rw [hmat.1, hmat.2.1, hmat.2.2.1, hmat.2.2.2] at hspec
            dsimp only at hspec
            have hτlt : (τ i).val < 7 := (τ i).isLt.trans_le hd7
            simp only [bitAt_eq_testBit _ hτlt] at hspec
            rw [hτ_col i] at hspec
            have h0v : v₂ 0 i = false := congrFun hv₂_zero i
            have hsig_v : vecSig v₂ i = sigBool false (v₂ 1 i) (v₂ 2 i) (v₂ 3 i) := by
              simp [vecSig, h0v]
            rw [hsig_v] at hspec
            obtain ⟨hb1, hb2, hb3⟩ := sigBool_false_inj (beq_iff_eq.mp hspec)
            fin_cases r
            · simp [PaperLib.Nat.binVec_apply, hs0_val, h0v]
            · simpa [PaperLib.Nat.binVec_apply] using hb1
            · simpa [PaperLib.Nat.binVec_apply] using hb2
            · simpa [PaperLib.Nat.binVec_apply] using hb3
          ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
            obtain ⟨r, hr_lt, hr⟩ := List.mem_iff_getElem.mp hs
            have : φ (PaperLib.Nat.binVec o.d s) = v₂ ⟨r, by omega⟩ := by
              simpa [← hr] using hv_match ⟨r, by omega⟩
            rw [this, ← hv₂_range]; exact ⟨⟨r, by omega⟩, rfl⟩
          · intro hz; rw [← hv₂_range] at hz; obtain ⟨r, rfl⟩ := hz
            exact ⟨PaperLib.Nat.binVec o.d (o.S[r.val]'(by omega)),
              ⟨o.S[r.val], List.getElem_mem _, rfl⟩, hv_match r⟩
        have hfam := (φ.isInternallyDisjointSteinerFamily_iff _ T₀).mpr hT₀
        rw [hS₀_img] at hfam
        have hle := le_localGeneralizedConnectivity (by rw [hS₂_card]; decide) hfam
        rw [localGeneralizedConnectivity_hammingGraph_eq] at hle
        omega

/-- **Lin--Zhang generalized 4-connectivity of $Q_n$**:
`(hypercubeGraph n).generalizedConnectivity 4 = n - 1` for every `2 ≤ n`. -/
theorem generalizedConnectivity_hypercubeGraph_four {n : ℕ} (hn : 2 ≤ n) :
    (hypercubeGraph n).generalizedConnectivity 4 = n - 1 := by
  have hcard : 4 ≤ Nat.card (Fin n → Bool) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)
  have hle : (hypercubeGraph n).generalizedConnectivity 4 ≤ n - 1 := by
    let u : Fin n → Bool := fun _ ↦ false
    let v : Fin n → Bool := Function.update u ⟨0, by omega⟩ true
    have hadj : (hypercubeGraph n).Adj u v := adj_hypercubeGraph_update u ⟨0, by omega⟩ (by decide)
    exact generalizedConnectivity_le_degree_sub_one hadj (degree_hypercubeGraph u)
      (degree_hypercubeGraph v) (by decide) hcard
  have hge : n - 1 ≤ (hypercubeGraph n).generalizedConnectivity 4 :=
    (le_generalizedConnectivity_iff hcard).mpr
      (localGeneralizedConnectivity_hypercubeGraph_four n hn)
  omega

/-- **Generalized 3-connectivity of $Q_n$**:
`(hypercubeGraph n).generalizedConnectivity 3 = n - 1` for every `3 ≤ n`. -/
theorem generalizedConnectivity_hypercubeGraph_three {n : ℕ} (hn : 3 ≤ n) :
    (hypercubeGraph n).generalizedConnectivity 3 = n - 1 := by
  have hcard : 4 ≤ Nat.card (Fin n → Bool) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact generalizedConnectivity_sub_one_eq_of_isRegularOfDegree
    (isRegularOfDegree_hypercubeGraph n) le_rfl hcard
    (generalizedConnectivity_hypercubeGraph_four (by omega))

end MinimalOrbits

/-! ### 4. Concrete generalized-connectivity witnesses -/

section Witnesses

/-- Evaluation witness: $\kappa_4(Q_2) = 1$. -/
theorem generalizedConnectivity_hypercubeGraph_two_four :
    (hypercubeGraph 2).generalizedConnectivity 4 = 1 := by
  simpa using generalizedConnectivity_hypercubeGraph_four (n := 2) (by decide)

/-- Evaluation witness: $\kappa_4(Q_3) = 2$. -/
theorem generalizedConnectivity_hypercubeGraph_three_four :
    (hypercubeGraph 3).generalizedConnectivity 4 = 2 := by
  simpa using generalizedConnectivity_hypercubeGraph_four (n := 3) (by decide)

/-- Evaluation witness: $\kappa_4(Q_4) = 3$. -/
theorem generalizedConnectivity_hypercubeGraph_four_four :
    (hypercubeGraph 4).generalizedConnectivity 4 = 3 := by
  simpa using generalizedConnectivity_hypercubeGraph_four (n := 4) (by decide)

/-- Evaluation witness: $\kappa_3(Q_3) = 2$. -/
theorem generalizedConnectivity_hypercubeGraph_three_three :
    (hypercubeGraph 3).generalizedConnectivity 3 = 2 := by
  simpa using generalizedConnectivity_hypercubeGraph_three (n := 3) (by decide)

end Witnesses

end SimpleGraph
