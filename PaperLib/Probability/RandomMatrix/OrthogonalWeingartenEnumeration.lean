/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.OrthogonalWeingartenJoin

/-!
# Constructive Enumeration of Pairings and Computable Join Evaluation

Constructive enumeration (under standard Lean axioms) of perfect matchings
`TauCeti.PerfectMatching (Fin (2 * q))` and an exact union-find evaluator for
`Matrix.pairingJoinType`:

1. **Fast inductive pairing enumeration**: `PaperLib.Matrix.allPairingLists` recursively
   constructs the `(2 * q - 1)‼` canonical pair-lists on `{0, ..., 2 * q - 1}`, mapped bijectively
   (`PaperLib.Matrix.pairListToPairing_bijective`) to `TauCeti.PerfectMatching (Fin (2 * q))`,
   yielding the computable sum identity `PaperLib.Matrix.sum_perfectMatching_eq_allPairingLists`.
2. **Computable union-find join evaluator**: `PaperLib.Matrix.fastJoinHalfSizes` computes the
   multiset of half-block sizes of a join of two canonical pair-lists, proved exact via
   `PaperLib.Matrix.fastJoinHalfSizes_eq_parts` and `PaperLib.Matrix.fastJoinHalfSizes_length`.

## Main definitions

* `PaperLib.Matrix.allPairingLists`: inductive enumeration of the `(2 * q - 1)‼` canonical
  pair-lists on `{0, ..., 2 * q - 1}`.
* `PaperLib.Matrix.pairListToPerm`: fold of transpositions mapping a pair-list to a permutation on
  `Fin (2 * q)`.
* `PaperLib.Matrix.pairListToPairing`: bijection sending each canonical pair-list in
  `allPairingLists q` to a `TauCeti.PerfectMatching (Fin (2 * q))`.
* `PaperLib.Matrix.fastJoinHalfSizes`: union-find list evaluator for the half-block sizes of the
  join of two canonical pair-lists.

## Main results

* `PaperLib.Matrix.allPairingLists_length`, `PaperLib.Matrix.allPairingLists_nodup`,
  `PaperLib.Matrix.allPairingLists_mem_lt`: length `(2 * q - 1)‼`, duplicate-freeness, and index
  bounds for `allPairingLists q`.
* `PaperLib.Matrix.isPerfectMatching_pairListToPerm`,
  `PaperLib.Matrix.pairListToPerm_apply_eq_iff`: every enumerated pair-list induces a fixed-point-
  free involution whose arcs are precisely the pairs in the list.
* `PaperLib.Matrix.pairListToPairing_injective`, `PaperLib.Matrix.pairListToPairing_bijective`,
  `PaperLib.Matrix.sum_perfectMatching_eq_allPairingLists`: bijectivity onto
  `TauCeti.PerfectMatching (Fin (2 * q))` and exact sum reindexing over `allPairingLists q`.
* `PaperLib.Matrix.fastJoinHalfSizes_eq_parts`, `PaperLib.Matrix.fastJoinHalfSizes_length`:
  exact agreement of `fastJoinHalfSizes` with `Matrix.pairingJoinType` and
  `Matrix.pairingLoopCount`.

## References

* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Communications in Mathematical Physics **264** (2006), 773–795,
  doi:10.1007/s00220-006-1554-3.
* B. Collins and S. Matsumoto, *On some properties of orthogonal Weingarten functions*, Journal of
  Mathematical Physics **50** (2009), 113516, doi:10.1063/1.3251304.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Springer (2017),
  doi:10.1007/978-1-4939-6942-5.
* A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, Cambridge
  University Press (2006), doi:10.1017/cbo9780511735127.
* François Bavaud, *Exact first moments of the RV coefficient by invariant orthogonal
  integration*, arXiv:2210.00639 (2022) (source licensed under CC BY 4.0).

## Tags

orthogonal Weingarten, perfect matching, pairing enumeration, union-find, random matrix
-/

public section

open Matrix
open scoped Nat BigOperators

namespace PaperLib.Matrix

/-! ### 1. Inductive Enumeration of Pairings -/

private def shiftSkip (k i : ℕ) : ℕ :=
  if i + 1 < k then i + 1 else i + 2

private lemma shiftSkip_injective (k : ℕ) : Function.Injective (shiftSkip k) := by
  intro a b hab
  simp only [shiftSkip] at hab
  split_ifs at hab <;> omega

private lemma shiftSkip_ne_zero (k i : ℕ) : shiftSkip k i ≠ 0 := by
  simp only [shiftSkip]
  split_ifs <;> omega

private lemma shiftSkip_ne_self (k i : ℕ) : shiftSkip k i ≠ k := by
  simp only [shiftSkip]
  split_ifs <;> omega

private lemma shiftSkip_lt {k q i : ℕ} (hi : i < 2 * q) : shiftSkip k i < 2 * (q + 1) := by
  simp only [shiftSkip]
  split_ifs <;> omega

private lemma exists_shiftSkip_eq {k q y : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 * (q + 1))
    (hy : y < 2 * (q + 1)) (hy0 : y ≠ 0) (hyk : y ≠ k) :
    ∃ x : Fin (2 * q), shiftSkip k x.val = y := by
  rcases lt_or_gt_of_ne hyk with hlt | hgt
  · exact ⟨⟨y - 1, by omega⟩, by simp only [shiftSkip]; split_ifs <;> omega⟩
  · exact ⟨⟨y - 2, by omega⟩, by simp only [shiftSkip]; split_ifs <;> omega⟩

private def shiftPair (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (shiftSkip k p.1, shiftSkip k p.2)

private lemma shiftPair_injective (k : ℕ) : Function.Injective (shiftPair k) := by
  intro p₁ p₂ hp
  simp only [shiftPair, Prod.mk.injEq] at hp
  exact Prod.ext (shiftSkip_injective k hp.1) (shiftSkip_injective k hp.2)

private lemma not_mem_map_shiftPair_of_eq {k a b : ℕ} {L : List (ℕ × ℕ)}
    (h : a = 0 ∨ a = k ∨ b = 0 ∨ b = k) :
    (a, b) ∉ L.map (shiftPair k) := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨p, _, hp⟩ := hmem
  rcases h with rfl | h | rfl | h
  · exact shiftSkip_ne_zero k p.1 (congrArg Prod.fst hp)
  · exact shiftSkip_ne_self k p.1 ((congrArg Prod.fst hp).trans h)
  · exact shiftSkip_ne_zero k p.2 (congrArg Prod.snd hp)
  · exact shiftSkip_ne_self k p.2 ((congrArg Prod.snd hp).trans h)

private lemma mem_map_shiftPair_iff {k a b : ℕ} {L : List (ℕ × ℕ)} :
    (shiftSkip k a, shiftSkip k b) ∈ L.map (shiftPair k) ↔ (a, b) ∈ L := by
  change shiftPair k (a, b) ∈ L.map (shiftPair k) ↔ (a, b) ∈ L
  exact List.mem_map_of_injective (shiftPair_injective k)

/-- Computable inductive enumeration of the `(2 * q - 1)‼` canonical pair-lists on
`{0, ..., 2 * q - 1}`: for `q = 0` returns `[[]]`, and for `q + 1` pairs `0` with each
`k ∈ {1, ..., 2 * q + 1}` while shifting the recursive `q`-pairings onto the remaining
`2 * q` indices. -/
@[expose] def allPairingLists : (q : ℕ) → List (List (ℕ × ℕ))
  | 0 => [[]]
  | q + 1 =>
    (List.range (2 * q + 1)).flatMap fun j ↦
      let k := j + 1
      let shift := fun i : ℕ ↦ if i + 1 < k then i + 1 else i + 2
      (allPairingLists q).map fun L ↦ (0, k) :: L.map fun p ↦ (shift p.1, shift p.2)

/-- At `q = 0`, `PaperLib.Matrix.allPairingLists 0` is the singleton `[[]]`. -/
@[simp, grind =]
theorem allPairingLists_zero : allPairingLists 0 = [[]] := rfl

/-- Recursive step of `PaperLib.Matrix.allPairingLists` at `q + 1`. -/
theorem allPairingLists_succ (q : ℕ) :
    allPairingLists (q + 1) =
      (List.range (2 * q + 1)).flatMap fun j ↦
        (allPairingLists q).map fun L ↦
          (0, j + 1) :: L.map fun p ↦
            (if p.1 + 1 < j + 1 then p.1 + 1 else p.1 + 2,
             if p.2 + 1 < j + 1 then p.2 + 1 else p.2 + 2) := rfl

private lemma allPairingLists_succ_eq (q : ℕ) :
    allPairingLists (q + 1) =
      (List.range (2 * q + 1)).flatMap fun j ↦
        (allPairingLists q).map fun L ↦ (0, j + 1) :: L.map (shiftPair (j + 1)) := rfl

private lemma mem_allPairingLists_succ_iff {q : ℕ} {L : List (ℕ × ℕ)} :
    L ∈ allPairingLists (q + 1) ↔
      ∃ j < 2 * q + 1, ∃ L' ∈ allPairingLists q,
        L = (0, j + 1) :: L'.map (shiftPair (j + 1)) := by
  simp only [allPairingLists_succ_eq, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, L', hL', rfl⟩
    exact ⟨j, hj, L', hL', rfl⟩
  · rintro ⟨j, hj, L', hL', rfl⟩
    exact ⟨j, hj, L', hL', rfl⟩

/-- `PaperLib.Matrix.allPairingLists q` has length `(2 * q - 1)‼`. -/
theorem allPairingLists_length (q : ℕ) : (allPairingLists q).length = (2 * q - 1)‼ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [allPairingLists_succ_eq, List.length_flatMap]
    simp_rw [List.length_map, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
    cases q with
    | zero => decide
    | succ m =>
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]

/-- `PaperLib.Matrix.allPairingLists q` contains no duplicate pair-lists. -/
theorem allPairingLists_nodup (q : ℕ) : (allPairingLists q).Nodup := by
  induction q with
  | zero => exact List.nodup_singleton []
  | succ q ih =>
    rw [allPairingLists_succ_eq, List.nodup_flatMap]
    refine ⟨fun j _ ↦ ih.map fun L₁ L₂ hL ↦ ?_,
      List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne L h₁ h₂ ↦ ?_⟩
    · simp only [List.cons.injEq, true_and] at hL
      exact List.map_injective_iff.mpr (shiftPair_injective (j + 1)) hL
    · rw [List.mem_map] at h₁ h₂
      obtain ⟨_, _, rfl⟩ := h₁
      obtain ⟨_, _, hL⟩ := h₂
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at hL
      exact hne (by omega)

/-- Every pair `(a, b)` in a list `L ∈ PaperLib.Matrix.allPairingLists q` satisfies
`a < 2 * q` and `b < 2 * q`. -/
theorem allPairingLists_mem_lt {q : ℕ} {L : List (ℕ × ℕ)} (hL : L ∈ allPairingLists q) :
    ∀ p ∈ L, p.1 < 2 * q ∧ p.2 < 2 * q := by
  induction q generalizing L with
  | zero =>
    rw [allPairingLists_zero, List.mem_singleton] at hL
    subst hL
    simp
  | succ q ih =>
    obtain ⟨j, hj, L', hL', rfl⟩ := mem_allPairingLists_succ_iff.mp hL
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨by omega, by omega⟩
    · rw [List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      obtain ⟨h1, h2⟩ := ih hL' p' hp'
      exact ⟨shiftSkip_lt h1, shiftSkip_lt h2⟩

private def swapNat (n : ℕ) (p : ℕ × ℕ) : Equiv.Perm (Fin n) :=
  if h : p.1 < n ∧ p.2 < n then Equiv.swap ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else (1 : Equiv.Perm (Fin n))

/-- Computable map turning a pair-list `L` into a permutation on `Fin (2 * q)` by folding
transpositions. -/
@[expose] def pairListToPerm (q : ℕ) (L : List (ℕ × ℕ)) : Equiv.Perm (Fin (2 * q)) :=
  L.foldr (fun p (π : Equiv.Perm (Fin (2 * q))) ↦
    (if h : p.1 < 2 * q ∧ p.2 < 2 * q then Equiv.swap ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
     else (1 : Equiv.Perm (Fin (2 * q)))) * π)
    (1 : Equiv.Perm (Fin (2 * q)))

/-- Unfolding lemma for `PaperLib.Matrix.pairListToPerm`. -/
theorem pairListToPerm_def (q : ℕ) (L : List (ℕ × ℕ)) :
    pairListToPerm q L = L.foldr (fun p (π : Equiv.Perm (Fin (2 * q))) ↦
      (if h : p.1 < 2 * q ∧ p.2 < 2 * q then Equiv.swap ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
       else (1 : Equiv.Perm (Fin (2 * q)))) * π)
      (1 : Equiv.Perm (Fin (2 * q))) := rfl

/-- The empty pair-list maps to the identity permutation. -/
@[simp, grind =]
theorem pairListToPerm_nil (q : ℕ) : pairListToPerm q [] = 1 := rfl

private lemma pairListToPerm_cons (q : ℕ) (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    pairListToPerm q (p :: L) = swapNat (2 * q) p * pairListToPerm q L := rfl

private def shiftFin (q k : ℕ) (x : Fin (2 * q)) : Fin (2 * (q + 1)) :=
  ⟨shiftSkip k x.val, shiftSkip_lt x.isLt⟩

private lemma shiftFin_injective (q k : ℕ) : Function.Injective (shiftFin q k) :=
  fun _ _ hxy ↦ Fin.ext (shiftSkip_injective k (congrArg Fin.val hxy))

private lemma swap_comp_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u v y : α) :
    Equiv.swap (f u) (f v) (f y) = f (Equiv.swap u v y) := by
  by_cases hyu : y = u
  · subst hyu; simp
  · by_cases hyv : y = v
    · subst hyv; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (hf.ne hyu) (hf.ne hyv),
        Equiv.swap_apply_of_ne_of_ne hyu hyv]

private lemma pairListToPerm_map_shiftPair {q k : ℕ} (hk : k < 2 * (q + 1))
    (M : List (ℕ × ℕ)) (hM : ∀ p ∈ M, p.1 < 2 * q ∧ p.2 < 2 * q) :
    (pairListToPerm (q + 1) (M.map (shiftPair k))) 0 = 0 ∧
      (pairListToPerm (q + 1) (M.map (shiftPair k))) ⟨k, hk⟩ = ⟨k, hk⟩ ∧
      ∀ x : Fin (2 * q),
        (pairListToPerm (q + 1) (M.map (shiftPair k))) (shiftFin q k x) =
          shiftFin q k (pairListToPerm q M x) := by
  induction M with
  | nil => simp [pairListToPerm_nil]
  | cons p M ih =>
    obtain ⟨hp1, hp2⟩ := hM p List.mem_cons_self
    obtain ⟨ih0, ihk, ihx⟩ := ih fun p' hp' ↦ hM p' (List.mem_cons_of_mem p hp')
    have hswap : swapNat (2 * (q + 1)) (shiftPair k p) =
        Equiv.swap (shiftFin q k ⟨p.1, hp1⟩) (shiftFin q k ⟨p.2, hp2⟩) := by
      simp [swapNat, shiftPair, shiftFin, shiftSkip_lt hp1, shiftSkip_lt hp2]
    have hswap0 : swapNat (2 * q) p = Equiv.swap ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ := by
      simp [swapNat, hp1, hp2]
    rw [List.map_cons, pairListToPerm_cons, pairListToPerm_cons, hswap, hswap0]
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply, ih0, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ shiftSkip_ne_zero k _ (congrArg Fin.val h).symm)
        (fun h ↦ shiftSkip_ne_zero k _ (congrArg Fin.val h).symm)]
    · rw [Equiv.Perm.mul_apply, ihk, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ shiftSkip_ne_self k _ (congrArg Fin.val h).symm)
        (fun h ↦ shiftSkip_ne_self k _ (congrArg Fin.val h).symm)]
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihx x]
      exact swap_comp_injective (shiftFin_injective q k) ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ _

private lemma pairListToPerm_cons_map_shiftPair {q k : ℕ} (hk : k < 2 * (q + 1))
    {L' : List (ℕ × ℕ)} (hL' : L' ∈ allPairingLists q) :
    let L := (0, k) :: L'.map (shiftPair k)
    (pairListToPerm (q + 1) L) 0 = ⟨k, hk⟩ ∧
      (pairListToPerm (q + 1) L) ⟨k, hk⟩ = 0 ∧
      ∀ x : Fin (2 * q),
        (pairListToPerm (q + 1) L) (shiftFin q k x) =
          shiftFin q k (pairListToPerm q L' x) := by
  intro L
  obtain ⟨h0, hk', hx⟩ := pairListToPerm_map_shiftPair hk L' (allPairingLists_mem_lt hL')
  have hswap : swapNat (2 * (q + 1)) (0, k) = Equiv.swap 0 ⟨k, hk⟩ := by
    have h0lt : 0 < 2 * (q + 1) := by omega
    simp only [swapNat, h0lt, hk, and_self, ↓reduceDIte]
    rfl
  rw [show L = (0, k) :: L'.map (shiftPair k) from rfl, pairListToPerm_cons, hswap]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, hk', Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, hx x, Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ shiftSkip_ne_zero k _ (congrArg Fin.val h))
      (fun h ↦ shiftSkip_ne_self k _ (congrArg Fin.val h))]

/-- Every pair-list in `PaperLib.Matrix.allPairingLists q` induces a perfect matching of
`Fin (2 * q)`. -/
theorem isPerfectMatching_pairListToPerm (q : ℕ) {L : List (ℕ × ℕ)}
    (hL : L ∈ allPairingLists q) :
    TauCeti.IsPerfectMatching (pairListToPerm q L) := by
  induction q generalizing L with
  | zero =>
    rw [TauCeti.isPerfectMatching_iff]
    exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ q ih =>
    obtain ⟨j, hj, L', hL', rfl⟩ := mem_allPairingLists_succ_iff.mp hL
    have hk1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hk : j + 1 < 2 * (q + 1) := by omega
    obtain ⟨h0, hk', hx⟩ := pairListToPerm_cons_map_shiftPair hk hL'
    have ih' := ih hL'
    rw [TauCeti.isPerfectMatching_iff]
    refine ⟨fun y ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hy0 : y = 0
      · subst hy0; rw [h0, hk']
      · by_cases hyk : y = ⟨j + 1, hk⟩
        · subst hyk; rw [hk', h0]
        · obtain ⟨x, hxval⟩ := exists_shiftSkip_eq hk1 hk y.isLt
            (fun h ↦ hy0 (Fin.ext h)) (fun h ↦ hyk (Fin.ext h))
          rw [show y = shiftFin q (j + 1) x from Fin.ext hxval.symm, hx x,
            hx (pairListToPerm q L' x), ih'.apply_apply x]
    · by_cases hy0 : y = 0
      · subst hy0; rw [h0] at hy; exact Nat.succ_ne_zero j (congrArg Fin.val hy)
      · by_cases hyk : y = ⟨j + 1, hk⟩
        · subst hyk; rw [hk'] at hy; exact (Nat.succ_ne_zero j).symm (congrArg Fin.val hy)
        · obtain ⟨x, hxval⟩ := exists_shiftSkip_eq hk1 hk y.isLt
            (fun h ↦ hy0 (Fin.ext h)) (fun h ↦ hyk (Fin.ext h))
          rw [show y = shiftFin q (j + 1) x from Fin.ext hxval.symm, hx x] at hy
          exact ih'.apply_ne x (shiftFin_injective q (j + 1) hy)

/-- Map sending each canonical pair-list in `PaperLib.Matrix.allPairingLists q` to its
`TauCeti.PerfectMatching`. -/
@[expose] def pairListToPairing (q : ℕ) (L : {L // L ∈ allPairingLists q}) :
    TauCeti.PerfectMatching (Fin (2 * q)) :=
  ⟨pairListToPerm q L.val, isPerfectMatching_pairListToPerm q L.property⟩

/-- Unfolding lemma for `PaperLib.Matrix.pairListToPairing`. -/
theorem pairListToPairing_def (q : ℕ) (L : {L // L ∈ allPairingLists q}) :
    pairListToPairing q L =
        ⟨pairListToPerm q L.val, isPerfectMatching_pairListToPerm q L.property⟩ := rfl

/-- Underlying permutation of `PaperLib.Matrix.pairListToPairing q L`. -/
@[simp, grind =]
theorem pairListToPairing_coe (q : ℕ) (L : {L // L ∈ allPairingLists q}) :
    (pairListToPairing q L).val = pairListToPerm q L.val := rfl

private lemma pairListToPerm_injOn_allPairingLists (q : ℕ) :
    ∀ {L₁ L₂ : List (ℕ × ℕ)}, L₁ ∈ allPairingLists q → L₂ ∈ allPairingLists q →
      pairListToPerm q L₁ = pairListToPerm q L₂ → L₁ = L₂ := by
  induction q with
  | zero =>
    intro L₁ L₂ h₁ h₂ _
    rw [allPairingLists_zero, List.mem_singleton] at h₁ h₂
    exact h₁.trans h₂.symm
  | succ q ih =>
    intro L₁ L₂ h₁ h₂ heq
    obtain ⟨j₁, hj₁, L₁', hL₁', rfl⟩ := mem_allPairingLists_succ_iff.mp h₁
    obtain ⟨j₂, hj₂, L₂', hL₂', rfl⟩ := mem_allPairingLists_succ_iff.mp h₂
    have hk₁ : j₁ + 1 < 2 * (q + 1) := by omega
    have hk₂ : j₂ + 1 < 2 * (q + 1) := by omega
    obtain ⟨h0₁, _, hx₁⟩ := pairListToPerm_cons_map_shiftPair hk₁ hL₁'
    obtain ⟨h0₂, _, hx₂⟩ := pairListToPerm_cons_map_shiftPair hk₂ hL₂'
    have hj_eq : j₁ = j₂ := Nat.succ.inj (by
      have hval := congrArg (fun π : Equiv.Perm (Fin (2 * (q + 1))) ↦ (π 0).val) heq
      rwa [h0₁, h0₂] at hval)
    subst hj_eq
    rw [ih hL₁' hL₂' (Equiv.ext fun x ↦ Fin.ext (shiftSkip_injective (j₁ + 1) (by
      have hval := congrArg
        (fun π : Equiv.Perm (Fin (2 * (q + 1))) ↦ (π (shiftFin q (j₁ + 1) x)).val) heq
      rwa [hx₁ x, hx₂ x] at hval)))]

/-- `PaperLib.Matrix.pairListToPairing q` is injective. -/
theorem pairListToPairing_injective (q : ℕ) : Function.Injective (pairListToPairing q) :=
  fun L₁ L₂ h ↦
    Subtype.ext (pairListToPerm_injOn_allPairingLists q L₁.property L₂.property
        (congrArg Subtype.val h))

/-- `PaperLib.Matrix.pairListToPairing q` is a bijection from `{L // L ∈ allPairingLists q}` onto
`TauCeti.PerfectMatching (Fin (2 * q))`. -/
theorem pairListToPairing_bijective (q : ℕ) : Function.Bijective (pairListToPairing q) := by
  refine (Fintype.bijective_iff_injective_and_card (pairListToPairing q)).mpr
    ⟨pairListToPairing_injective q, ?_⟩
  rw [TauCeti.card_perfectMatching (Fin (2 * q)) (Fintype.card_fin (2 * q)),
    ← Finset.card_univ, show (Finset.univ : Finset {L // L ∈ allPairingLists q}) =
      (allPairingLists q).attach.toFinset from by ext L; simp,
    List.toFinset_card_of_nodup (List.nodup_attach.mpr (allPairingLists_nodup q)),
    List.length_attach, allPairingLists_length q]

/-- For `L ∈ PaperLib.Matrix.allPairingLists q`, `(PaperLib.Matrix.pairListToPerm q L) u = v` iff
`(u, v)` or `(v, u)` lies in `L`. -/
theorem pairListToPerm_apply_eq_iff (q : ℕ) :
    ∀ {L : List (ℕ × ℕ)}, L ∈ allPairingLists q →
      ∀ u v : Fin (2 * q),
        (pairListToPerm q L) u = v ↔ (u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L := by
  induction q with
  | zero => intro L _ u; exact Fin.elim0 u
  | succ q ih =>
    intro L hL u v
    obtain ⟨j, hj, L', hL', rfl⟩ := mem_allPairingLists_succ_iff.mp hL
    have hk1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hk : j + 1 < 2 * (q + 1) := by omega
    obtain ⟨h0, hk', hx⟩ := pairListToPerm_cons_map_shiftPair hk hL'
    have h0f : ∀ y, (0, y) ∉ L'.map (shiftPair (j + 1)) :=
      fun _ ↦ not_mem_map_shiftPair_of_eq (Or.inl rfl)
    have h0s : ∀ x, (x, 0) ∉ L'.map (shiftPair (j + 1)) :=
      fun _ ↦ not_mem_map_shiftPair_of_eq (Or.inr (Or.inr (Or.inl rfl)))
    have hkf : ∀ y, (j + 1, y) ∉ L'.map (shiftPair (j + 1)) :=
      fun _ ↦ not_mem_map_shiftPair_of_eq (Or.inr (Or.inl rfl))
    have hks : ∀ x, (x, j + 1) ∉ L'.map (shiftPair (j + 1)) :=
      fun _ ↦ not_mem_map_shiftPair_of_eq (Or.inr (Or.inr (Or.inr rfl)))
    by_cases hu0 : u = 0
    · subst hu0
      rw [h0]
      simp only [List.mem_cons, Prod.mk.injEq, Fin.val_zero, true_and, h0f, h0s, or_false]
      exact ⟨fun h ↦ Or.inl (congrArg Fin.val h).symm,
        fun h ↦ h.elim (fun h' ↦ Fin.ext h'.symm) (fun h' ↦ absurd h'.1 (by omega))⟩
    · by_cases huk : u = ⟨j + 1, hk⟩
      · subst huk
        rw [hk']
        simp only [List.mem_cons, Prod.mk.injEq, hkf, hks, or_false, and_true]
        exact ⟨fun h ↦ Or.inr (congrArg Fin.val h).symm,
          fun h ↦ h.elim (fun h' ↦ absurd h'.1 (by omega)) (fun h' ↦ Fin.ext h'.symm)⟩
      · obtain ⟨x, hxval⟩ := exists_shiftSkip_eq hk1 hk u.isLt
          (fun h ↦ hu0 (Fin.ext h)) (fun h ↦ huk (Fin.ext h))
        rw [show u = shiftFin q (j + 1) x from Fin.ext hxval.symm, hx x]
        by_cases hv0 : v = 0
        · subst hv0
          refine ⟨fun h ↦ absurd h (fun h' ↦
              shiftSkip_ne_zero (j + 1) _ (congrArg Fin.val h')), fun h ↦ ?_⟩
          simp only [List.mem_cons, Prod.mk.injEq, Fin.val_zero, h0f, h0s, or_false] at h
          exact h.elim (fun h' ↦ False.elim (shiftSkip_ne_zero (j + 1) x.val h'.1))
            (fun h' ↦ False.elim (shiftSkip_ne_self (j + 1) x.val h'.2))
        · by_cases hvk : v = ⟨j + 1, hk⟩
          · subst hvk
            refine ⟨fun h ↦ absurd h (fun h' ↦
                shiftSkip_ne_self (j + 1) _ (congrArg Fin.val h')), fun h ↦ ?_⟩
            simp only [List.mem_cons, Prod.mk.injEq, hkf, hks, or_false] at h
            exact h.elim (fun h' ↦ False.elim (shiftSkip_ne_zero (j + 1) x.val h'.1))
              (fun h' ↦ False.elim (shiftSkip_ne_self (j + 1) x.val h'.2))
          · obtain ⟨y, hyval⟩ := exists_shiftSkip_eq hk1 hk v.isLt
              (fun h ↦ hv0 (Fin.ext h)) (fun h ↦ hvk (Fin.ext h))
            rw [show v = shiftFin q (j + 1) y from Fin.ext hyval.symm,
              (shiftFin_injective q (j + 1)).eq_iff]
            have hne0x : shiftSkip (j + 1) x.val ≠ 0 := shiftSkip_ne_zero (j + 1) x.val
            have hne0y : shiftSkip (j + 1) y.val ≠ 0 := shiftSkip_ne_zero (j + 1) y.val
            simp only [shiftFin, List.mem_cons, Prod.mk.injEq, hne0x, hne0y, false_and, false_or,
              mem_map_shiftPair_iff]
            exact ih hL' x y

/-- Sum over all perfect matchings of `Fin (2 * q)` expressed as a list sum over
`PaperLib.Matrix.allPairingLists q`. -/
theorem sum_perfectMatching_eq_allPairingLists {M : Type*} [AddCommMonoid M] (q : ℕ)
    (f : TauCeti.PerfectMatching (Fin (2 * q)) → M) :
    ∑ σ : TauCeti.PerfectMatching (Fin (2 * q)), f σ =
      ((allPairingLists q).attach.map (fun L ↦ f (pairListToPairing q L))).sum := by
  rw [← Fintype.sum_bijective (pairListToPairing q) (pairListToPairing_bijective q) _ _
    fun _ ↦ rfl, show (Finset.univ : Finset {L // L ∈ allPairingLists q}) =
      (allPairingLists q).attach.toFinset from by ext L; simp,
    List.sum_toFinset _ (List.nodup_attach.mpr (allPairingLists_nodup q))]

/-! ### 2. Computable Union-Find Join Evaluator -/

private def joinStep (comp : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let ra := comp.getD e.1 e.1
  let rb := comp.getD e.2 e.2
  if ra = rb then comp else comp.map fun c ↦ if c = rb then ra else c

/-- Fast computable evaluator for the half-block-sizes of the join of two pair-lists `L₁, L₂` on
`{0, ..., 2 * q - 1}` using `List.foldl` union-find over `List.range (2 * q)`. -/
@[expose] def fastJoinHalfSizes (q : ℕ) (L₁ L₂ : List (ℕ × ℕ)) : List ℕ :=
  let comp := (L₁ ++ L₂).foldl (fun comp e ↦
    let ra := comp.getD e.1 e.1; let rb := comp.getD e.2 e.2
    if ra = rb then comp else comp.map fun c ↦ if c = rb then ra else c) (List.range (2 * q))
  comp.dedup.map fun r ↦ comp.count r / 2

/-- Unfolding lemma for `PaperLib.Matrix.fastJoinHalfSizes`. -/
theorem fastJoinHalfSizes_def (q : ℕ) (L₁ L₂ : List (ℕ × ℕ)) :
    fastJoinHalfSizes q L₁ L₂ =
      let comp := (L₁ ++ L₂).foldl (fun comp e ↦
        let ra := comp.getD e.1 e.1; let rb := comp.getD e.2 e.2
        if ra = rb then comp else comp.map fun c ↦ if c = rb then ra else c) (List.range (2 * q))
      comp.dedup.map fun r ↦ comp.count r / 2 := rfl

private lemma joinStep_length (comp : List ℕ) (e : ℕ × ℕ) :
    (joinStep comp e).length = comp.length := by
  simp only [joinStep]
  split_ifs <;> simp

private lemma foldl_joinStep_length (n : ℕ) (edges : List (ℕ × ℕ)) :
    (edges.foldl joinStep (List.range n)).length = n := by
  induction edges using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    rw [List.foldl_append]
    exact (joinStep_length _ e).trans ih

private lemma joinStep_getElem (comp : List ℕ) (e : ℕ × ℕ)
    (ha : e.1 < comp.length) (hb : e.2 < comp.length) (i : ℕ) (hi : i < comp.length) :
    (joinStep comp e)[i]'(by rw [joinStep_length]; exact hi) =
      if comp[i] = comp[e.2] then comp[e.1] else comp[i] := by
  have h1 : comp.getD e.1 e.1 = comp[e.1] := by simp [List.getD_eq_getElem?_getD, ha]
  have h2 : comp.getD e.2 e.2 = comp[e.2] := by simp [List.getD_eq_getElem?_getD, hb]
  by_cases hab : comp[e.1] = comp[e.2]
  · simp only [joinStep, h1, h2, hab, ↓reduceIte]; split_ifs <;> omega
  · simp only [joinStep, h1, h2, hab, ↓reduceIte, List.getElem_map]

private lemma foldl_joinStep_append_getElem (n : ℕ) (l : List (ℕ × ℕ)) (e : ℕ × ℕ)
    (ha : e.1 < n) (hb : e.2 < n) (i : ℕ) (hi : i < n) :
    ((l ++ [e]).foldl joinStep (List.range n))[i]'(by rw [foldl_joinStep_length]; exact hi) =
      if (l.foldl joinStep (List.range n))[i]'(by rw [foldl_joinStep_length]; exact hi) =
        (l.foldl joinStep (List.range n))[e.2]'(by rw [foldl_joinStep_length]; exact hb)
      then (l.foldl joinStep (List.range n))[e.1]'(by rw [foldl_joinStep_length]; exact ha)
      else (l.foldl joinStep (List.range n))[i]'(by rw [foldl_joinStep_length]; exact hi) := by
  rw [List.getElem_of_eq (show (l ++ [e]).foldl joinStep (List.range n) =
    joinStep (l.foldl joinStep (List.range n)) e by rw [List.foldl_append]; rfl)]
  exact joinStep_getElem _ e (by rw [foldl_joinStep_length]; exact ha)
    (by rw [foldl_joinStep_length]; exact hb) i (by rw [foldl_joinStep_length]; exact hi)

private lemma eqvGen_insert_iff {α : Type*} (R : α → α → Prop) (u₀ v₀ i j : α) :
    Relation.EqvGen (fun x y ↦ R x y ∨ (x = u₀ ∧ y = v₀)) i j ↔
      Relation.EqvGen R i j ∨
        (Relation.EqvGen R i u₀ ∧ Relation.EqvGen R j v₀) ∨
        (Relation.EqvGen R i v₀ ∧ Relation.EqvGen R j u₀) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      exact hxy.elim (fun h ↦ Or.inl (Relation.EqvGen.rel x y h))
        (fun ⟨rfl, rfl⟩ ↦ Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩))
    | refl x => exact Or.inl (Relation.EqvGen.refl x)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
      · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
      · exact Or.inr (Or.inr ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2b))
      · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  · intro h
    have hmono : Relation.EqvGen R ≤ Relation.EqvGen (fun x y ↦ R x y ∨ (x = u₀ ∧ y = v₀)) :=
      Relation.EqvGen.mono fun _ _ hr ↦ Or.inl hr
    have huv : Relation.EqvGen (fun x y ↦ R x y ∨ (x = u₀ ∧ y = v₀)) u₀ v₀ :=
      Relation.EqvGen.rel u₀ v₀ (Or.inr ⟨rfl, rfl⟩)
    rcases h with hij | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hmono _ _ hij
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hi) huv)
        (Relation.EqvGen.symm _ _ (hmono _ _ hj))
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (hmono _ _ hi) (Relation.EqvGen.symm _ _ huv))
        (Relation.EqvGen.symm _ _ (hmono _ _ hj))

private lemma foldl_joinStep_getElem_eq_iff (n : ℕ) (edges : List (ℕ × ℕ))
    (hedges : ∀ p ∈ edges, p.1 < n ∧ p.2 < n) (i j : Fin n) :
    (edges.foldl joinStep (List.range n))[i.val]'(by rw [foldl_joinStep_length]; exact i.isLt) =
      (edges.foldl joinStep (List.range n))[j.val]'(by rw [foldl_joinStep_length]; exact j.isLt) ↔
      Relation.EqvGen (fun u v : Fin n ↦ (u.val, v.val) ∈ edges) i j := by
  induction edges using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [List.foldl_nil, List.getElem_range, List.not_mem_nil]
    refine ⟨fun h ↦ Fin.ext h ▸ Relation.EqvGen.refl i, fun h ↦ ?_⟩
    induction h with
    | rel _ _ h => exact False.elim h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | append_singleton l e ih =>
    obtain ⟨ha, hb⟩ := hedges e (by simp)
    have ih' := ih fun p hp ↦ hedges p (by simp [hp])
    have hrel_eq : (fun u v : Fin n ↦ (u.val, v.val) ∈ l ++ [e]) =
        (fun u v : Fin n ↦ (u.val, v.val) ∈ l ∨ (u = ⟨e.1, ha⟩ ∧ v = ⟨e.2, hb⟩)) := by
      ext u v
      simp [Fin.ext_iff, Prod.ext_iff]
    rw [hrel_eq, eqvGen_insert_iff _ ⟨e.1, ha⟩ ⟨e.2, hb⟩ i j,
      ← ih' i j, ← ih' i ⟨e.1, ha⟩, ← ih' j ⟨e.2, hb⟩, ← ih' i ⟨e.2, hb⟩, ← ih' j ⟨e.1, ha⟩,
      foldl_joinStep_append_getElem n l e ha hb i.val i.isLt,
      foldl_joinStep_append_getElem n l e ha hb j.val j.isLt]
    dsimp only
    split_ifs <;> omega

private lemma foldl_joinStep_eq_iff_pairingJoin {q : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : L₁ ∈ allPairingLists q) (h₂ : L₂ ∈ allPairingLists q) (u v : Fin (2 * q)) :
    ((L₁ ++ L₂).foldl joinStep (List.range (2 * q)))[u.val]'(by
        rw [foldl_joinStep_length]; exact u.isLt) =
      ((L₁ ++ L₂).foldl joinStep (List.range (2 * q)))[v.val]'(by
        rw [foldl_joinStep_length]; exact v.isLt) ↔
      (pairingJoin (pairListToPairing q ⟨L₁, h₁⟩) (pairListToPairing q ⟨L₂, h₂⟩)).r u v := by
  have hedges : ∀ p ∈ L₁ ++ L₂, p.1 < 2 * q ∧ p.2 < 2 * q := fun p hp ↦
    (List.mem_append.mp hp).elim (allPairingLists_mem_lt h₁ p) (allPairingLists_mem_lt h₂ p)
  rw [foldl_joinStep_getElem_eq_iff (2 * q) (L₁ ++ L₂) hedges u v]
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      exact (List.mem_append.mp hxy).elim
        (fun h ↦ Relation.EqvGen.rel x y
          (Or.inr ((pairListToPerm_apply_eq_iff q h₁ x y).mpr (Or.inl h)).symm))
        (fun h ↦ Relation.EqvGen.rel x y
          (Or.inl ((pairListToPerm_apply_eq_iff q h₂ x y).mpr (Or.inl h)).symm))
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel x y hxy =>
      exact hxy.elim
        (fun h ↦ ((pairListToPerm_apply_eq_iff q h₂ x y).mp h.symm).elim
          (fun m ↦ Relation.EqvGen.rel x y (List.mem_append.mpr (Or.inr m)))
          (fun m ↦ Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel y x (List.mem_append.mpr (Or.inr m)))))
        (fun h ↦ ((pairListToPerm_apply_eq_iff q h₁ x y).mp h.symm).elim
          (fun m ↦ Relation.EqvGen.rel x y (List.mem_append.mpr (Or.inl m)))
          (fun m ↦ Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel y x (List.mem_append.mpr (Or.inl m)))))
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Exactness of `PaperLib.Matrix.fastJoinHalfSizes`: for any
`L₁, L₂ ∈ PaperLib.Matrix.allPairingLists q`, the multiset of `fastJoinHalfSizes q L₁ L₂` equals
`(Matrix.pairingJoinType (pairListToPairing q ⟨L₁, h₁⟩) (pairListToPairing q ⟨L₂, h₂⟩)).parts`. -/
theorem fastJoinHalfSizes_eq_parts {q : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : L₁ ∈ allPairingLists q) (h₂ : L₂ ∈ allPairingLists q) :
    (fastJoinHalfSizes q L₁ L₂ : Multiset ℕ) =
      (pairingJoinType (pairListToPairing q ⟨L₁, h₁⟩) (pairListToPairing q ⟨L₂, h₂⟩)).parts := by
  classical
  let σ₁ := pairListToPairing q ⟨L₁, h₁⟩
  let σ₂ := pairListToPairing q ⟨L₂, h₂⟩
  let s := pairingJoin σ₁ σ₂
  let _ := Fintype.ofFinite (Quotient s)
  let comp := (L₁ ++ L₂).foldl joinStep (List.range (2 * q))
  have hlen : comp.length = 2 * q := foldl_joinStep_length (2 * q) (L₁ ++ L₂)
  -- Step 1: Factor `comp` through the join quotient via an injective class-code map.
  have hcomp_rel : ∀ u v : Fin (2 * q),
      comp[u.val]'(by omega) = comp[v.val]'(by omega) ↔ s.r u v :=
    foldl_joinStep_eq_iff_pairingJoin h₁ h₂
  let repCode : Quotient s → ℕ := fun c ↦ comp[(Quotient.out c).val]'(by omega)
  have hrep_eq : ∀ u : Fin (2 * q),
      comp[u.val]'(by omega) = repCode (Quotient.mk s u) := fun u ↦
    ((hcomp_rel (Quotient.out (Quotient.mk s u)) u).mpr
      (Quotient.exact (Quotient.out_eq (Quotient.mk s u)))).symm
  have hrep_inj : Function.Injective repCode := fun c₁ c₂ hc ↦ by
    have hrel := (hcomp_rel (Quotient.out c₁) (Quotient.out c₂)).mp hc
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound hrel
  have hcomp_list : comp = (List.finRange (2 * q)).map
      fun u : Fin (2 * q) ↦ repCode (Quotient.mk s u) :=
    List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ by
      simp only [List.getElem_map, List.getElem_finRange]
      exact hrep_eq ⟨i, by omega⟩
  -- Step 2: Match the deduplicated codes and counts with the quotient classes and cardinalities.
  have hdedup : (comp.dedup : Multiset ℕ) =
      (Finset.univ : Finset (Quotient s)).val.map repCode := by
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (List.nodup_dedup comp))
      (Finset.univ.nodup.map hrep_inj)).mpr fun r ↦ ?_
    simp only [Multiset.mem_coe, List.mem_dedup, hcomp_list, List.mem_map, List.mem_finRange,
      true_and, Multiset.mem_map, Finset.mem_val, Finset.mem_univ]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨Quotient.mk s u, hu⟩,
      fun ⟨c, hc⟩ ↦ let ⟨u, hu⟩ := Quotient.exists_rep c; ⟨u, hu ▸ hc⟩⟩
  have hcount : ∀ c : Quotient s,
      comp.count (repCode c) =
        (Finset.univ.filter fun u : Fin (2 * q) ↦ Quotient.mk s u = c).card := by
    intro c
    rw [hcomp_list, List.count_eq_length_filter, List.filter_map, List.length_map]
    have hfilt : (List.finRange (2 * q)).filter
        ((fun r ↦ r == repCode c) ∘ fun u : Fin (2 * q) ↦ repCode (Quotient.mk s u)) =
        (List.finRange (2 * q)).filter fun u : Fin (2 * q) ↦ Quotient.mk s u == c := by
      congr 1
      ext u
      simp [Function.comp_apply, hrep_inj.eq_iff]
    rw [hfilt, Finset.card_def]
    refine congrArg Multiset.card ((Multiset.Nodup.ext
      (Multiset.coe_nodup.mpr ((List.nodup_finRange (2 * q)).filter _))
      (Finset.univ.filter fun u : Fin (2 * q) ↦ Quotient.mk s u = c).nodup).mpr fun u ↦ ?_)
    simp
  have hmap_coe : ((comp.dedup.map fun r ↦ comp.count r / 2 : List ℕ) : Multiset ℕ) =
      (comp.dedup : Multiset ℕ).map fun r ↦ comp.count r / 2 := Multiset.map_coe _ _
  change ((comp.dedup.map fun r ↦ comp.count r / 2 : List ℕ) : Multiset ℕ) = _
  rw [hmap_coe, hdedup, Multiset.map_map, parts_pairingJoinType σ₁ σ₂]
  exact Multiset.map_congr rfl fun c _ ↦ by rw [Function.comp_apply, hcount c]

/-- The length of `PaperLib.Matrix.fastJoinHalfSizes q L₁ L₂` equals `Matrix.pairingLoopCount`. -/
theorem fastJoinHalfSizes_length {q : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : L₁ ∈ allPairingLists q) (h₂ : L₂ ∈ allPairingLists q) :
    (fastJoinHalfSizes q L₁ L₂).length =
      pairingLoopCount (pairListToPairing q ⟨L₁, h₁⟩) (pairListToPairing q ⟨L₂, h₂⟩) := by
  rw [← Multiset.coe_card, fastJoinHalfSizes_eq_parts h₁ h₂, card_parts_pairingJoinType]

example :
    (allPairingLists 2).length = 3 ∧
      fastJoinHalfSizes 2 [(0, 1), (2, 3)] [(0, 2), (1, 3)] = [2] := by
  decide

end PaperLib.Matrix
