module

public import PaperLib.Combinatorics.Young.SymplecticTableau

/-!
# Watanabe's Symplectic Reduction Map on Single-Column Tableaux

This module formalizes Watanabe's (2025) removal subword $\mathrm{rem}$ and reduction map
$\mathrm{red}$ on single-column bounded semistandard Young tableaux
`TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)` and finite subsets of $\mathbb{N}$:

1. **Recursive removal on reversed columns (`remRevList`, `remFinset`, `remCol`)**: working in
   0-indexed letters, pairs `(y, x)` with $x$ odd (`¬ Even x`, corresponding to even 1-indexed
   letters) and `y + 1 = x` satisfying `x < 2 * (rest.length + 1) - (remRevList rest).card` are
   iteratively removed from top to bottom (implemented as recursion from the bottom of the
   column).
2. **Characterization of removable entries (Watanabe Prop. 4.2.2–4.2.3)**: prefix inclusion
   `remRevList_drop_subset`, truncation off unremoved tails
   `remRevList_eq_drop_of_forall_notMem`, exact index-wise characterization `mem_remRevList_iff`,
   parity-swap invariance `paritySwap_mem_remFinset_iff`, and evenness of `(remFinset s).card`.
3. **Range and emptiness criteria (Watanabe Lemma 4.3.1)**: explicit evaluation on initial segments
   `Finset.range l`, proving `remFinset s = s` (resp. `redFinset s = ∅`) if and only if
   `s = Finset.range l` with `Even l`.
4. **Symplecticity, fixed points, and codomain bounds (Watanabe Prop. 4.3.6–4.3.7)**: via the
   fundamental arithmetic invariant `two_mul_pred_length_le_add_card_remRevList`, we prove that
   `redFinset s` is always symplectic (`isSymplecticFinset_redFinset`), `redFinset s = s` if and
   only if `s` is symplectic (`redFinset_eq_self_iff`), and for `s ⊆ Finset.range (2 * n)` the
   reduced height $t = |s| - |\mathrm{rem}(s)|$ satisfies $t \le \min(|s|, 2n - |s|)$ and
   $2 \mid (|s| - t)$, lifting to `redCol` on
   `TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)`.

## Main declarations

- `SymplecticTableau.remRevList`, `SymplecticTableau.remFinset`, `SymplecticTableau.redFinset`:
  removal and reduction operations on reversed lists and finite sets of $\mathbb{N}$.
- `SymplecticTableau.remCol`, `SymplecticTableau.redColLen`, `SymplecticTableau.redCol`:
  lifted removal set, reduced column height, and reduction map on
  `TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)`.
- `SymplecticTableau.paritySwap_mem_remFinset_iff`, `SymplecticTableau.even_card_remFinset`,
  `SymplecticTableau.remFinset_eq_prefix_of_forall_notMem`: Watanabe Proposition 4.2.2–4.2.3.
- `SymplecticTableau.remFinset_eq_self_iff`, `SymplecticTableau.redFinset_eq_empty_iff`:
  empty-reduction characterization.
- `SymplecticTableau.isSymplecticFinset_redFinset`, `SymplecticTableau.isSymplectic_redCol`,
  `SymplecticTableau.redFinset_eq_self_iff`, `SymplecticTableau.redCol_eq_self_iff`,
  `SymplecticTableau.redColLen_le_min`, `SymplecticTableau.even_sub_redColLen`: symplecticity,
  fixed-point characterization, and codomain bounds of the reduction map.

## References

* Olga Azenhas, *The inverse reduction map of a symplectic column by decreasing the rank by
  one*, arXiv:2607.25976 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SymplecticTableau

open Finset
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### Part 1: Removal subword on reversed columns -/

/-- Recursive Watanabe removal set on a column listed in strictly decreasing order (bottom to top).
Working in 0-indexed letters, a consecutive pair `(y, x)` with `x` odd (`¬ Even x`) and
`y + 1 = x` is removed when `x < 2 * (rest.length + 1) - (remRevList rest).card`. -/
@[expose]
def remRevList : List ℕ → Finset ℕ
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest =>
    if ¬ Even x ∧ y + 1 = x ∧ x < 2 * (rest.length + 1) - (remRevList rest).card then
      insert y (insert x (remRevList rest))
    else
      remRevList (y :: rest)
termination_by xs => xs.length

/-- `remRevList` on the empty list is empty. -/
@[simp, grind =]
theorem remRevList_nil : remRevList [] = ∅ := by rw [remRevList]

/-- `remRevList` on a singleton list is empty. -/
@[simp, grind =]
theorem remRevList_singleton (x : ℕ) : remRevList [x] = ∅ := by rw [remRevList]

/-- Recursive step equation for `remRevList` on a list of length at least `2`. -/
theorem remRevList_cons_cons (x y : ℕ) (rest : List ℕ) :
    remRevList (x :: y :: rest) =
      if ¬ Even x ∧ y + 1 = x ∧ x < 2 * (rest.length + 1) - (remRevList rest).card then
        insert y (insert x (remRevList rest))
      else
        remRevList (y :: rest) := by
  rw [remRevList]

/-- Dropping an even leading entry leaves `remRevList` unchanged. -/
theorem remRevList_cons_of_even {x : ℕ} (hx : Even x) :
    ∀ xs : List ℕ, remRevList (x :: xs) = remRevList xs
  | [] => by simp
  | _ :: _ => by rw [remRevList]; simp [hx]

/-- Every removed letter belongs to `xs.toFinset`. -/
theorem remRevList_subset : ∀ xs : List ℕ, remRevList xs ⊆ xs.toFinset
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    rw [remRevList]
    split_ifs
    · intro z hz
      simp only [mem_insert, List.mem_toFinset, List.mem_cons] at hz ⊢
      rcases hz with rfl | rfl | hr
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (List.mem_toFinset.mp (remRevList_subset rest hr)))
    · exact (remRevList_subset (y :: rest)).trans (by simp)
termination_by xs => xs.length

/-- Every `remRevList xs` on a duplicate-free list has even cardinality. -/
theorem even_card_remRevList : ∀ xs : List ℕ, xs.Nodup → Even (remRevList xs).card
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: rest, hnd => by
    rw [remRevList]
    have hnd1 : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hnd2 : rest.Nodup := (List.nodup_cons.mp hnd1).2
    split_ifs with hcond
    · have hx_rest : x ∉ remRevList rest := fun hx ↦
        (List.nodup_cons.mp hnd).1
          (List.mem_cons_of_mem y (List.mem_toFinset.mp (remRevList_subset rest hx)))
      have hy_rest : y ∉ remRevList rest := fun hy ↦
        (List.nodup_cons.mp hnd1).1 (List.mem_toFinset.mp (remRevList_subset rest hy))
      have hyx : y ≠ x := Ne.symm fun h ↦
        (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      rw [card_insert_of_notMem (by simp [hyx, hy_rest]), card_insert_of_notMem hx_rest]
      rcases even_card_remRevList rest hnd2 with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · exact even_card_remRevList (y :: rest) hnd1
termination_by xs => xs.length

/-- Dropping the head of a decreasing list only shrinks `remRevList`. -/
theorem remRevList_tail_subset : ∀ xs : List ℕ, remRevList xs.tail ⊆ remRevList xs
  | [] => Subset.rfl
  | [_] => by simp
  | x :: y :: rest => by
    change remRevList (y :: rest) ⊆ remRevList (x :: y :: rest)
    rw [remRevList]
    split_ifs with hcond
    · have hy : Even y := by
        rcases hcond with ⟨hxodd, hyx, _⟩
        rw [Nat.even_iff] at hxodd ⊢
        omega
      rw [remRevList_cons_of_even hy]
      intro z hz
      exact mem_insert_of_mem (mem_insert_of_mem hz)
    · exact Subset.rfl

/-- Dropping any number of bottom entries from a reversed column yields a subset of `remRevList`. -/
theorem remRevList_drop_subset : ∀ (k : ℕ) (xs : List ℕ), remRevList (xs.drop k) ⊆ remRevList xs
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | k + 1, x :: xs => by
    rw [List.drop_succ_cons]
    exact (remRevList_drop_subset k xs).trans (remRevList_tail_subset (x :: xs))

/-- `remRevList` is closed under `paritySwap` on any strictly decreasing list. -/
theorem paritySwap_mem_remRevList_iff :
    ∀ xs : List ℕ, xs.Pairwise (· > ·) →
      ∀ z : ℕ, z ∈ remRevList xs ↔ paritySwap z ∈ remRevList xs
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: rest, hpw, z => by
    have hpw1 : (y :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hpw2 : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw1).2
    rw [remRevList]
    split_ifs with hcond
    · rcases hcond with ⟨hxodd, hyx, _⟩
      have hpx : paritySwap x = y := by
        rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxodd h))]
        omega
      have hy_even : Even y := by rw [Nat.even_iff] at hxodd ⊢; omega
      have hpy : paritySwap y = x := by
        rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy_even))]
        omega
      have ih := paritySwap_mem_remRevList_iff rest hpw2
      simp only [mem_insert]
      constructor
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl hpy)
        · exact Or.inl hpx
        · exact Or.inr (Or.inr ((ih z).mp hz))
      · rintro (hz | hz | hz)
        · exact Or.inr (Or.inl (paritySwap_injective (hz.trans hpx.symm)))
        · exact Or.inl (paritySwap_injective (hz.trans hpy.symm))
        · exact Or.inr (Or.inr ((ih z).mpr hz))
    · exact paritySwap_mem_remRevList_iff (y :: rest) hpw1 z
termination_by xs => xs.length

private theorem notMem_remRevList_of_forall_gt {z : ℕ} {xs : List ℕ}
    (hgt : ∀ w ∈ xs, z > w) : z ∉ remRevList xs := fun hz ↦ by
  have hmem := List.mem_toFinset.mp (remRevList_subset xs hz)
  exact absurd (hgt z hmem) (lt_irrefl z)

private theorem head_mem_remRevList_iff {x y : ℕ} {rest : List ℕ}
    (hpw : (x :: y :: rest).Pairwise (· > ·)) :
    x ∈ remRevList (x :: y :: rest) ↔
      ¬ Even x ∧ y + 1 = x ∧ x < 2 * (rest.length + 1) - (remRevList rest).card := by
  have hgt : ∀ w ∈ y :: rest, x > w := (List.pairwise_cons.mp hpw).1
  rw [remRevList]
  split_ifs with hcond
  · exact iff_of_true (mem_insert_of_mem (mem_insert_self _ _)) hcond
  · exact iff_of_false (notMem_remRevList_of_forall_gt hgt) hcond

private theorem head_notMem_remRevList_of_even {x : ℕ} {xs : List ℕ}
    (hpw : (x :: xs).Pairwise (· > ·)) (hx : Even x) :
    x ∉ remRevList (x :: xs) := by
  rw [remRevList_cons_of_even hx]
  exact notMem_remRevList_of_forall_gt (List.pairwise_cons.mp hpw).1

private theorem remRevList_eq_tail_of_notMem {x : ℕ} {xs : List ℕ}
    (hnot : x ∉ remRevList (x :: xs)) :
    remRevList (x :: xs) = remRevList xs := by
  rcases xs with _ | ⟨y, rest⟩
  · simp
  · rw [remRevList] at hnot ⊢
    by_cases hcond :
        ¬ Even x ∧ y + 1 = x ∧ x < 2 * (rest.length + 1) - (remRevList rest).card
    · simp only [hcond] at hnot
      exact absurd (mem_insert_of_mem (mem_insert_self _ _)) hnot
    · simp only [hcond, ↓reduceIte]

/-- If no element in the prefix `xs.take k` (the `k` largest / bottom-most entries) of a reversed
column is removed, then `remRevList xs = remRevList (xs.drop k)` (Watanabe Prop. 4.2.2). -/
theorem remRevList_eq_drop_of_forall_notMem :
    ∀ (k : ℕ) (xs : List ℕ), xs.Pairwise (· > ·) →
      (∀ z ∈ xs.take k, z ∉ remRevList xs) → remRevList xs = remRevList (xs.drop k)
  | 0, _, _, _ => by simp
  | _ + 1, [], _, _ => by simp
  | k + 1, x :: xs, hpw, hfor => by
    have hnot : x ∉ remRevList (x :: xs) := hfor x (by simp)
    have hstep := remRevList_eq_tail_of_notMem hnot
    rw [List.drop_succ_cons, hstep]
    refine remRevList_eq_drop_of_forall_notMem k xs (List.pairwise_cons.mp hpw).2 fun z hz ↦ ?_
    rw [← hstep]
    exact hfor z (by simp [hz])

private theorem mem_remRevList_cons_of_lt {x y : ℕ} {rest : List ℕ}
    (hpw : (x :: y :: rest).Pairwise (· > ·)) {z : ℕ} (hz : z < y) :
    z ∈ remRevList (x :: y :: rest) ↔ z ∈ remRevList (y :: rest) := by
  rw [remRevList]
  split_ifs with hcond
  · have hy : Even y := by
      rcases hcond with ⟨hxodd, hyx, _⟩
      rw [Nat.even_iff] at hxodd ⊢
      omega
    rw [remRevList_cons_of_even hy]
    have hzx : z ≠ x := by
      have := (List.pairwise_cons.mp hpw).1 y (by simp)
      omega
    simp [hz.ne, hzx]
  · rfl

/-- Index-wise characterization of `remRevList` on a strictly decreasing list
(Watanabe Prop. 4.2.3):
for `k < xs.length`, `xs[k] ∈ remRevList xs` if and only if either `xs[k]` is odd (`¬ Even`),
`k + 1 < xs.length`, `xs[k + 1] + 1 = xs[k]`, and `xs[k] < 2 * (xs.length - k - 1) - |rem|`;
or `xs[k]` is even, `0 < k`, `xs[k] + 1 = xs[k - 1]`, and
`xs[k] < 2 * (xs.length - k) - |rem| - 1`. -/
theorem mem_remRevList_iff (xs : List ℕ) (hpw : xs.Pairwise (· > ·)) {k : ℕ}
    (hk : k < xs.length) :
    xs[k] ∈ remRevList xs ↔
      (¬ Even xs[k] ∧ ∃ (hk1 : k + 1 < xs.length), xs[k + 1] + 1 = xs[k] ∧
          xs[k] < 2 * (xs.length - k - 1) - (remRevList (xs.drop (k + 2))).card) ∨
        (Even xs[k] ∧ 0 < k ∧ xs[k] + 1 = xs[k - 1] ∧
          xs[k] < 2 * (xs.length - k) - (remRevList (xs.drop (k + 1))).card - 1) := by
  induction k generalizing xs with
  | zero =>
    rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp at hk
    · simp
    · simp only [List.getElem_cons_zero, Nat.not_lt_zero, false_and, and_false, or_false]
      have hiff := head_mem_remRevList_iff hpw
      simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel, List.drop_succ_cons,
        List.drop_zero]
      constructor
      · intro hx
        rcases hiff.mp hx with ⟨ho, hyx, hlt⟩
        exact ⟨ho, Nat.succ_lt_succ (Nat.zero_lt_succ _), hyx, hlt⟩
      · rintro ⟨ho, _, hyx, hlt⟩
        exact hiff.mpr ⟨ho, hyx, hlt⟩
  | succ k ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · simp at hk
    · simp at hk
    · have hpw1 : (y :: tail).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
      rcases k with _ | k'
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_sub_cancel,
          Nat.zero_lt_succ, true_and, List.length_cons, List.drop_succ_cons, List.drop_zero]
        by_cases hy : Even y
        · have hnot : y ∉ remRevList (y :: tail) := head_notMem_remRevList_of_even hpw1 hy
          have hiff : y ∈ remRevList (x :: y :: tail) ↔ x ∈ remRevList (x :: y :: tail) := by
            rw [remRevList]
            split_ifs with hcond
            · exact iff_of_true (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
            · exact iff_of_false hnot (notMem_remRevList_of_forall_gt (List.pairwise_cons.mp hpw).1)
          rw [hiff, head_mem_remRevList_iff hpw]
          simp only [hy, not_true_eq_false, false_and, false_or, true_and]
          constructor
          · rintro ⟨hxodd, hyx, hlt⟩
            refine ⟨hyx, ?_⟩
            have : (tail.length + 1 + 1 + 1 - 1) = tail.length + 2 := by omega
            omega
          · rintro ⟨hyx, hlt⟩
            have hxodd : ¬ Even x := by rw [Nat.even_iff] at hy ⊢; omega
            refine ⟨hxodd, hyx, ?_⟩
            omega
        · have hnot_head : x ∉ remRevList (x :: y :: tail) := by
            rw [head_mem_remRevList_iff hpw]
            rintro ⟨hxodd, hyx, _⟩
            exact hy (by rw [Nat.even_iff] at hxodd ⊢; omega)
          rw [remRevList_eq_tail_of_notMem hnot_head]
          have h0 := ih (y :: tail) hpw1 (by simp)
          simp only [List.getElem_cons_zero, Nat.not_lt_zero, false_and, and_false, or_false,
            List.length_cons, List.drop_succ_cons, List.drop_zero] at h0
          rw [h0]
          simp only [hy, not_false_eq_true, true_and, false_and, or_false]
          constructor
          · rintro ⟨hk1, hxy, hlt⟩
            refine ⟨Nat.succ_lt_succ hk1, hxy, ?_⟩
            omega
          · rintro ⟨hk1, hxy, hlt⟩
            refine ⟨Nat.succ_lt_succ_iff.mp hk1, hxy, ?_⟩
            omega
      · have hk1 : k' + 1 < (y :: tail).length := by simpa using hk
        have hy_gt : (y :: tail)[k' + 1] < y := by
          have h0 := List.pairwise_iff_getElem.mp hpw1 0 (k' + 1) (Nat.zero_lt_succ _) hk1
            (Nat.zero_lt_succ k')
          simpa using h0
        change (y :: tail)[k' + 1] ∈ remRevList (x :: y :: tail) ↔ _
        rw [mem_remRevList_cons_of_lt hpw hy_gt]
        have hrec := ih (y :: tail) hpw1 hk1
        simpa [List.getElem_cons_succ, Nat.succ_eq_add_one, List.drop_succ_cons] using hrec

/-! ### Part 2: Core arithmetic invariant and Finset/BoundedSSYT reduction -/

private theorem two_mul_pred_length_le_add_card_remRevList_aux :
    ∀ (n : ℕ) (x : ℕ) (rest : List ℕ), rest.length ≤ n → (x :: rest).Pairwise (· > ·) →
      2 * rest.length ≤ x + (remRevList (x :: rest)).card ∧
        (¬ Even x → 2 * rest.length + 1 ≤ x + (remRevList (x :: rest)).card)
  | _, x, [], _, _ => by
    simp only [List.length_nil, mul_zero, zero_le, true_and]
    intro hx
    have hpos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ Even.zero)
    omega
  | n + 1, x, y :: rest, hlen, hpw => by
    have hpw1 : (y :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hxy : x > y := (List.pairwise_cons.mp hpw).1 y (by simp)
    have hlen1 : rest.length ≤ n := by simpa using hlen
    have ⟨ih1, ih2⟩ := two_mul_pred_length_le_add_card_remRevList_aux n y rest hlen1 hpw1
    by_cases hmem : x ∈ remRevList (x :: y :: rest)
    · obtain ⟨hxodd, hyx, hlt⟩ := (head_mem_remRevList_iff hpw).mp hmem
      have hcard_eq : (remRevList (x :: y :: rest)).card = (remRevList rest).card + 2 := by
        rw [remRevList, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hxodd, hyx, hlt⟩))]
        have hx_rest : x ∉ remRevList rest := fun hx ↦
          absurd (List.mem_toFinset.mp (remRevList_subset rest hx)) fun hm ↦
            lt_irrefl x ((List.pairwise_cons.mp hpw).1 x (by simp [hm]))
        have hy_rest : y ∉ remRevList rest := fun hy ↦
          absurd (List.mem_toFinset.mp (remRevList_subset rest hy)) fun hm ↦
            lt_irrefl y ((List.pairwise_cons.mp hpw1).1 y hm)
        rw [card_insert_of_notMem (by simp [show y ≠ x by omega, hy_rest]),
          card_insert_of_notMem hx_rest]
      rcases rest with _ | ⟨z, r⟩
      · simp only [List.length_cons, List.length_nil]
        rw [hcard_eq]
        simp only [remRevList, card_empty]
        omega
      · have hpw2 : (z :: r).Pairwise (· > ·) := (List.pairwise_cons.mp hpw1).2
        have hzx : z < y := (List.pairwise_cons.mp hpw1).1 z (by simp)
        have hlen2 : r.length ≤ n := by simp only [List.length_cons] at hlen1; omega
        have ⟨ihz1, ihz2⟩ := two_mul_pred_length_le_add_card_remRevList_aux n z r hlen2 hpw2
        have heven_z : Even z → z + 3 ≤ x := fun hz ↦ by
          rw [Nat.even_iff] at hxodd hz
          omega
        rw [hcard_eq]
        simp only [List.length_cons]
        by_cases hz : Even z
        · have := heven_z hz
          exact ⟨by omega, fun _ ↦ by omega⟩
        · have := ihz2 hz
          exact ⟨by omega, fun _ ↦ by omega⟩
    · have hrec : remRevList (x :: y :: rest) = remRevList (y :: rest) :=
        remRevList_eq_tail_of_notMem hmem
      rw [hrec]
      simp only [List.length_cons]
      by_cases hx : Even x
      · by_cases hy : Even y
        · have hle : y + 2 ≤ x := by rw [Nat.even_iff] at hx hy; omega
          exact ⟨by omega, fun h ↦ absurd hx h⟩
        · have := ih2 hy
          exact ⟨by omega, fun h ↦ absurd hx h⟩
      · by_cases hyx_gap : y + 1 < x
        · by_cases hy : Even y
          · have hle : y + 3 ≤ x := by rw [Nat.even_iff] at hx hy; omega
            exact ⟨by omega, fun _ ↦ by omega⟩
          · have hle : y + 2 ≤ x := by rw [Nat.even_iff] at hx hy; omega
            have := ih2 hy
            exact ⟨by omega, fun _ ↦ by omega⟩
        · have hyx : y + 1 = x := by omega
          have hy_even : Even y := by rw [Nat.even_iff] at hx ⊢; omega
          have hnot_lt : ¬ x < 2 * (rest.length + 1) - (remRevList rest).card := by
            intro hlt
            exact hmem ((head_mem_remRevList_iff hpw).mpr ⟨hx, hyx, hlt⟩)
          rw [remRevList_cons_of_even hy_even]
          have hev_card := even_card_remRevList rest hpw1.nodup.of_cons
          rcases hev_card with ⟨c, hc⟩
          have hle_even : 2 * (rest.length + 1) ≤ x + (remRevList rest).card := by omega
          have hodd_rhs : ¬ Even (x + (remRevList rest).card) := by
            rw [Nat.even_iff] at hx ⊢
            omega
          have hlt_strict : 2 * (rest.length + 1) < x + (remRevList rest).card :=
            lt_of_le_of_ne hle_even fun heq ↦
              hodd_rhs (heq ▸ ⟨rest.length + 1, by omega⟩)
          exact ⟨hle_even, fun _ ↦ by omega⟩

/-- Fundamental arithmetic invariant for `remRevList` on a strictly decreasing list `x :: rest`:
`2 * rest.length ≤ x + (remRevList (x :: rest)).card`, sharpened by `+ 1` whenever `x` is odd. -/
theorem two_mul_pred_length_le_add_card_remRevList (x : ℕ) (rest : List ℕ)
    (hpw : (x :: rest).Pairwise (· > ·)) :
    2 * rest.length ≤ x + (remRevList (x :: rest)).card ∧
      (¬ Even x → 2 * rest.length + 1 ≤ x + (remRevList (x :: rest)).card) :=
  two_mul_pred_length_le_add_card_remRevList_aux rest.length x rest le_rfl hpw

/-- The removal set `remFinset s` of a finite subset `s ⊆ ℕ` (0-indexed letters). -/
@[expose]
def remFinset (s : Finset ℕ) : Finset ℕ :=
  remRevList (s.sort (· ≥ ·))

/-- Definitional formula for `remFinset`. -/
theorem remFinset_def (s : Finset ℕ) : remFinset s = remRevList (s.sort (· ≥ ·)) := rfl

/-- The reduced set `redFinset s = s \ remFinset s`. -/
@[expose]
def redFinset (s : Finset ℕ) : Finset ℕ :=
  s \ remFinset s

/-- Definitional formula for `redFinset`. -/
theorem redFinset_def (s : Finset ℕ) : redFinset s = s \ remFinset s := rfl

/-- Every element of `remFinset s` lies in `s`. -/
theorem remFinset_subset (s : Finset ℕ) : remFinset s ⊆ s := by
  intro z hz
  have hm := List.mem_toFinset.mp (remRevList_subset _ hz)
  exact (mem_sort (· ≥ ·)).mp hm

/-- Every element of `redFinset s` lies in `s`. -/
theorem redFinset_subset (s : Finset ℕ) : redFinset s ⊆ s := sdiff_subset

/-- `remFinset s` always has even cardinality. -/
theorem even_card_remFinset (s : Finset ℕ) : Even (remFinset s).card :=
  even_card_remRevList _ (s.sort_nodup _)

/-- Cardinality of `redFinset s`. -/
theorem card_redFinset (s : Finset ℕ) : (redFinset s).card = s.card - (remFinset s).card :=
  card_sdiff_of_subset (remFinset_subset s)

private theorem sort_ge_pairwise (s : Finset ℕ) : (s.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((s.pairwise_sort (· ≥ ·)).and (s.sort_nodup (· ≥ ·))).imp fun h ↦
    lt_of_le_of_ne h.1 h.2.symm

private theorem eq_of_perm_pairwise_gt {xs ys : List ℕ} (hp : xs.Perm ys)
    (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · exact absurd hp.symm (by simp)
    · have hx_gt : ∀ z ∈ xs, z < x := (List.pairwise_cons.mp hx).1
      have hy_gt : ∀ z ∈ ys, z < y := (List.pairwise_cons.mp hy).1
      have hxy : x = y := by
        have hxm : x ∈ y :: ys := hp.subset List.mem_cons_self
        have hym : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hxm with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp hym with h1 | hys
          · exact h1.symm
          · exact absurd ((hx_gt y hys).trans (hy_gt x hxs)) (lt_irrefl y)
      subst hxy
      congr 1
      exact ih ((List.perm_cons x).mp hp) (List.pairwise_cons.mp hx).2
        (List.pairwise_cons.mp hy).2

private theorem sort_ge_split (s : Finset ℕ) (k : ℕ) :
    s.sort (· ≥ ·) =
      (s.filter (k ≤ ·)).sort (· ≥ ·) ++ (s.filter (· < k)).sort (· ≥ ·) := by
  set hi := (s.filter (k ≤ ·)).sort (· ≥ ·)
  set lo := (s.filter (· < k)).sort (· ≥ ·)
  have hpw : (hi ++ lo).Pairwise (· > ·) := by
    rw [List.pairwise_append]
    refine ⟨sort_ge_pairwise _, sort_ge_pairwise _, fun a ha b hb ↦ ?_⟩
    have ha' := (mem_sort (· ≥ ·)).mp ha
    have hb' := (mem_sort (· ≥ ·)).mp hb
    rw [mem_filter] at ha' hb'
    exact lt_of_lt_of_le hb'.2 ha'.2
  have hperm : (s.sort (· ≥ ·)).Perm (hi ++ lo) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (s.sort_nodup _) hpw.nodup ?_
    ext z
    simp only [hi, lo, List.mem_toFinset, List.mem_append, mem_sort, mem_filter]
    have := le_or_gt k z
    tauto
  exact eq_of_perm_pairwise_gt hperm (sort_ge_pairwise s) hpw

/-- Parity swapping preserves membership in `remFinset s`. -/
theorem paritySwap_mem_remFinset_iff (s : Finset ℕ) (z : ℕ) :
    paritySwap z ∈ remFinset s ↔ z ∈ remFinset s :=
  (paritySwap_mem_remRevList_iff (s.sort (· ≥ ·)) (sort_ge_pairwise s) z).symm

/-- If no element `z ∈ s` with `k ≤ z` lies in `remFinset s`, then `remFinset s` coincides with
`remFinset (s.filter (· < k))`. -/
theorem remFinset_eq_prefix_of_forall_notMem {s : Finset ℕ} {k : ℕ}
    (h : ∀ z ∈ s, k ≤ z → z ∉ remFinset s) :
    remFinset s = remFinset (s.filter (· < k)) := by
  rw [remFinset_def, remFinset_def]
  have hsplit := sort_ge_split s k
  set hi := (s.filter (k ≤ ·)).sort (· ≥ ·)
  set lo := (s.filter (· < k)).sort (· ≥ ·)
  have htake : (s.sort (· ≥ ·)).take hi.length = hi := by rw [hsplit, List.take_left]
  have hdrop : (s.sort (· ≥ ·)).drop hi.length = lo := by rw [hsplit, List.drop_left]
  rw [← hdrop]
  refine remRevList_eq_drop_of_forall_notMem hi.length (s.sort (· ≥ ·)) (sort_ge_pairwise s)
    fun z hz ↦ ?_
  rw [htake, mem_sort (· ≥ ·), mem_filter] at hz
  exact h z hz.1 hz.2

private theorem sort_ge_range (n : ℕ) :
    (Finset.range n).sort (· ≥ ·) = (List.range n).reverse := by
  have hpw : (List.range n).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hperm : ((Finset.range n).sort (· ≥ ·)).Perm (List.range n).reverse := by
    refine List.perm_of_nodup_nodup_toFinset_eq ((Finset.range n).sort_nodup _) hpw.nodup ?_
    ext z
    simp
  exact eq_of_perm_pairwise_gt hperm (sort_ge_pairwise _) hpw

private theorem remRevList_reverse_range_even :
    ∀ k : ℕ, remRevList (List.range (2 * k)).reverse = Finset.range (2 * k)
  | 0 => by simp
  | k + 1 => by
    have ih := remRevList_reverse_range_even k
    have hrev : (List.range (2 * (k + 1))).reverse =
        (2 * k + 1) :: (2 * k) :: (List.range (2 * k)).reverse := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, List.range_succ, List.range_succ, List.reverse_append, List.reverse_append]
      simp
    rw [hrev, remRevList]
    have hcond : ¬ Even (2 * k + 1) ∧ 2 * k + 1 = 2 * k + 1 ∧
        2 * k + 1 < 2 * ((List.range (2 * k)).reverse.length + 1) -
          (remRevList (List.range (2 * k)).reverse).card := by
      rw [ih, List.length_reverse, List.length_range, card_range, Nat.even_iff]
      omega
    split_ifs
    rw [ih]
    ext z
    simp only [mem_insert, mem_range]
    omega

/-- For even `l`, every element of `Finset.range l` is removed by `remFinset`. -/
theorem remFinset_range_of_even {l : ℕ} (hl : Even l) : remFinset (range l) = range l := by
  rcases hl with ⟨k, rfl⟩
  rw [remFinset_def, sort_ge_range, show k + k = 2 * k by omega, remRevList_reverse_range_even]

/-- For odd `l`, `remFinset (range l)` removes `range (l - 1)`. -/
theorem remFinset_range_of_odd {l : ℕ} (hl : ¬ Even l) :
    remFinset (range l) = range (l - 1) := by
  rcases Nat.not_even_iff_odd.mp hl with ⟨k, rfl⟩
  rw [remFinset_def, sort_ge_range,
    show List.range (2 * k + 1) = List.range (2 * k) ++ [2 * k] from List.range_succ,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, remRevList_cons_of_even ⟨k, by omega⟩, remRevList_reverse_range_even]
  simp

/-- For even `l`, `redFinset (range l)` is empty. -/
theorem redFinset_range_of_even {l : ℕ} (hl : Even l) : redFinset (range l) = ∅ := by
  rw [redFinset_def, remFinset_range_of_even hl, sdiff_self, bot_eq_empty]

/-- For odd `l`, `redFinset (range l)` equals the singleton `{l - 1}`. -/
theorem redFinset_range_of_odd {l : ℕ} (hl : ¬ Even l) : redFinset (range l) = {l - 1} := by
  have hpos : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ hl (h0 ▸ Even.zero)
  rw [redFinset_def, remFinset_range_of_odd hl]
  ext z
  simp only [mem_sdiff, mem_range, mem_singleton]
  omega

private theorem remRevList_eq_toFinset_imp :
    ∀ xs : List ℕ, xs.Pairwise (· > ·) → remRevList xs = xs.toFinset →
      Even xs.length ∧ xs.toFinset = range xs.length
  | [], _, _ => by simp
  | [_], _, h => by
    have hc := congrArg Finset.card h
    simp at hc
  | x :: y :: rest, hpw, heq => by
    have hpw1 : (y :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hpw2 : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw1).2
    have hxmem : x ∈ remRevList (x :: y :: rest) := by rw [heq]; simp
    obtain ⟨hxodd, hyx, hlt⟩ := (head_mem_remRevList_iff hpw).mp hxmem
    have hstep : remRevList (x :: y :: rest) = insert y (insert x (remRevList rest)) := by
      rw [remRevList, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hxodd, hyx, hlt⟩))]
    have hx_rest : x ∉ rest := fun hm ↦
      lt_irrefl x ((List.pairwise_cons.mp hpw).1 x (List.mem_cons_of_mem _ hm))
    have hy_rest : y ∉ rest := fun hm ↦
      lt_irrefl y ((List.pairwise_cons.mp hpw1).1 y hm)
    have hrest_eq : remRevList rest = rest.toFinset := by
      ext z
      have hmem : z ∈ insert y (insert x (remRevList rest)) ↔
          z ∈ (x :: y :: rest).toFinset := by
        rw [← hstep, heq]
      simp only [mem_insert, List.mem_toFinset, List.mem_cons] at hmem
      constructor
      · intro hz; simpa using remRevList_subset rest hz
      · intro hz
        rw [List.mem_toFinset] at hz
        have hzx : z ≠ x := fun h ↦ hx_rest (h ▸ hz)
        have hzy : z ≠ y := fun h ↦ hy_rest (h ▸ hz)
        rcases hmem.mpr (Or.inr (Or.inr hz)) with rfl | rfl | hr
        · exact absurd rfl hzy
        · exact absurd rfl hzx
        · exact hr
    obtain ⟨⟨k, hk⟩, hrange⟩ := remRevList_eq_toFinset_imp rest hpw2 hrest_eq
    have hcard : (remRevList rest).card = rest.length := by
      rw [hrest_eq, List.toFinset_card_of_nodup hpw2.nodup]
    have hlt2 : x < rest.length + 2 := by rw [hcard] at hlt; omega
    have hge : rest.length ≤ y := by
      rcases Nat.eq_zero_or_pos rest.length with h0 | hpos
      · omega
      · have hm : rest.length - 1 ∈ rest := by
          rw [← List.mem_toFinset, hrange, mem_range]; omega
        have := (List.pairwise_cons.mp hpw1).1 (rest.length - 1) hm
        omega
    have hx_eq : x = rest.length + 1 := by omega
    have hy_eq : y = rest.length := by omega
    refine ⟨⟨k + 1, by simp [hk]; omega⟩, ?_⟩
    rw [List.toFinset_cons, List.toFinset_cons, hrange, hx_eq, hy_eq, List.length_cons,
      List.length_cons]
    ext z
    simp only [mem_insert, mem_range]
    omega
termination_by xs => xs.length

/-- All entries of `s` are removed by `remFinset s` if and only if `s.card` is even and
`s = Finset.range s.card`. -/
theorem remFinset_eq_self_iff (s : Finset ℕ) :
    remFinset s = s ↔ Even s.card ∧ s = range s.card := by
  constructor
  · intro h
    have heq : remRevList (s.sort (· ≥ ·)) = (s.sort (· ≥ ·)).toFinset := by
      rw [← remFinset_def, h, sort_toFinset]
    obtain ⟨hev, hrange⟩ := remRevList_eq_toFinset_imp _ (sort_ge_pairwise s) heq
    rw [length_sort] at hev
    rw [sort_toFinset, length_sort] at hrange
    exact ⟨hev, hrange⟩
  · rintro ⟨hev, hs⟩
    rw [hs, remFinset_range_of_even hev]

/-- The reduction `redFinset s` is empty if and only if `s.card` is even and
`s = Finset.range s.card`. -/
theorem redFinset_eq_empty_iff (s : Finset ℕ) :
    redFinset s = ∅ ↔ Even s.card ∧ s = range s.card := by
  rw [← remFinset_eq_self_iff, redFinset_def, sdiff_eq_empty_iff_subset]
  exact ⟨fun h ↦ Subset.antisymm (remFinset_subset s) h, fun h ↦ h.symm.subset⟩

private theorem remRevList_drop_index (s : Finset ℕ) {k : ℕ}
    (hk : k + 1 < (s.sort (· ≥ ·)).length)
    (hsuc : (s.sort (· ≥ ·))[k + 1] + 1 = (s.sort (· ≥ ·))[k]) :
    (s.sort (· ≥ ·)).drop k =
      (s.sort (· ≥ ·))[k] :: (s.sort (· ≥ ·))[k + 1] ::
        ((s.filter (· < (s.sort (· ≥ ·))[k + 1])).sort (· ≥ ·)) := by
  set xs := s.sort (· ≥ ·)
  change k + 1 < xs.length at hk
  change xs[k + 1] + 1 = xs[k] at hsuc
  have hpw : xs.Pairwise (· > ·) := sort_ge_pairwise s
  have hpw1 : (xs.drop (k + 1)).Pairwise (· > ·) := hpw.drop
  have hpw2 : (xs.drop (k + 2)).Pairwise (· > ·) := hpw.drop
  have hx_lt : ∀ z ∈ xs.drop (k + 2), z < xs[k + 1] := by
    intro z hz
    have hdrop1 : xs.drop (k + 1) = xs[k + 1] :: xs.drop (k + 2) := by
      rw [List.drop_eq_getElem_cons hk]
    rw [hdrop1, List.pairwise_cons] at hpw1
    exact hpw1.1 z hz
  have hgt_x : ∀ z ∈ xs.take k, xs[k] < z := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_take] at hr
    have hrk : r < k := lt_of_lt_of_le hr (Nat.min_le_left _ _)
    rw [List.getElem_take]
    exact List.pairwise_iff_getElem.mp hpw r k (hrk.trans (by omega)) (by omega) hrk
  have hdrop : xs.drop k = xs[k] :: xs[k + 1] :: xs.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega : k < xs.length), List.drop_eq_getElem_cons hk]
  rw [hdrop]
  congr 2
  refine eq_of_perm_pairwise_gt (List.perm_of_nodup_nodup_toFinset_eq hpw2.nodup
    (sort_nodup _ _) ?_) hpw2 (sort_ge_pairwise _)
  ext z
  simp only [List.mem_toFinset, mem_sort, mem_filter]
  constructor
  · intro hz
    exact ⟨(mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop hz), hx_lt z hz⟩
  · rintro ⟨hz, hzl⟩
    change z < xs[k + 1] at hzl
    have hzxs : z ∈ xs := (mem_sort (· ≥ ·)).mpr hz
    have hsplit : xs = xs.take k ++ xs[k] :: xs[k + 1] :: xs.drop (k + 2) := by
      rw [← hdrop, List.take_append_drop]
    have hmem : z ∈ xs.take k ++ xs[k] :: xs[k + 1] :: xs.drop (k + 2) := hsplit ▸ hzxs
    rcases List.mem_append.mp hmem with htk | htl
    · have := hgt_x z htk; omega
    · rcases List.mem_cons.mp htl with hzx | htl2
      · omega
      · rcases List.mem_cons.mp htl2 with hzy | htl3
        · omega
        · exact htl3

/-- The reduced set `redFinset s` is always a symplectic finset. -/
theorem isSymplecticFinset_redFinset (s : Finset ℕ) : IsSymplecticFinset (redFinset s) := by
  by_contra hnot
  let m := s.sup id + 1
  have hm_s : s ⊆ range m := fun z hz ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hz))
  have hm_red : redFinset s ⊆ range (2 * m) :=
    (redFinset_subset s).trans (hm_s.trans (range_mono (by omega)))
  let T : BoundedSSYT (2 * m) (vertical (redFinset s).card) :=
    ofColFinset (redFinset s) hm_red rfl
  have hT_not : ¬ IsSymplectic T := by
    rw [isSymplectic_ofColFinset_iff]
    exact hnot
  obtain ⟨i, ⟨hi1, hi2, hviol, hprev⟩, _⟩ := existsUnique_min_not_isSymplectic T hT_not
  obtain ⟨_, hy_eq, hx_eq⟩ := minViolation_eq T hi1 hi2 hviol (hprev (i - 1) (by omega))
  rw [YoungDiagram.colLen_vertical_zero] at hi2
  let y := T.val (i - 1) 0
  let x := T.val i 0
  have hx_val : x = 2 * i - 1 := hx_eq
  have hyx : y + 1 = x := by change T.val (i - 1) 0 + 1 = T.val i 0; omega
  have hxodd : ¬ Even x := by change ¬ Even (T.val i 0); rw [Nat.even_iff]; omega
  have hy_red : y ∈ redFinset s := by
    rw [← toColFinset_ofColFinset (redFinset s) hm_red rfl, mem_toColFinset]
    exact ⟨i - 1, by omega, rfl⟩
  have hx_red : x ∈ redFinset s := by
    rw [← toColFinset_ofColFinset (redFinset s) hm_red rfl, mem_toColFinset]
    exact ⟨i, hi2, rfl⟩
  have hy_s : y ∈ s := redFinset_subset s hy_red
  have hx_s : x ∈ s := redFinset_subset s hx_red
  have hx_not_rem : x ∉ remFinset s := (mem_sdiff.mp hx_red).2
  let xs := s.sort (· ≥ ·)
  have hpw : xs.Pairwise (· > ·) := sort_ge_pairwise s
  have hx_mem_xs : x ∈ xs := (mem_sort (· ≥ ·)).mpr hx_s
  obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.mp hx_mem_xs
  have hy_mem_xs : y ∈ xs := (mem_sort (· ≥ ·)).mpr hy_s
  obtain ⟨j, hj_lt, hyj⟩ := List.mem_iff_getElem.mp hy_mem_xs
  have hkj : k < j := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := List.pairwise_iff_getElem.mp hpw j k hj_lt hk_lt hlt; omega
  have hj_eq : j = k + 1 := by
    by_contra hne
    have hlt1 : k + 1 < j := by omega
    have h1 := List.pairwise_iff_getElem.mp hpw k (k + 1) hk_lt (by omega) (Nat.lt_succ_self k)
    have h2 := List.pairwise_iff_getElem.mp hpw (k + 1) j (by omega) hj_lt hlt1
    omega
  subst hj_eq
  have hxsuc : xs[k + 1] + 1 = xs[k] := by omega
  have hdrop := remRevList_drop_index s hj_lt hxsuc
  rw [hyj, hxk] at hdrop
  set tail := (s.filter (· < y)).sort (· ≥ ·)
  have hx_not_drop : x ∉ remRevList (xs.drop k) := fun h ↦
    hx_not_rem (remRevList_drop_subset k xs h)
  rw [hdrop] at hx_not_drop
  have hpw_drop : (x :: y :: tail).Pairwise (· > ·) := by
    have hd : (xs.drop k).Pairwise (· > ·) := hpw.drop
    rwa [hdrop] at hd
  have hle_x : 2 * (tail.length + 1) - (remRevList tail).card ≤ x := by
    by_contra! hlt
    exact hx_not_drop ((head_mem_remRevList_iff hpw_drop).mpr ⟨hxodd, hyx, hlt⟩)
  have htail_len : tail.length + 1 = (s.filter (· < x)).card := by
    rw [length_sort, ← card_insert_of_notMem (a := y) (s := s.filter (· < y))
      (fun h ↦ by simp at h)]
    congr 1
    ext z
    simp only [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hzs, hzy⟩)
      · exact ⟨hy_s, by omega⟩
      · exact ⟨hzs, by omega⟩
    · rintro ⟨hzs, hzx⟩
      rcases eq_or_lt_of_le (by omega : z ≤ y) with rfl | hzy
      · exact Or.inl rfl
      · exact Or.inr ⟨hzs, hzy⟩
  have hrem_sub : remRevList tail ⊆ (remFinset s).filter (· < x) := by
    intro z hz
    have hrem_drop : z ∈ remRevList (xs.drop (k + 2)) := by
      have hdrop2 : xs.drop (k + 2) = tail := by
        have hdrop_step := List.drop_eq_getElem_cons hj_lt
        have hdrop_k : xs.drop k = x :: y :: xs.drop (k + 2) := by
          rw [List.drop_eq_getElem_cons hk_lt, hxk, hdrop_step, hyj]
        exact (List.cons.inj (List.cons.inj (hdrop_k.symm.trans hdrop)).2).2
      rwa [hdrop2]
    have hz_rem : z ∈ remFinset s := remRevList_drop_subset (k + 2) xs hrem_drop
    have hz_tail : z ∈ tail := by simpa using remRevList_subset tail hz
    have hz_lt : z < y := (mem_filter.mp ((mem_sort (· ≥ ·)).mp hz_tail)).2
    exact mem_filter.mpr ⟨hz_rem, by omega⟩
  have hrem_card : (remRevList tail).card ≤ ((remFinset s).filter (· < x)).card :=
    card_le_card hrem_sub
  have hi_card : i = ((redFinset s).filter (· < x)).card := by
    have hord : (redFinset s).filter (· < x) =
        (Finset.range i).image (fun r : ℕ ↦
          if hr : r < (redFinset s).card then (redFinset s).orderEmbOfFin rfl ⟨r, hr⟩ else 0) := by
      ext z
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · intro ⟨hz, hzx⟩
        obtain ⟨⟨r, hr⟩, rfl⟩ : z ∈ Set.range ((redFinset s).orderEmbOfFin rfl) := by
          simpa [range_orderEmbOfFin] using hz
        have hrx : (redFinset s).orderEmbOfFin rfl ⟨r, hr⟩ <
            (redFinset s).orderEmbOfFin rfl ⟨i, hi2⟩ := by
          simpa [x, T, ofColFinset_apply, hi2] using hzx
        have hri : r < i := (redFinset s).orderEmbOfFin rfl |>.lt_iff_lt.mp hrx
        exact ⟨r, hri, by simp [hr]⟩
      · rintro ⟨r, hri, rfl⟩
        have hr : r < (redFinset s).card := hri.trans hi2
        simp only [hr, ↓reduceDIte]
        refine ⟨orderEmbOfFin_mem _ _ _, ?_⟩
        change (redFinset s).orderEmbOfFin rfl ⟨r, hr⟩ < T.val i 0
        have hti : T.val i 0 = (redFinset s).orderEmbOfFin rfl ⟨i, hi2⟩ := by
          simp [T, ofColFinset_apply, hi2]
        rw [hti]
        exact ((redFinset s).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hri)
    rw [hord, card_image_of_injOn, card_range]
    intro a ha b hb hab
    rw [coe_range, Set.mem_Iio] at ha hb
    have ha' := ha.trans hi2
    have hb' := hb.trans hi2
    dsimp only at hab
    simp only [ha', hb', ↓reduceDIte] at hab
    exact congrArg Fin.val (((redFinset s).orderEmbOfFin rfl).injective hab)
  have hfs : (redFinset s).filter (· < x) =
      s.filter (· < x) \ (remFinset s).filter (· < x) := by
    ext z; simp only [redFinset_def, mem_filter, mem_sdiff]; tauto
  have hred_card : ((redFinset s).filter (· < x)).card =
      (s.filter (· < x)).card - ((remFinset s).filter (· < x)).card := by
    rw [hfs, card_sdiff_of_subset (filter_subset_filter _ (remFinset_subset s))]
  have hle_filter : ((remFinset s).filter (· < x)).card ≤ tail.length + 1 := by
    rw [htail_len]
    exact card_le_card (filter_subset_filter _ (remFinset_subset s))
  omega

private theorem remRevList_eq_empty_of_symplectic :
    ∀ xs : List ℕ, xs.Pairwise (· > ·) →
      (∀ x ∈ xs, 2 * (xs.filter (· < x)).length ≤ x) → remRevList xs = ∅
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: rest, hpw, hsym => by
    have hpw1 : (y :: rest).Pairwise (· > ·) := (List.pairwise_cons.mp hpw).2
    have hpw2 : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hpw1).2
    have hsym1 : ∀ z ∈ y :: rest, 2 * ((y :: rest).filter (· < z)).length ≤ z := by
      intro z hz
      have hzx : z < x := (List.pairwise_cons.mp hpw).1 z hz
      have hflt : (x :: y :: rest).filter (· < z) = (y :: rest).filter (· < z) := by
        rw [List.filter_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (by
          simp only [decide_eq_true_eq] at h; exact absurd h (not_lt.mpr hzx.le)))]
      rw [← hflt]
      exact hsym z (List.mem_cons_of_mem _ hz)
    have hsym2 : ∀ z ∈ rest, 2 * (rest.filter (· < z)).length ≤ z := by
      intro z hz
      have hzy : z < y := (List.pairwise_cons.mp hpw1).1 z hz
      have hflt : (y :: rest).filter (· < z) = rest.filter (· < z) := by
        rw [List.filter_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (by
          simp only [decide_eq_true_eq] at h; exact absurd h (not_lt.mpr hzy.le)))]
      rw [← hflt]
      exact hsym1 z (List.mem_cons_of_mem _ hz)
    have ih1 := remRevList_eq_empty_of_symplectic (y :: rest) hpw1 hsym1
    have ih2 := remRevList_eq_empty_of_symplectic rest hpw2 hsym2
    have hfx : (x :: y :: rest).filter (· < x) = y :: rest := by
      rw [List.filter_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (by simp at h)),
        List.filter_eq_self.mpr]
      intro z hz; simpa using (List.pairwise_cons.mp hpw).1 z hz
    have hx_le : 2 * (rest.length + 1) ≤ x := by
      have := hsym x List.mem_cons_self
      rwa [hfx, List.length_cons] at this
    rw [remRevList, ih2, card_empty, Nat.sub_zero,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    exact ih1

/-- `redFinset s = s` if and only if `s` is a symplectic finset. -/
theorem redFinset_eq_self_iff (s : Finset ℕ) : redFinset s = s ↔ IsSymplecticFinset s := by
  constructor
  · intro h; rw [← h]; exact isSymplecticFinset_redFinset s
  · intro hs
    suffices hrem : remFinset s = ∅ by simp [redFinset_def, hrem]
    rw [remFinset_def]
    refine remRevList_eq_empty_of_symplectic (s.sort (· ≥ ·)) (sort_ge_pairwise s) fun x hx ↦ ?_
    have hxs : x ∈ s := (mem_sort (· ≥ ·)).mp hx
    obtain ⟨⟨i, hi⟩, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      simpa [range_orderEmbOfFin] using hxs
    have hflt : (s.sort (· ≥ ·)).filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩) =
        ((s.filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩)).sort (· ≥ ·)) := by
      have hpw_l : ((s.sort (· ≥ ·)).filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩)).Pairwise (· > ·) :=
        (sort_ge_pairwise s).filter _
      have hperm : ((s.sort (· ≥ ·)).filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩)).Perm
          ((s.filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩)).sort (· ≥ ·)) := by
        refine List.perm_of_nodup_nodup_toFinset_eq hpw_l.nodup (sort_nodup _ _) ?_
        ext z; simp
      exact eq_of_perm_pairwise_gt hperm hpw_l (sort_ge_pairwise _)
    have hcard : (s.filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩)).card = i := by
      have himg : s.filter (· < s.orderEmbOfFin rfl ⟨i, hi⟩) =
          (Finset.range i).image (fun r : ℕ ↦
            if hr : r < s.card then s.orderEmbOfFin rfl ⟨r, hr⟩ else 0) := by
        ext z
        simp only [mem_filter, mem_image, mem_range]
        constructor
        · intro ⟨hz, hzx⟩
          obtain ⟨⟨r, hr⟩, rfl⟩ : z ∈ Set.range (s.orderEmbOfFin rfl) := by
            simpa [range_orderEmbOfFin] using hz
          have hri : r < i := (s.orderEmbOfFin rfl).lt_iff_lt.mp hzx
          exact ⟨r, hri, by simp [hr]⟩
        · rintro ⟨r, hri, rfl⟩
          have hr := hri.trans hi
          simp only [hr, ↓reduceDIte]
          exact ⟨orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hri)⟩
      rw [himg, card_image_of_injOn, card_range]
      intro a ha b hb hab
      rw [coe_range, Set.mem_Iio] at ha hb
      dsimp only at hab
      simp only [ha.trans hi, hb.trans hi, ↓reduceDIte] at hab
      exact congrArg Fin.val ((s.orderEmbOfFin rfl).injective hab)
    rw [hflt, length_sort, hcard]
    exact hs i hi

/-- For `s ⊆ Finset.range (2 * n)`, `(redFinset s).card + s.card ≤ 2 * n`. -/
theorem card_redFinset_add_card_le_two_mul {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range (2 * n)) :
    (redFinset s).card + s.card ≤ 2 * n := by
  rw [card_redFinset]
  rcases eq_or_ne s.card 0 with h0 | hpos
  · simp [h0]
  have hxs_ne : s.sort (· ≥ ·) ≠ [] := by
    intro h
    have h1 := congrArg List.length h
    simp only [length_sort, List.length_nil] at h1
    exact hpos h1
  obtain ⟨x, rest, hx_eq⟩ := List.exists_cons_of_ne_nil hxs_ne
  have hpw : (x :: rest).Pairwise (· > ·) := hx_eq ▸ sort_ge_pairwise s
  have ⟨hb1, hb2⟩ := two_mul_pred_length_le_add_card_remRevList x rest hpw
  have hlen : s.card = rest.length + 1 := by
    rw [← s.length_sort (· ≥ ·), hx_eq, List.length_cons]
  have hrem : (remFinset s).card = (remRevList (x :: rest)).card := by
    rw [remFinset_def, hx_eq]
  have hle_rem : (remFinset s).card ≤ s.card := card_le_card (remFinset_subset s)
  have hx_lt : x < 2 * n := by
    refine mem_range.mp (hs ((mem_sort (· ≥ ·)).mp ?_))
    rw [hx_eq]; exact List.mem_cons_self
  by_cases hxe : Even x
  · have hxle : x + 2 ≤ 2 * n := by rw [Nat.even_iff] at hxe; omega
    omega
  · have := hb2 hxe
    omega

/-! ### Part 3: Lifting to `TauCeti.BoundedSSYT` -/

/-- The finite set of removed entries of a single-column bounded tableau `T`. -/
@[expose]
def remCol {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) : Finset ℕ :=
  remFinset (toColFinset T)

/-- Definitional formula for `SymplecticTableau.remCol`. -/
theorem remCol_def {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    remCol T = remFinset (toColFinset T) := rfl

/-- The height of the reduced column `redCol T`. -/
@[expose]
def redColLen {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) : ℕ :=
  (redFinset (toColFinset T)).card

/-- Watanabe's symplectic reduction map on a single-column bounded tableau `T`, obtained by
removing `remCol T`. -/
@[expose]
def redCol {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    BoundedSSYT (2 * n) (vertical (redColLen T)) :=
  ofColFinset (redFinset (toColFinset T))
    ((redFinset_subset _).trans (toColFinset_subset_range T)) rfl

/-- The underlying entry finset of `redCol T` is `redFinset (toColFinset T)`. -/
@[simp, grind =]
theorem toColFinset_redCol {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    toColFinset (redCol T) = redFinset (toColFinset T) :=
  toColFinset_ofColFinset _ _ _

/-- The reduced column `redCol T` is always King symplectic (Watanabe Prop. 4.3.6). -/
theorem isSymplectic_redCol {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    IsSymplectic (redCol T) := by
  rw [isSymplectic_iff_isSymplecticFinset, toColFinset_redCol]
  exact isSymplecticFinset_redFinset (toColFinset T)

/-- `redCol T` has the same column entries as `T` if and only if `T` is King symplectic
(Watanabe Prop. 4.3.7). -/
theorem redCol_eq_self_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    toColFinset (redCol T) = toColFinset T ↔ IsSymplectic T := by
  rw [toColFinset_redCol, redFinset_eq_self_iff, isSymplectic_iff_isSymplecticFinset]

/-- `redColLen T = l` if and only if `T` is King symplectic. -/
theorem redColLen_eq_iff {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    redColLen T = l ↔ IsSymplectic T := by
  rw [redColLen, card_redFinset, card_toColFinset]
  have hle : (remFinset (toColFinset T)).card ≤ l := by
    simpa [card_toColFinset T] using card_le_card (remFinset_subset (toColFinset T))
  constructor
  · intro h
    have h0 : remFinset (toColFinset T) = ∅ := card_eq_zero.mp (by omega)
    rw [← redCol_eq_self_iff, toColFinset_redCol, redFinset_def, h0, sdiff_empty]
  · intro h
    have hred := (redCol_eq_self_iff T).mpr h
    rw [toColFinset_redCol, redFinset_def] at hred
    have hdisj : Disjoint (toColFinset T) (remFinset (toColFinset T)) :=
      sdiff_eq_self_iff_disjoint.mp hred
    have h0 : remFinset (toColFinset T) = ∅ :=
      eq_empty_of_forall_notMem fun z hz ↦
        disjoint_left.mp hdisj (remFinset_subset (toColFinset T) hz) hz
    simp [h0]

/-- The reduced column height `redColLen T` satisfies `redColLen T ≤ min l (2 * n - l)`. -/
theorem redColLen_le_min {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    redColLen T ≤ min l (2 * n - l) := by
  rw [le_min_iff, redColLen]
  refine ⟨?_, ?_⟩
  · simpa [card_toColFinset T] using card_le_card (redFinset_subset (toColFinset T))
  · have hle := card_redFinset_add_card_le_two_mul (toColFinset_subset_range T)
    rw [card_toColFinset] at hle
    omega

/-- The number of removed entries `l - redColLen T` is always even. -/
theorem even_sub_redColLen {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    Even (l - redColLen T) := by
  rw [redColLen, card_redFinset, card_toColFinset]
  have hle : (remFinset (toColFinset T)).card ≤ l := by
    simpa [card_toColFinset T] using card_le_card (remFinset_subset (toColFinset T))
  rw [show l - (l - (remFinset (toColFinset T)).card) = (remFinset (toColFinset T)).card by omega]
  exact even_card_remFinset (toColFinset T)

end SymplecticTableau
