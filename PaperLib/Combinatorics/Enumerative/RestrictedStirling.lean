module

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Order.Partition.Finpartition

/-!
# Restricted ($r$-Associated) Stirling Numbers of the Second Kind

This module develops general $r$-associated ($r$-restricted) Stirling numbers of the second kind
$S_r(n, k)$ for all $r, n, k \in \mathbb{N}$, counting partitions of an $n$-element set into $k$
blocks each of cardinality at least $r$ (with $r = 0$ matching `Nat.stirlingSecond n k`).

## Main declarations

- `Nat.stirlingSecondAssoc`, `Nat.stirlingSecondAssoc_def`,
  `Nat.stirlingSecondAssoc_zero_left`, `Nat.stirlingSecondAssoc_zero_zero`,
  `Nat.stirlingSecondAssoc_zero_succ`, `Nat.stirlingSecondAssoc_succ_zero`: definition & boundary.
- `Nat.stirlingSecondAssoc_eq_zero_of_lt_mul`, `Nat.stirlingSecondAssoc_eq_zero_of_lt`,
  `Nat.stirlingSecondAssoc_succ_succ_of_le`, `Nat.stirlingSecondAssoc_add_of_succ`,
  `Nat.stirlingSecondAssoc_one_right_of_le`, `Nat.stirlingSecondAssoc_one_left`,
  `Nat.stirlingSecondAssoc_two_left`, `Nat.stirlingSecondAssoc_mul_factorial`,
  `Nat.stirlingSecondAssoc_mul_eq_factorial_div`: vanishing, recurrences, specializations, and
  boundary closed forms at $n = k r$.
- `Nat.stirlingSecondAssoc_pos`, `Nat.stirlingSecondAssoc_pos_iff`,
  `Nat.stirlingSecondAssoc_self_eq_zero`, `Nat.stirlingSecondAssoc_self_eq_one_iff`,
  `Nat.stirlingSecondAssoc_antitone_left`, `Nat.stirlingSecondAssoc_le_stirlingSecond`:
  positivity criteria, diagonal vanishing, and monotonicity in $r$.
- `Finpartition.card_filter_card_parts_eq_all_ge`,
  `Finpartition.card_filter_card_parts_eq_all_ge_nat`, `Finpartition.card_filter_all_ge`:
  restricted `Finpartition` enumerations.
- `Finset.card_filter_surjective_card_fiber_ge`, `Fintype.card_surjective_card_fiber_ge`,
  `Nat.card_surjective_card_fiber_ge`, `Finset.card_filter_card_fiber_ge`,
  `Finset.card_filter_card_fiber_ge_or_eq_zero`,
  `Finset.card_filter_card_fiber_ge_or_eq_zero_eq_sum_Icc`: fiber-restricted map enumerations.
- `Nat.exists_restrictedStirling_witness`: concrete evaluations and separation witnesses.

## References

* Chijul B. Tripathy, *The Strong Birthday Problem Revisited*, arXiv:2510.26056 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Definition, recurrences, positivity, and specializations of $S_r(n, k)$ -/

namespace Nat

/-- The $r$-associated Stirling number of the second kind $S_r(n, k)$, counting partitions of an
$n$-element set into $k$ nonempty subsets each of cardinality at least $r$ (for $r = 0$,
defined to coincide with the ordinary Stirling number `Nat.stirlingSecond n k`). -/
def stirlingSecondAssoc : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => Nat.stirlingSecond n k
  | _ + 1, 0, 0 => 1
  | _ + 1, 0, _ + 1 => 0
  | _ + 1, _ + 1, 0 => 0
  | r' + 1, n + 1, k + 1 =>
    if n + 1 < (k + 1) * (r' + 1) then 0
    else
      (k + 1) * stirlingSecondAssoc (r' + 1) n (k + 1) +
        n.choose r' * stirlingSecondAssoc (r' + 1) (n - r') k
termination_by _ n _ => n

/-- Pattern-matching characterization of `Nat.stirlingSecondAssoc`. -/
theorem stirlingSecondAssoc_def (r n k : ℕ) :
    stirlingSecondAssoc r n k =
      match r, n, k with
      | 0, n, k => Nat.stirlingSecond n k
      | _ + 1, 0, 0 => 1
      | _ + 1, 0, _ + 1 => 0
      | _ + 1, _ + 1, 0 => 0
      | r' + 1, n + 1, k + 1 =>
        if n + 1 < (k + 1) * (r' + 1) then 0
        else (k + 1) * stirlingSecondAssoc (r' + 1) n (k + 1) +
          n.choose r' * stirlingSecondAssoc (r' + 1) (n - r') k := by
  cases r with
  | zero => rw [stirlingSecondAssoc]
  | succ => cases n <;> cases k <;> rw [stirlingSecondAssoc]

/-- At $r = 0$, `Nat.stirlingSecondAssoc 0 n k` reduces to `Nat.stirlingSecond n k`. -/
@[simp, grind =] theorem stirlingSecondAssoc_zero_left (n k : ℕ) :
    stirlingSecondAssoc 0 n k = Nat.stirlingSecond n k := by rw [stirlingSecondAssoc_def]

/-- Base value $S_r(0, 0) = 1$ for all $r \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingSecondAssoc_zero_zero (r : ℕ) :
    stirlingSecondAssoc r 0 0 = 1 := by cases r <;> simp [stirlingSecondAssoc_def]

/-- Boundary vanishing $S_r(0, k + 1) = 0$ for all $r, k \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingSecondAssoc_zero_succ (r k : ℕ) :
    stirlingSecondAssoc r 0 (k + 1) = 0 := by cases r <;> simp [stirlingSecondAssoc_def]

/-- Boundary vanishing $S_r(n + 1, 0) = 0$ for all $r, n \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingSecondAssoc_succ_zero (r n : ℕ) :
    stirlingSecondAssoc r (n + 1) 0 = 0 := by cases r <;> simp [stirlingSecondAssoc_def]

/-- For $r \ge 1$, the $r$-associated Stirling number $S_r(n, k)$ vanishes whenever $n < k r$. -/
theorem stirlingSecondAssoc_eq_zero_of_lt_mul {r n k : ℕ} (hr : 1 ≤ r) (h : n < k * r) :
    stirlingSecondAssoc r n k = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  cases n <;> cases k <;> try omega
  · simp
  · rw [stirlingSecondAssoc_def]; dsimp only; split_ifs; rfl

/-- The $r$-associated Stirling number $S_r(n, k)$ vanishes whenever $n < k$. -/
theorem stirlingSecondAssoc_eq_zero_of_lt {r n k : ℕ} (h : n < k) :
    stirlingSecondAssoc r n k = 0 := by
  cases r with
  | zero => rw [stirlingSecondAssoc_zero_left]; exact Nat.stirlingSecond_eq_zero_of_lt h
  | succ r' =>
    exact stirlingSecondAssoc_eq_zero_of_lt_mul (Nat.succ_pos r')
      (lt_of_lt_of_le h (Nat.le_mul_of_pos_right k (Nat.succ_pos r')))

/-- Triangular recurrence for $S_r(n + 1, k + 1)$ whenever $r \ge 1$ and $(k + 1) r \le n + 1$. -/
theorem stirlingSecondAssoc_succ_succ_of_le {r n k : ℕ} (hr : 1 ≤ r)
    (h : (k + 1) * r ≤ n + 1) :
    stirlingSecondAssoc r (n + 1) (k + 1) =
      (k + 1) * stirlingSecondAssoc r n (k + 1) +
        n.choose (r - 1) * stirlingSecondAssoc r (n + 1 - r) k := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [stirlingSecondAssoc_def]; dsimp only
  split_ifs with hlt
  · exact absurd h (Nat.not_le_of_gt hlt)
  · rw [Nat.add_sub_cancel, show n + 1 - (r' + 1) = n - r' by omega]

/-- Unconditional shifted recurrence at $n + r$ for $r \ge 1$:
$S_r(n + r, k + 1) = (k + 1) S_r(n + r - 1, k + 1) + \binom{n + r - 1}{r - 1} S_r(n, k)$. -/
theorem stirlingSecondAssoc_add_of_succ {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    stirlingSecondAssoc r (n + r) (k + 1) =
      (k + 1) * stirlingSecondAssoc r (n + r - 1) (k + 1) +
        (n + r - 1).choose (r - 1) * stirlingSecondAssoc r n k := by
  by_cases h : (k + 1) * r ≤ n + r
  · rw [show n + r = (n + r - 1) + 1 by omega, stirlingSecondAssoc_succ_succ_of_le hr (by omega)]
    simp [show n + r - 1 + 1 - r = n by omega]
  · have hlt : n + r < (k + 1) * r := by omega
    rw [stirlingSecondAssoc_eq_zero_of_lt_mul hr hlt,
      stirlingSecondAssoc_eq_zero_of_lt_mul hr (by omega : n + r - 1 < (k + 1) * r),
      stirlingSecondAssoc_eq_zero_of_lt_mul hr (by rw [Nat.succ_mul] at hlt; omega : n < k * r),
      mul_zero, mul_zero, add_zero]

/-- For $r \ge 1$ and $r \le n$, there is a unique partition into $1$ block of size at least $r$:
$S_r(n, 1) = 1$. -/
theorem stirlingSecondAssoc_one_right_of_le {r n : ℕ} (hr : 1 ≤ r) (h : r ≤ n) :
    stirlingSecondAssoc r n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  clear h
  induction m with
  | zero =>
    have hstep := stirlingSecondAssoc_add_of_succ hr 0 0
    simp only [zero_add, one_mul, Nat.choose_self, stirlingSecondAssoc_zero_zero, mul_one] at hstep
    rw [stirlingSecondAssoc_eq_zero_of_lt_mul hr (by omega : r - 1 < 1 * r), zero_add] at hstep
    simpa using hstep
  | succ m ih =>
    have hstep := stirlingSecondAssoc_add_of_succ hr (m + 1) 0
    simp only [stirlingSecondAssoc_succ_zero, mul_zero, add_zero, zero_add, one_mul] at hstep
    rw [hstep, show m + 1 + r - 1 = m + r by omega]
    exact ih

/-- At $r = 1$, $S_1(n, k)$ equals the ordinary Stirling number `Nat.stirlingSecond n k`. -/
theorem stirlingSecondAssoc_one_left (n k : ℕ) :
    stirlingSecondAssoc 1 n k = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases h : (k + 1) * 1 ≤ n + 1
      · rw [stirlingSecondAssoc_succ_succ_of_le le_rfl h, Nat.sub_self, Nat.choose_zero_right,
          Nat.add_sub_cancel, one_mul, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ]
      · rw [stirlingSecondAssoc_eq_zero_of_lt_mul le_rfl (by omega),
          Nat.stirlingSecond_eq_zero_of_lt (by omega)]

/-- At $r = 2$, $S_2(n, k)$ equals `Nat.stirlingSecondAssoc2 n k`. -/
theorem stirlingSecondAssoc_two_left (n k : ℕ) :
    stirlingSecondAssoc 2 n k = Nat.stirlingSecondAssoc2 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases n with _ | _ | n
    · cases k <;> simp
    · cases k with
      | zero => simp
      | succ k =>
        rw [stirlingSecondAssoc_eq_zero_of_lt_mul (by decide) (by omega),
          Nat.stirlingSecondAssoc2_one_succ]
    · cases k with
      | zero => simp
      | succ k =>
        rw [stirlingSecondAssoc_add_of_succ (by decide) n k,
          Nat.stirlingSecondAssoc2_add_two_succ, show n + 2 - 1 = n + 1 by omega,
          show 2 - 1 = 1 by rfl, Nat.choose_one_right, ih (n + 1) (by omega) (k + 1),
          ih n (by omega) k]

/-- Multiplicative boundary identity $S_r(k r, k)\, (r!)^k\, k! = (k r)!$ for all $r \ge 1$ and
$k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc_mul_factorial {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    stirlingSecondAssoc r (k * r) k * (r.factorial ^ k * k.factorial) = (k * r).factorial := by
  induction k with | zero => simp | succ k ih =>
    have hstep : stirlingSecondAssoc r ((k + 1) * r) (k + 1) =
        ((k + 1) * r - 1).choose (r - 1) * stirlingSecondAssoc r (k * r) k := by
      rw [Nat.succ_mul, stirlingSecondAssoc_add_of_succ hr (k * r) k,
        stirlingSecondAssoc_eq_zero_of_lt_mul hr
          (by rw [Nat.succ_mul]; omega : k * r + r - 1 < (k + 1) * r), mul_zero, zero_add]
    have hkr_pos : 0 < (k + 1) * r := Nat.mul_pos (Nat.succ_pos k) hr
    have hchoose := Nat.choose_mul_factorial_mul_factorial
      (Nat.sub_le_sub_right (Nat.le_mul_of_pos_left r (Nat.succ_pos k)) 1)
    rw [show (k + 1) * r - 1 - (r - 1) = k * r by rw [Nat.succ_mul]; omega] at hchoose
    have hfac_r := (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
    have hfac_kr := (Nat.mul_factorial_pred hkr_pos.ne').symm
    have hr_pow : r.factorial ^ (k + 1) = r * (r - 1).factorial * r.factorial ^ k := by
      rw [pow_succ', ← hfac_r]
    have halg : ((k + 1) * r - 1).choose (r - 1) * stirlingSecondAssoc r (k * r) k *
          (r.factorial ^ (k + 1) * (k + 1).factorial) = ((k + 1) * r) *
          (((k + 1) * r - 1).choose (r - 1) * (r - 1).factorial *
            (stirlingSecondAssoc r (k * r) k * (r.factorial ^ k * k.factorial))) := by
      rw [hr_pow, Nat.factorial_succ]; ring
    rw [hstep, halg, ih, hchoose, hfac_kr]

/-- Exact closed form $S_r(k r, k) = (k r)! / ((r!)^k\, k!)$ for all $r \ge 1$ and
$k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc_mul_eq_factorial_div {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    stirlingSecondAssoc r (k * r) k = (k * r).factorial / (r.factorial ^ k * k.factorial) := by
  rw [← stirlingSecondAssoc_mul_factorial hr k,
    Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos r.factorial_pos k) k.factorial_pos)]

/-- For $r \ge 1$, $k \ge 1$, and $k r \le n$, the $r$-associated Stirling number $S_r(n, k)$ is
strictly positive. -/
theorem stirlingSecondAssoc_pos {r n k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (h : k * r ≤ n) :
    0 < stirlingSecondAssoc r n k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' generalizing n with
  | zero => rw [zero_add, stirlingSecondAssoc_one_right_of_le hr (by simpa using h)]; decide
  | succ k' ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by nlinarith : r ≤ n)
    rw [stirlingSecondAssoc_add_of_succ hr m (k' + 1)]
    have hm : (k' + 1) * r ≤ m := by rw [Nat.succ_mul] at h; omega
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.choose_pos (by omega)) (ih (by omega) hm))

/-- Exact positivity criterion for $r \ge 1$: $S_r(n, k) > 0$ if and only if either
$(n, k) = (0, 0)$ or $1 \le k$ and $k r \le n$. -/
theorem stirlingSecondAssoc_pos_iff {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    0 < stirlingSecondAssoc r n k ↔ (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k * r ≤ n) := by
  constructor
  · intro h; cases k with
    | zero => cases n with | zero => exact Or.inl ⟨rfl, rfl⟩ | succ n => simp at h
    | succ k =>
      refine Or.inr ⟨Nat.succ_pos k, ?_⟩
      by_contra hlt; rw [stirlingSecondAssoc_eq_zero_of_lt_mul hr (by omega)] at h
      exact Nat.lt_irrefl 0 h
  · rintro (⟨rfl, rfl⟩ | ⟨hk, hkr⟩); · simp
    · exact stirlingSecondAssoc_pos hr hk hkr

/-- Diagonal vanishing $S_r(n, n) = 0$ for all $r \ge 2$ and $n \ge 1$. -/
theorem stirlingSecondAssoc_self_eq_zero {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    stirlingSecondAssoc r n n = 0 :=
  stirlingSecondAssoc_eq_zero_of_lt_mul (by omega) (by nlinarith)

/-- Exact diagonal characterization for $r \ge 1$: $S_r(n, n) = 1$ if and only if $n = 0$ or
$r = 1$. -/
theorem stirlingSecondAssoc_self_eq_one_iff {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    stirlingSecondAssoc r n n = 1 ↔ n = 0 ∨ r = 1 := by
  constructor
  · intro h; cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      right; by_contra hrne
      rw [stirlingSecondAssoc_self_eq_zero (by omega) (Nat.succ_pos n)] at h; exact zero_ne_one h
  · rintro (rfl | rfl); · simp
    · rw [stirlingSecondAssoc_one_left, Nat.stirlingSecond_self]

end Nat

/-! ### Enumeration of block-size-restricted finite set partitions -/

namespace Finpartition
section RestrictedSetPartitions

variable {α : Type*} [DecidableEq α]

@[simps]
private def adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s) (C : Finset α)
    (hC : C ∈ Q.parts) : Finpartition (insert a s) where
  parts := insert (insert a C) (Q.parts.erase C)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨Q.disjoint.subset (Finset.coe_subset.2 (Finset.erase_subset C Q.parts)),
      fun D hD _ ↦ ?_⟩
    obtain ⟨hDC, hDQ⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hD)
    exact Finset.disjoint_insert_left.2 ⟨fun ha' ↦ ha (Q.le hDQ ha'), Q.disjoint hC hDQ hDC.symm⟩
  sup_parts := calc
    (insert (insert a C) (Q.parts.erase C)).sup id
        = insert a C ⊔ (Q.parts.erase C).sup id := Finset.sup_insert
    _ = insert a (C ⊔ (Q.parts.erase C).sup id) := Finset.insert_union a C _
    _ = insert a ((insert C (Q.parts.erase C)).sup id) := by rw [Finset.sup_insert]; rfl
    _ = insert a s := by rw [Finset.insert_erase hC, Q.sup_parts]
  bot_notMem := by
    rw [Finset.mem_insert]; rintro (h | h)
    exacts [(Finset.insert_nonempty a C).ne_empty h.symm,
      Q.bot_notMem (Finset.mem_of_mem_erase h)]

private lemma card_parts_adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : #(adjoinElem ha Q C hC).parts = #Q.parts := by
  have hnotMem : insert a C ∉ Q.parts.erase C := fun h ↦
    ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a C))
  rw [adjoinElem_parts, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hC]

private lemma part_adjoinElem_self {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) : (adjoinElem ha Q C hC).part a = insert a C :=
  part_eq_of_mem _ (by rw [adjoinElem_parts]; exact Finset.mem_insert_self _ _)
    (Finset.mem_insert_self a C)

private lemma insert_inter_eq_of_subset {s t : Finset α} {a : α} (ha : a ∉ s) (ht : t ⊆ s) :
    insert a t ∩ s = t := Finset.ext fun x ↦ by
  simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hxs⟩ ↦ hx.resolve_left fun h ↦ ha (h ▸ hxs), fun hxt ↦ ⟨Or.inr hxt, ht hxt⟩⟩

private lemma restrict_adjoinElem {s : Finset α} {a : α} (ha : a ∉ s) (Q : Finpartition s)
    (C : Finset α) (hC : C ∈ Q.parts) :
    (adjoinElem ha Q C hC).restrict (Finset.subset_insert a s) = Q := by
  ext B; rw [parts_restrict, adjoinElem_parts, Finset.image_insert]
  have herase : (Q.parts.erase C).image (· ⊓ s) = Q.parts.erase C :=
    (Finset.image_congr fun D hD ↦
      Finset.inter_eq_left.2 (Q.le (Finset.mem_of_mem_erase hD))).trans Finset.image_id
  rw [show insert a C ⊓ s = C from insert_inter_eq_of_subset ha (Q.le hC), herase,
    Finset.insert_erase hC, Finset.erase_eq_of_notMem Q.bot_notMem]

private lemma part_eq_insert_inter {s : Finset α} {a : α} (P : Finpartition (insert a s)) :
    P.part a = insert a (P.part a ∩ s) := Finset.ext fun x ↦ by
  simp only [Finset.mem_insert, Finset.mem_inter]
  exact ⟨fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).imp id fun hxs ↦ ⟨hx, hxs⟩,
    by rintro (rfl | ⟨hx, _⟩); exacts [P.mem_part (Finset.mem_insert_self x s), hx]⟩

private lemma parts_restrict_subset_insert {s : Finset α} {a : α}
    (P : Finpartition (insert a s)) (hPne : P.part a ≠ {a}) :
    (P.restrict (Finset.subset_insert a s)).parts =
      insert (P.part a ∩ s) (P.parts.erase (P.part a)) := by
  have ha_part := P.mem_part (Finset.mem_insert_self a s)
  have hPa_mem := P.part_mem.2 (Finset.mem_insert_self a s)
  have hC_ne : P.part a ∩ s ≠ ∅ := fun hC0 ↦ hPne <| Finset.ext fun x ↦ by
    simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ (Finset.mem_insert.1 (P.part_subset a hx)).resolve_right fun hxs ↦
      Finset.notMem_empty x (hC0 ▸ Finset.mem_inter.2 ⟨hx, hxs⟩), fun hxa ↦ hxa ▸ ha_part⟩
  have hsubD : ∀ {D : Finset α}, D ∈ P.parts → D ≠ P.part a → D ⊆ s := fun hD hDne x hx ↦
    (Finset.mem_insert.1 (P.le hD hx)).resolve_left fun hxa ↦
      hDne (P.eq_of_mem_parts hD hPa_mem (hxa ▸ hx) ha_part)
  ext B; simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty,
    Finset.mem_insert]
  refine ⟨fun ⟨_, D, hD, hDB⟩ ↦ ?_, fun hB ↦ ?_⟩
  · subst hDB; rcases eq_or_ne D (P.part a) with rfl | hDne
    · exact Or.inl rfl
    · change D ∩ s = P.part a ∩ s ∨ D ∩ s ≠ P.part a ∧ D ∩ s ∈ P.parts
      rw [Finset.inter_eq_left.2 (hsubD hD hDne)]; exact Or.inr ⟨hDne, hD⟩
  · rcases hB with rfl | ⟨hBne, hB⟩
    exacts [⟨hC_ne, P.part a, hPa_mem, rfl⟩,
      ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hsubD hB hBne)⟩]

private lemma card_filter_part_eq_insert_all_ge {s t : Finset α} {a : α} (ha : a ∉ s)
    (ht : t ⊆ s) {r : ℕ} (htr : r ≤ #(insert a t)) (k : ℕ) :
    #{P : Finpartition (insert a s) |
        (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ P.part a = insert a t} =
      #{Q : Finpartition (s \ t) | #Q.parts = k ∧ ∀ B ∈ Q.parts, r ≤ #B} := by
  symm
  have hdisj : Disjoint (s \ t) (insert a t) :=
    Finset.disjoint_insert_right.2 ⟨fun h ↦ ha (Finset.sdiff_subset h), Finset.sdiff_disjoint⟩
  have hsup : (s \ t) ⊔ insert a t = insert a s := by
    rw [Finset.union_insert, Finset.sdiff_union_of_subset ht]
  have hsub : s \ t ≤ insert a s := Finset.sdiff_subset.trans (Finset.subset_insert a s)
  let extT : Finpartition (s \ t) → Finpartition (insert a s) := fun Q ↦
    Q.extend (Finset.insert_nonempty a t).ne_empty hdisj hsup
  refine Finset.card_bij (fun Q _ ↦ extT Q) (fun Q hQ ↦ ?_)
    (fun Q₁ _ Q₂ _ hEq ↦ (restrict_extend Q₁ _ hdisj hsup).symm.trans
      ((congrArg (fun P ↦ P.restrict hsub) hEq).trans (restrict_extend Q₂ _ hdisj hsup)))
    fun P hP ↦ ?_
  · obtain ⟨hQcard, hQge⟩ := (Finset.mem_filter.1 hQ).2
    have hge : ∀ B ∈ (extT Q).parts, r ≤ #B := fun B hB ↦ by
      rw [extend_parts, Finset.mem_insert] at hB; rcases hB with rfl | hB; exacts [htr, hQge B hB]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ⟨⟨(card_extend Q (insert a t) (insert a s)).trans (by omega), hge⟩,
        part_eq_of_mem _ (by rw [extend_parts]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_self a t)⟩
  · obtain ⟨⟨hPcard, hPge⟩, hPa⟩ := (Finset.mem_filter.1 hP).2
    have hPa_mem : insert a t ∈ P.parts := hPa ▸ P.part_mem.2 (Finset.mem_insert_self a s)
    have hDst : ∀ {D : Finset α}, D ∈ P.parts → D ≠ insert a t → D ⊆ s \ t := fun hD hDne x hxD ↦ by
      have hxnot := Finset.disjoint_left.1 (P.disjoint hD hPa_mem hDne) hxD
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_insert.1 (P.le hD hxD)).resolve_left
        (fun h ↦ hxnot (h ▸ Finset.mem_insert_self a t)),
        fun h ↦ hxnot (Finset.mem_insert_of_mem h)⟩
    have hQparts : (P.restrict hsub).parts = P.parts.erase (insert a t) := Finset.ext fun B ↦ by
      simp only [parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty]
      refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDst hB hBne)⟩⟩
      rintro ⟨hBne, D, hD, rfl⟩; rcases eq_or_ne D (insert a t) with rfl | hDne
      · refine absurd (Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_) hBne
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hx).1 with rfl | hxt
        exacts [ha (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1,
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).2 hxt]
      · change D ∩ (s \ t) ≠ insert a t ∧ D ∩ (s \ t) ∈ P.parts
        rw [Finset.inter_eq_left.2 (hDst hD hDne)]; exact ⟨hDne, hD⟩
    refine ⟨P.restrict hsub, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finpartition.ext (by simp only [extT, extend_parts, hQparts, Finset.insert_erase hPa_mem])⟩
    rw [hQparts]; exact ⟨by have hc := Finset.card_erase_add_one hPa_mem; omega,
      fun B hB ↦ hPge B (Finset.mem_of_mem_erase hB)⟩

private lemma card_filter_adjoin_all_ge {s : Finset α} {a : α} (ha : a ∉ s)
    {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    #{P : Finpartition (insert a s) |
        (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ r < #(P.part a)} =
      (k + 1) * #{Q : Finpartition s | #Q.parts = k + 1 ∧ ∀ B ∈ Q.parts, r ≤ #B} := by
  let S₀ : Finset (Finpartition s) := {Q | #Q.parts = k + 1 ∧ ∀ B ∈ Q.parts, r ≤ #B}
  have hsigma_card : #(S₀.sigma fun Q ↦ Q.parts) = (k + 1) * #S₀ := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun Q hQ ↦ (Finset.mem_filter.1 hQ).2.1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsigma_card]; symm
  refine Finset.card_bij (fun p hp ↦ adjoinElem ha p.1 p.2 (Finset.mem_sigma.1 hp).2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.1 hp; obtain ⟨hQcard, hQge⟩ := (Finset.mem_filter.1 hp1).2
    have haC : a ∉ p.2 := fun h ↦ ha (p.1.le hp2 h)
    have hge : ∀ B ∈ (adjoinElem ha p.1 p.2 hp2).parts, r ≤ #B := fun B hB ↦ by
      rw [adjoinElem_parts, Finset.mem_insert] at hB
      rcases hB with rfl | hB
      · rw [Finset.card_insert_of_notMem haC]; exact Nat.le_succ_of_le (hQge p.2 hp2)
      · exact hQge B (Finset.mem_of_mem_erase hB)
    have hgt : r < #((adjoinElem ha p.1 p.2 hp2).part a) := by
      rw [part_adjoinElem_self ha p.1 p.2 hp2, Finset.card_insert_of_notMem haC]
      exact Nat.lt_succ_of_le (hQge p.2 hp2)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ⟨⟨(card_parts_adjoinElem ha p.1 p.2 hp2).trans hQcard, hge⟩, hgt⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    obtain ⟨_, hc₁⟩ := Finset.mem_sigma.1 hp₁; obtain ⟨_, hc₂⟩ := Finset.mem_sigma.1 hp₂
    have hQ : p₁.1 = p₂.1 := (restrict_adjoinElem ha p₁.1 p₁.2 hc₁).symm.trans
      ((congrArg (fun P ↦ P.restrict (Finset.subset_insert a s)) hEq).trans
        (restrict_adjoinElem ha p₂.1 p₂.2 hc₂))
    have hC : p₁.2 = p₂.2 := by
      have ha₁ : a ∉ p₁.2 := fun h ↦ ha (p₁.1.le hc₁ h)
      have ha₂ : a ∉ p₂.2 := fun h ↦ ha (p₂.1.le hc₂ h)
      simpa [part_adjoinElem_self, Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
        congrArg (fun P ↦ (P.part a).erase a) hEq
    exact Sigma.ext hQ (heq_of_eq hC)
  · intro P hP
    obtain ⟨⟨hPcard, hPge⟩, hgt⟩ := (Finset.mem_filter.1 hP).2
    have hPne : P.part a ≠ {a} := fun h ↦ by
      have hc : #(P.part a) = 1 := by rw [h, Finset.card_singleton]
      omega
    let Q := P.restrict (Finset.subset_insert a s); let C := P.part a ∩ s
    have hPa_mem := P.part_mem.2 (Finset.mem_insert_self a s)
    have hC_ins : insert a C = P.part a := (part_eq_insert_inter P).symm
    have hQ_parts := parts_restrict_subset_insert P hPne
    have hC_mem : C ∈ Q.parts := hQ_parts ▸ Finset.mem_insert_self C _
    have hC_notMem : C ∉ P.parts.erase (P.part a) := fun hCm ↦ by
      obtain ⟨hC_ne_Pa, hC_in_P⟩ := Finset.mem_erase.1 hCm
      obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hC_mem
      exact hC_ne_Pa (P.eq_of_mem_parts hC_in_P hPa_mem hxC (Finset.inter_subset_left hxC))
    have hQcard : #Q.parts = k + 1 := by
      rw [hQ_parts, Finset.card_insert_of_notMem hC_notMem,
        Finset.card_erase_add_one hPa_mem, hPcard]
    have hQge : ∀ B ∈ Q.parts, r ≤ #B := fun B hB ↦ by
      rw [hQ_parts, Finset.mem_insert] at hB; rcases hB with rfl | hB
      · have hcardC : #(P.part a) = #(P.part a ∩ s) + 1 := by
          rw [← Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_inter.1 h).2),
            ← part_eq_insert_inter P]
        omega
      · exact hPge B (Finset.mem_of_mem_erase hB)
    exact ⟨⟨Q, C⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hQcard, hQge⟩,
      hC_mem⟩, Finpartition.ext <| by
        rw [adjoinElem_parts, hC_ins, hQ_parts, Finset.erase_insert hC_notMem,
          Finset.insert_erase hPa_mem]⟩

private lemma card_filter_eq_r_all_ge {s : Finset α} {a : α} (ha : a ∉ s) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) (ih : ∀ t ∈ s.powersetCard (r - 1),
      #{Q : Finpartition (s \ t) | #Q.parts = k ∧ ∀ B ∈ Q.parts, r ≤ #B} =
        Nat.stirlingSecondAssoc r (#s - (r - 1)) k) :
    #{P : Finpartition (insert a s) |
        (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ ¬r < #(P.part a)} =
      (#s).choose (r - 1) * Nat.stirlingSecondAssoc r (#s - (r - 1)) k := by
  let G : Finset (Finpartition (insert a s)) :=
    {P | (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ ¬r < #(P.part a)}
  have hmaps : ∀ P ∈ G, P.part a ∩ s ∈ s.powersetCard (r - 1) := fun P hP ↦ by
    obtain ⟨⟨_, hPge⟩, hnotgt⟩ := (Finset.mem_filter.1 hP).2
    have hPa_card :=
      le_antisymm (Nat.not_lt.1 hnotgt) (hPge _ (P.part_mem.2 (Finset.mem_insert_self a s)))
    have hcard := congrArg Finset.card (part_eq_insert_inter P)
    rw [hPa_card, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_inter.1 h).2)] at hcard
    exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ t ∈ s.powersetCard (r - 1),
      #{P ∈ G | P.part a ∩ s = t} = Nat.stirlingSecondAssoc r (#s - (r - 1)) k := fun t ht ↦ by
    obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.1 ht
    have hcard_ins : #(insert a t) = r := by
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (hts h)), htcard]; omega
    have hfilt_eq : G.filter (fun P ↦ P.part a ∩ s = t) =
        Finset.univ.filter (fun P : Finpartition (insert a s) ↦
          (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ P.part a = insert a t) := by
      ext P; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hP, _⟩, hinter⟩ ↦ ⟨hP, hinter ▸ part_eq_insert_inter P⟩,
        fun ⟨hP, hpart⟩ ↦ ⟨⟨hP, by rw [hpart, hcard_ins]; exact Nat.lt_irrefl r⟩,
          hpart ▸ insert_inter_eq_of_subset ha hts⟩⟩
    rw [hfilt_eq, card_filter_part_eq_insert_all_ge ha hts hcard_ins.ge k, ih t ht]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- For $r \ge 1$, the number of finite set partitions of `s` into `k` blocks each of cardinality
at least `r` equals the $r$-associated Stirling number `Nat.stirlingSecondAssoc r (#s) k`. -/
theorem card_filter_card_parts_eq_all_ge (s : Finset α) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    #{P : Finpartition s | #P.parts = k ∧ ∀ B ∈ P.parts, r ≤ #B} =
      Nat.stirlingSecondAssoc r (#s) k := by
  suffices h : ∀ (n : ℕ) (s : Finset α) (k : ℕ), #s = n →
      #{P : Finpartition s | #P.parts = k ∧ ∀ B ∈ P.parts, r ≤ #B} =
        Nat.stirlingSecondAssoc r n k from h (#s) s k rfl
  intro n; refine Nat.strong_induction_on n fun n ih s k hs ↦ ?_
  cases n with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hs
    have : Unique (Finpartition (∅ : Finset α)) := Finset.bot_eq_empty ▸ inferInstance
    cases k with
    | zero =>
      rw [(by ext P; simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)] :
          ({P : Finpartition (∅ : Finset α) | #P.parts = 0 ∧ ∀ B ∈ P.parts, r ≤ #B} :
            Finset _) = Finset.univ),
        Finset.card_univ, Fintype.card_unique, Nat.stirlingSecondAssoc_zero_zero]
    | succ k =>
      rw [(by ext P; simp [parts_eq_empty_iff.2 (rfl : (∅ : Finset α) = ⊥)] :
          ({P : Finpartition (∅ : Finset α) | #P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B} :
            Finset _) = ∅), Finset.card_empty, Nat.stirlingSecondAssoc_zero_succ]
  | succ m =>
    obtain ⟨a, ha_s⟩ := Finset.card_pos.1 (by omega : 0 < #s)
    set s' := s.erase a with hs'_def; have ha : a ∉ s' := Finset.notMem_erase a s
    have hs'_card : #s' = m := by
      have hc := Finset.card_erase_add_one ha_s; rw [← hs'_def] at hc; omega
    rw [← Finset.insert_erase ha_s, ← hs'_def]
    cases k with
    | zero =>
      rw [Nat.stirlingSecondAssoc_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun P _ hP ↦ (P.parts_nonempty (Finset.insert_nonempty a s').ne_empty).ne_empty
        (Finset.card_eq_zero.1 hP.1)
    | succ k =>
      by_cases hlt : m + 1 < (k + 1) * r
      · rw [Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr hlt, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro P _ hP
        have hsum : (k + 1) * r ≤ #(insert a s') := calc
          (k + 1) * r = ∑ _B ∈ P.parts, r := by rw [Finset.sum_const, smul_eq_mul, hP.1]
          _ ≤ ∑ B ∈ P.parts, #B := Finset.sum_le_sum fun B hB ↦ hP.2 B hB
          _ = #(insert a s') := P.sum_card_parts
        rw [Finset.card_insert_of_notMem ha, hs'_card] at hsum; omega
      · rw [Nat.stirlingSecondAssoc_succ_succ_of_le hr (Nat.not_lt.1 hlt)]
        let F : Finset (Finpartition (insert a s')) :=
          {P | #P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B}
        rw [← Finset.card_filter_add_card_filter_not (s := F) (fun P ↦ r < #(P.part a))]
        have hpart1 : #{P ∈ F | r < #(P.part a)} =
            (k + 1) * Nat.stirlingSecondAssoc r m (k + 1) := by
          rw [show F.filter (fun P ↦ r < #(P.part a)) = Finset.univ.filter
              (fun P : Finpartition (insert a s') ↦
                (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ r < #(P.part a)) from by
            ext P; simp [F], card_filter_adjoin_all_ge ha hr k,
            ih m (Nat.lt_succ_self m) s' (k + 1) hs'_card]
        have hpart2 : #{P ∈ F | ¬r < #(P.part a)} =
            m.choose (r - 1) * Nat.stirlingSecondAssoc r (m + 1 - r) k := by
          have hih : ∀ t ∈ s'.powersetCard (r - 1),
              #{Q : Finpartition (s' \ t) | #Q.parts = k ∧ ∀ B ∈ Q.parts, r ≤ #B} =
                Nat.stirlingSecondAssoc r (#s' - (r - 1)) k := fun t ht ↦ by
            obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.1 ht
            exact ih (#s' - (r - 1)) (by omega) (s' \ t) k
              (by rw [Finset.card_sdiff_of_subset hts, htcard])
          rw [show F.filter (fun P ↦ ¬r < #(P.part a)) = Finset.univ.filter
              (fun P : Finpartition (insert a s') ↦
                (#P.parts = k + 1 ∧ ∀ B ∈ P.parts, r ≤ #B) ∧ ¬r < #(P.part a)) from by
            ext P; simp [F], card_filter_eq_r_all_ge ha hr k hih, hs'_card,
            show m - (r - 1) = m + 1 - r by omega]
        rw [hpart1, hpart2]

/-- General-$r$ form of `Finpartition.card_filter_card_parts_eq_all_ge` valid for all
$r \in \mathbb{N}$ (at $r = 0$, every block of a `Finpartition` is nonempty and hence satisfies
$0 \le |B|$). -/
theorem card_filter_card_parts_eq_all_ge_nat (s : Finset α) (r k : ℕ) :
    #{P : Finpartition s | #P.parts = k ∧ ∀ B ∈ P.parts, r ≤ #B} =
      Nat.stirlingSecondAssoc r (#s) k := by
  cases r with
  | zero =>
    rw [Nat.stirlingSecondAssoc_zero_left, ← card_filter_card_parts_eq s k]; congr 1; ext P; simp
  | succ r' => exact card_filter_card_parts_eq_all_ge s (Nat.succ_pos r') k

/-- For $r \ge 1$, the total number of finite set partitions of `s` whose blocks all have
cardinality at least `r` equals $\sum_{k=0}^{\lfloor |s| / r \rfloor} S_r(|s|, k)$. -/
theorem card_filter_all_ge (s : Finset α) {r : ℕ} (hr : 1 ≤ r) :
    #{P : Finpartition s | ∀ B ∈ P.parts, r ≤ #B} =
      ∑ k ∈ Finset.range (#s / r + 1), Nat.stirlingSecondAssoc r (#s) k := by
  let F : Finset (Finpartition s) := {P | ∀ B ∈ P.parts, r ≤ #B}
  have hmaps : ∀ P ∈ F, #P.parts ∈ Finset.range (#s / r + 1) := fun P hP ↦ by
    have hmul : #P.parts * r ≤ #s := calc
      #P.parts * r = ∑ _B ∈ P.parts, r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ P.parts, #B := Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.1 hP).2 B hB
      _ = #s := P.sum_card_parts
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hr).2 hmul))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← card_filter_card_parts_eq_all_ge s hr k]
  congr 1; ext P; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

end RestrictedSetPartitions
end Finpartition

namespace Nat

/-- Monotonicity in the block lower bound: $r_1 \le r_2 \implies S_{r_2}(n, k) \le S_{r_1}(n, k)$
for all $n, k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc_antitone_left (n k : ℕ) :
    Antitone (fun r ↦ stirlingSecondAssoc r n k) := by
  intro r₁ r₂ hr
  have h1 := Finpartition.card_filter_card_parts_eq_all_ge_nat (Finset.univ : Finset (Fin n)) r₁ k
  have h2 := Finpartition.card_filter_card_parts_eq_all_ge_nat (Finset.univ : Finset (Fin n)) r₂ k
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2; dsimp only; rw [← h1, ← h2]
  refine Finset.card_le_card fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact ⟨hP.1, fun B hB ↦ hr.trans (hP.2 B hB)⟩

/-- Pointwise comparison $S_r(n, k) \le \genfrac{\{}{\}}{0pt}{}{n}{k}$ for all
$r, n, k \in \mathbb{N}$. -/
theorem stirlingSecondAssoc_le_stirlingSecond (r n k : ℕ) :
    stirlingSecondAssoc r n k ≤ Nat.stirlingSecond n k :=
  (stirlingSecondAssoc_antitone_left n k (Nat.zero_le r)).trans_eq
    (stirlingSecondAssoc_zero_left n k)

end Nat

/-! ### Enumeration of finite maps with restricted fiber cardinalities -/

section RestrictedMaps

@[simps]
private def fiberFinpartition {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Surjective f) : Finpartition (Finset.univ : Finset α) where
  parts := Finset.univ.image fun b : β ↦ Finset.univ.filter (fun x ↦ f x = b)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ ↦
      hne (by rw [((Finset.mem_filter.1 hx₁).2).symm.trans (Finset.mem_filter.1 hx₂).2])
  sup_parts := Finset.ext fun x ↦ by
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
      Finset.mem_filter, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨f x, rfl⟩⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨b, -, hemp⟩; obtain ⟨x, rfl⟩ := hf b
    exact Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ x, (rfl : f x = f x)⟩) hemp

private noncomputable def surjectiveFiberGeEquivSigmaFinpartition {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (r : ℕ) :
    (Σ P : {P : Finpartition (Finset.univ : Finset α) //
        #P.parts = Fintype.card β ∧ ∀ B ∈ P.parts, r ≤ #B},
      (P.val.parts ≃ β)) ≃
      {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} := by
  refine Equiv.ofBijective (fun p ↦
    ⟨fun x ↦ p.2 ⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩, ?_, ?_⟩) ⟨?_, ?_⟩
  · intro b; obtain ⟨x, hx⟩ := p.1.val.nonempty_of_mem_parts (p.2.symm b).property
    refine ⟨x, ?_⟩; dsimp only
    rw [show (⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩ : p.1.val.parts) = p.2.symm b
      from Subtype.ext (p.1.val.part_eq_of_mem (p.2.symm b).property hx), Equiv.apply_symm_apply]
  · intro b
    rw [show Finset.univ.filter (fun x : α ↦
        p.2 ⟨p.1.val.part x, p.1.val.part_mem.2 (Finset.mem_univ x)⟩ = b) = (p.2.symm b).val from by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← p.2.eq_symm_apply, Subtype.ext_iff, p.1.val.part_eq_iff_mem (p.2.symm b).property]]
    exact p.1.property.2 _ (p.2.symm b).property
  · rintro ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ hEq; have hfeq := congrFun (congrArg Subtype.val hEq)
    have hP : p₁ = p₂ := Subtype.ext <| Finpartition.ext_of_part fun a _ ↦ Finset.ext fun y ↦ by
      rw [p₁.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a),
        p₂.val.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ a)]
      exact ⟨fun hp ↦ congrArg Subtype.val <| e₂.injective <|
          (hfeq y).symm.trans ((congrArg e₁ (Subtype.ext hp)).trans (hfeq a)),
        fun hp ↦ congrArg Subtype.val <| e₁.injective <|
          (hfeq y).trans ((congrArg e₂ (Subtype.ext hp)).trans (hfeq a).symm)⟩
    subst hP; refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun C ↦ ?_))
    obtain ⟨x, hx⟩ := p₁.val.nonempty_of_mem_parts C.property
    simpa [show (⟨p₁.val.part x, p₁.val.part_mem.2 (Finset.mem_univ x)⟩ : p₁.val.parts) = C
      from Subtype.ext (p₁.val.part_eq_of_mem C.property hx)] using hfeq x
  · rintro ⟨f, hf, hge⟩; let P := fiberFinpartition f hf
    let fib : β → Finset α := fun b ↦ Finset.univ.filter (fun x ↦ f x = b)
    have hinj : Function.Injective fib := fun b₁ b₂ h ↦ by
      obtain ⟨x, rfl⟩ := hf b₁
      have hx : x ∈ fib (f x) := Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩
      rw [h] at hx; exact (Finset.mem_filter.1 hx).2
    have hPcard : #P.parts = Fintype.card β := by
      rw [fiberFinpartition_parts, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hPge : ∀ B ∈ P.parts, r ≤ #B := fun B hB ↦ by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (fiberFinpartition_parts f hf ▸ hB); exact hge b
    let g : β → P.parts := fun b ↦
      ⟨fib b, by rw [fiberFinpartition_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    have hg_bij : Function.Bijective g := ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨C, hC⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (fiberFinpartition_parts f hf ▸ hC)
        exact ⟨b, rfl⟩⟩
    refine ⟨⟨⟨P, hPcard, hPge⟩, (Equiv.ofBijective g hg_bij).symm⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    dsimp only
    rw [show (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = g (f x) from
      Subtype.ext (P.part_eq_of_mem (g (f x)).property
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩))]
    exact (Equiv.ofBijective g hg_bij).symm_apply_apply (f x)

/-- For $r \ge 1$, the number of surjective maps `f : α → β` between finite types whose fibers
all have cardinality at least `r` equals
`(Fintype.card β).factorial * Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β)`. -/
theorem Finset.card_filter_surjective_card_fiber_ge {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ} (hr : 1 ≤ r) :
    #{f : α → β | Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} =
      (Fintype.card β).factorial *
        Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β) := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (surjectiveFiberGeEquivSigmaFinpartition r),
    Fintype.card_sigma]
  have hfib : ∀ P : {P : Finpartition (Finset.univ : Finset α) //
        #P.parts = Fintype.card β ∧ ∀ B ∈ P.parts, r ≤ #B},
      Fintype.card (P.val.parts ≃ β) = (Fintype.card β).factorial := fun P ↦ by
    have hc : Fintype.card P.val.parts = Fintype.card β :=
        (Fintype.card_coe P.val.parts).trans P.property.1
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), hc]
  rw [Finset.sum_congr rfl fun _ _ ↦ hfib _, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]
  congr 1
  have hpart := Finpartition.card_filter_card_parts_eq_all_ge (Finset.univ : Finset α) hr
    (Fintype.card β)
  rw [Finset.card_univ] at hpart; rw [← hpart, ← Fintype.card_subtype]

/-- Cardinality of the subtype of surjective maps `f : α → β` with all fiber sizes at least
`r ≥ 1`. -/
theorem Fintype.card_surjective_card_fiber_ge {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {r : ℕ} (hr : 1 ≤ r)
    [Fintype {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}}] :
    Fintype.card {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} =
      (Fintype.card β).factorial *
        Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β) := by
  classical
  rw [show Fintype.card {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} =
      #{f : α → β | Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} from by
    rw [← Fintype.card_subtype], Finset.card_filter_surjective_card_fiber_ge hr]

/-- For finite types `α` and `β` and $r \ge 1$, `Nat.card` of the subtype of surjective maps
`f : α → β` whose fibers all satisfy `r ≤ Nat.card {a : α // f a = b}` equals
`(Nat.card β).factorial * Nat.stirlingSecondAssoc r (Nat.card α) (Nat.card β)`. -/
theorem Nat.card_surjective_card_fiber_ge {α β : Type*} [Finite α] [Finite β] {r : ℕ}
    (hr : 1 ≤ r) :
    Nat.card {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ Nat.card {a : α // f a = b}} =
      (Nat.card β).factorial * Nat.stirlingSecondAssoc r (Nat.card α) (Nat.card β) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsub :
      {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ Nat.card {a : α // f a = b}} ≃
        {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} :=
    { toFun := fun ⟨f, hf, hge⟩ ↦ ⟨f, hf, fun b ↦ by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hge b⟩
      invFun := fun ⟨f, hf, hge⟩ ↦ ⟨f, hf, fun b ↦ by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hge b⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card {f : α → β // Function.Surjective f ∧ ∀ b : β, r ≤ #{a : α | f a = b}} =
      (Fintype.card β).factorial * Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β) :=
    Fintype.card_surjective_card_fiber_ge hr
  rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, hcard, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- For $r \ge 1$, requiring every fiber of `f : α → β` to have cardinality at least `r`
automatically implies surjectivity, so the count equals
`(Fintype.card β).factorial * Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β)`. -/
theorem Finset.card_filter_card_fiber_ge {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ} (hr : 1 ≤ r) :
    #{f : α → β | ∀ b : β, r ≤ #{a : α | f a = b}} =
      (Fintype.card β).factorial *
        Nat.stirlingSecondAssoc r (Fintype.card α) (Fintype.card β) := by
  rw [← Finset.card_filter_surjective_card_fiber_ge hr]; congr 1; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hge ↦ ⟨fun b ↦ ?_, hge⟩, fun h ↦ h.2⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (lt_of_lt_of_le hr (hge b))
  exact ⟨a, (Finset.mem_filter.1 ha).2⟩

/-- For $r \ge 1$, the number of functions `f : α → β` between finite types whose every nonempty
fiber has cardinality at least `r` equals
$\sum_{k=0}^{\lfloor |\alpha| / r \rfloor} \binom{|\beta|}{k}\, k!\, S_r(|\alpha|, k)$. -/
theorem Finset.card_filter_card_fiber_ge_or_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℕ} (hr : 1 ≤ r) :
    #{f : α → β | ∀ b : β, #{a : α | f a = b} = 0 ∨ r ≤ #{a : α | f a = b}} =
      ∑ k ∈ Finset.range (Fintype.card α / r + 1),
        (Fintype.card β).choose k * k.factorial *
          Nat.stirlingSecondAssoc r (Fintype.card α) k := by
  let S : Finset (α → β) :=
    {f : α → β | ∀ b : β, #{a : α | f a = b} = 0 ∨ r ≤ #{a : α | f a = b}}
  have hmaps : ∀ f ∈ S, Finset.univ.image f ∈ (Finset.univ : Finset (Finset β)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ J : Finset β, #{f ∈ S | Finset.univ.image f = J} =
      (#J).factorial * Nat.stirlingSecondAssoc r (Fintype.card α) (#J) := fun J ↦ by
    have hsurj := Finset.card_filter_surjective_card_fiber_ge (α := α) (β := J) hr
    rw [Fintype.card_coe] at hsurj; rw [← hsurj]
    refine Finset.card_bij (fun f hf a ↦ ⟨f a, (Finset.mem_filter.1 hf).2 ▸
        Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
      (fun f hf ↦ ?_) (fun _ _ _ _ hEq ↦ funext fun a ↦ congrArg Subtype.val (congrFun hEq a))
      (fun g hg ↦ ?_)
    · obtain ⟨hfS, hfJ⟩ := Finset.mem_filter.1 hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
      · obtain ⟨a, -, hab⟩ := Finset.mem_image.1 (hfJ ▸ hb); exact ⟨a, Subtype.ext hab⟩
      · obtain ⟨a, -, hab⟩ := Finset.mem_image.1 (hfJ ▸ hb)
        have hbne : #{a : α | f a = b} ≠ 0 :=
          Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ a, hab⟩)
        have haJ : ∀ a : α, f a ∈ J := fun a ↦ hfJ ▸ Finset.mem_image_of_mem f (Finset.mem_univ a)
        rw [show Finset.univ.filter (fun a : α ↦ (⟨f a, haJ a⟩ : J) = ⟨b, hb⟩) =
            Finset.univ.filter (fun a : α ↦ f a = b) from by ext x; simp [Subtype.ext_iff]]
        exact ((Finset.mem_filter.1 hfS).2 b).resolve_left hbne
    · have hg_prop := (Finset.mem_filter.1 hg).2
      have himg : Finset.univ.image (fun a ↦ (g a).val) = J := by
        ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (g a).property, fun hb ↦ by
          obtain ⟨a, ha⟩ := hg_prop.1 ⟨b, hb⟩; exact ⟨a, congrArg Subtype.val ha⟩⟩
      refine ⟨fun a ↦ (g a).val, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun b ↦ ?_⟩, himg⟩, rfl⟩
      by_cases hb : b ∈ J
      · right; rw [show Finset.univ.filter (fun a : α ↦ (g a).val = b) =
            Finset.univ.filter (fun a : α ↦ g a = ⟨b, hb⟩) from by ext x; simp [Subtype.ext_iff]]
        exact hg_prop.2 ⟨b, hb⟩
      · left; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun a _ hga ↦ hb (hga ▸ (g a).property)
  rw [Finset.sum_congr rfl fun J _ ↦ hfib J, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range (Fintype.card β + 1))
    (fun J _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ J)))]
  have hgroup : ∀ k : ℕ, ∑ J ∈ (Finset.univ : Finset (Finset β)) with #J = k,
      (#J).factorial * Nat.stirlingSecondAssoc r (Fintype.card α) (#J) =
      (Fintype.card β).choose k * k.factorial *
        Nat.stirlingSecondAssoc r (Fintype.card α) k := fun k ↦ by
    rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.1 hJ).2], Finset.sum_const,
      show (Finset.univ : Finset (Finset β)).filter (fun J ↦ #J = k) =
        (Finset.univ : Finset β).powersetCard k from by ext J; simp,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun k _ ↦ hgroup k]
  let f : ℕ → ℕ := fun k ↦
    (Fintype.card β).choose k * k.factorial * Nat.stirlingSecondAssoc r (Fintype.card α) k
  let M := max (Fintype.card β) (Fintype.card α / r)
  have hsub1 : ∑ k ∈ Finset.range (Fintype.card β + 1), f k = ∑ k ∈ Finset.range (M + 1), f k :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      simp [f, Nat.choose_eq_zero_of_lt (by omega : Fintype.card β < k)]
  have hsub2 : ∑ k ∈ Finset.range (Fintype.card α / r + 1), f k =
      ∑ k ∈ Finset.range (M + 1), f k :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      dsimp only [f]
      rw [Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr
        ((Nat.div_lt_iff_lt_mul hr).1 (Nat.lt_of_succ_le hk)), mul_zero]
  exact hsub1.trans hsub2.symm

/-- For $r \ge 1$ and $1 \le |\alpha|$, the $k = 0$ summand vanishes and the fiber-restricted map
count sums over `Finset.Icc 1 (Fintype.card α / r)`. -/
theorem Finset.card_filter_card_fiber_ge_or_eq_zero_eq_sum_Icc {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] {r : ℕ} (hr : 1 ≤ r)
    (hα : 1 ≤ Fintype.card α) :
    #{f : α → β | ∀ b : β, #{a : α | f a = b} = 0 ∨ r ≤ #{a : α | f a = b}} =
      ∑ k ∈ Finset.Icc 1 (Fintype.card α / r),
        (Fintype.card β).choose k * k.factorial *
          Nat.stirlingSecondAssoc r (Fintype.card α) k := by
  rw [Finset.card_filter_card_fiber_ge_or_eq_zero hr]
  have hdiv : ∀ q : ℕ, Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := fun q ↦ by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hα
  rw [hdiv _, Finset.sum_insert (by simp), hm, Nat.stirlingSecondAssoc_succ_zero, mul_zero,
    zero_add, ← hm]

end RestrictedMaps

/-! ### Non-vacuity and separation witnesses -/

namespace Nat

/-- Concrete non-vacuity and separation witnesses for $r$-associated Stirling numbers of the
second kind and restricted set partitions:
- $S_3(7, 2) = 35$, $S_2(7, 2) = 56$, and $S_2(7, 3) = 105$;
- on `Fin 4`, there are `3` partitions into `2` blocks of size at least `2`, strictly fewer than
  the `7` unrestricted `2`-block partitions;
- on `Fin 4 → Fin 2`, there are `6` surjections with fibers of size at least `2`, and `8` total
  maps whose nonempty fibers have size at least `2`. -/
theorem exists_restrictedStirling_witness :
    Nontrivial (Fin 4) ∧
      stirlingSecondAssoc 3 7 2 = 35 ∧
      stirlingSecondAssoc 2 7 2 = 56 ∧
      stirlingSecondAssoc 2 7 3 = 105 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
          #P.parts = 2 ∧ ∀ B ∈ P.parts, 2 ≤ #B} = 3 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
          #P.parts = 2 ∧ ∀ B ∈ P.parts, 2 ≤ #B} <
        #{P : Finpartition (Finset.univ : Finset (Fin 4)) | #P.parts = 2} ∧
      #{f : Fin 4 → Fin 2 | Function.Surjective f ∧ ∀ b : Fin 2, 2 ≤ #{a : Fin 4 | f a = b}} =
        6 ∧
      #{f : Fin 4 → Fin 2 | ∀ b : Fin 2, #{a : Fin 4 | f a = b} = 0 ∨ 2 ≤ #{a : Fin 4 | f a = b}} =
        8 := by
  have hS3_4_1 := stirlingSecondAssoc_one_right_of_le (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
  have hS3_6_2 : stirlingSecondAssoc 3 6 2 = 10 := by
    rw [stirlingSecondAssoc_succ_succ_of_le (by decide) (by decide),
      stirlingSecondAssoc_eq_zero_of_lt_mul (by decide) (by decide : 5 < 2 * 3),
      stirlingSecondAssoc_one_right_of_le (by decide) (by decide)]; decide
  have hS3_7_2 : stirlingSecondAssoc 3 7 2 = 35 := by
    rw [stirlingSecondAssoc_succ_succ_of_le (by decide) (by decide), hS3_6_2, hS3_4_1]; decide
  have hS2_7_2 : stirlingSecondAssoc 2 7 2 = 56 := by rw [stirlingSecondAssoc_two_left]; decide
  have hS2_7_3 : stirlingSecondAssoc 2 7 3 = 105 := by rw [stirlingSecondAssoc_two_left]; decide
  have hS2_4_2 : stirlingSecondAssoc 2 4 2 = 3 := by rw [stirlingSecondAssoc_two_left]; decide
  have hP4 : #{P : Finpartition (Finset.univ : Finset (Fin 4)) |
      #P.parts = 2 ∧ ∀ B ∈ P.parts, 2 ≤ #B} = 3 := by
    convert Finpartition.card_filter_card_parts_eq_all_ge (Finset.univ : Finset (Fin 4))
      (r := 2) (by decide) 2
    rw [Finset.card_univ, Fintype.card_fin, hS2_4_2]
  have hP4_unrest : #{P : Finpartition (Finset.univ : Finset (Fin 4)) | #P.parts = 2} = 7 := by
    convert Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin 4)) 2
    rw [Finset.card_univ, Fintype.card_fin]; decide
  have hsurj : #{f : Fin 4 → Fin 2 |
      Function.Surjective f ∧ ∀ b : Fin 2, 2 ≤ #{a : Fin 4 | f a = b}} = 6 := by
    convert Finset.card_filter_surjective_card_fiber_ge (α := Fin 4) (β := Fin 2) (r := 2)
      (by decide)
    rw [Fintype.card_fin, Fintype.card_fin, hS2_4_2]; decide
  have hfib : #{f : Fin 4 → Fin 2 |
      ∀ b : Fin 2, #{a : Fin 4 | f a = b} = 0 ∨ 2 ≤ #{a : Fin 4 | f a = b}} = 8 := by
    convert Finset.card_filter_card_fiber_ge_or_eq_zero (α := Fin 4) (β := Fin 2) (r := 2)
      (by decide)
    rw [Fintype.card_fin, Fintype.card_fin, show 4 / 2 + 1 = 3 by decide, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, stirlingSecondAssoc_succ_zero,
      stirlingSecondAssoc_one_right_of_le (by decide) (by decide), hS2_4_2]; decide
  exact ⟨inferInstance, hS3_7_2, hS2_7_2, hS2_7_3, hP4, by omega, hsurj, hfib⟩

end Nat
