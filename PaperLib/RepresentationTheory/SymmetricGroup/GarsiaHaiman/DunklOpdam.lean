/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Power sums of the Dunkl–Opdam operators

We use the rational Cherednik relations at parameter zero. Inserting a label into a
chain of subsets gives the corresponding Dunkl–Opdam operator. An exchange of two
consecutive labels preserves the sum and product of the two operators, and hence
every power sum. Moving one label from first to last then gives centrality.

## References

* M. Martino, *Blocks of restricted rational Cherednik algebras for G(m,d,n)*,
  arXiv:1009.3200, §§2–3, Theorem 3.4 (here specialized to power sums in type A).
-/

public section

open Equiv Finset

namespace PaperLib.GarsiaHaiman

variable {ι R : Type*} [DecidableEq ι] [Ring R]

section Chains

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  (f : ι → Finset ι → R) (r : ι → α)

private def chainSum (s : Finset ι) : R :=
  ∑ i ∈ s, f i (s.filter fun j ↦ r j < r i)

private theorem chainSum_insert_max (hr : Function.Injective r)
    {i : ι} {s : Finset ι} (hi : i ∉ s) (hm : ∀ j ∈ s, r j ≤ r i) :
    chainSum f r (insert i s) = f i s + chainSum f r s := by
  rw [chainSum, sum_insert hi, filter_insert, ite_eq_right (lt_irrefl _),
    filter_true_of_mem (fun j hj ↦ (hm j hj).lt_of_ne (hr.ne (ne_of_mem_of_not_mem hj hi)))]
  exact congrArg (f i s + ·) (sum_congr rfl fun j hj ↦ by
    rw [filter_insert, ite_eq_right (not_lt.mpr (hm j hj))])

variable (h : ∀ (i j : ι) (s : Finset ι), i ≠ j → i ∉ s → j ∉ s →
  f i s + f j (insert i s) = f j s + f i (insert j s))

include h in
private theorem chainSum_insert (hr : Function.Injective r) {i : ι} {s : Finset ι}
    (hi : i ∉ s) : chainSum f r (insert i s) = f i s + chainSum f r s := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    obtain ⟨j, hj, hj'⟩ := (insert i s).exists_max_image r (insert_nonempty i s)
    rcases mem_insert.mp hj with rfl | hj
    · exact chainSum_insert_max f r hr hi fun k hk ↦ hj' k (mem_insert_of_mem hk)
    have hij := ne_of_mem_of_not_mem hj hi
    have him : i ∉ s.erase j := fun hm ↦ hi (mem_of_mem_erase hm)
    have hjm : j ∉ insert i (s.erase j) := by simp [hij]
    have hs := chainSum_insert_max f r hr (notMem_erase j s)
      (fun k hk ↦ hj' k (mem_insert_of_mem (mem_of_mem_erase hk)))
    rw [insert_erase hj] at hs
    have ht := chainSum_insert_max f r hr hjm (fun k hk ↦
      hj' k (insert_subset_insert i (erase_subset _ _) hk))
    rw [insert_comm, insert_erase hj] at ht
    rw [ht, ih _ (erase_ssubset hj) him, hs, ← add_assoc, add_comm (f j _),
      ← h j i _ hij (notMem_erase _ _) him, insert_erase hj, add_assoc]
    ac_rfl

include h in
private theorem chainSum_eq (hr : Function.Injective r) {t : ι → β}
    (ht : Function.Injective t) (s : Finset ι) : chainSum f r s = chainSum f t s := by
  induction s using Finset.induction_on with
  | empty => simp [chainSum]
  | @insert i s hi ih =>
    rw [chainSum_insert f r h hr hi, chainSum_insert f t h ht hi, ih]

end Chains

private theorem pair_power_rec (a b : R) (hab : Commute a b) (k : ℕ) :
    a ^ (k + 2) + b ^ (k + 2) =
      (a ^ (k + 1) + b ^ (k + 1)) * (a + b) - (a ^ k + b ^ k) * (a * b) := by
  simp only [pow_succ, add_mul, mul_add, mul_assoc]
  rw [hab.eq]
  abel

private theorem pair_power (a b s : R) (ha : s * a = b * s) (hb : s * b = a * s)
    (hab : a * b - b * a = (b - a) * s) (k : ℕ) :
    a ^ k + (b + s) ^ k = (a + s) ^ k + b ^ k := by
  have hp : a * (b + s) = b * (a + s) := by
    rw [mul_add, mul_add]
    rw [sub_mul, sub_eq_sub_iff_add_eq_add] at hab
    exact hab.trans (add_comm _ _)
  have hc : Commute a (b + s) := hp.trans (by rw [add_mul, mul_add, ha])
  have hd : Commute (a + s) b := by rw [Commute, SemiconjBy, ← hp, add_mul, mul_add, hb]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [pow_one]; abel
  | more k ih jh =>
    rw [pair_power_rec _ _ hc, pair_power_rec _ _ hd, ih, jh, hp, hd.eq, add_right_comm a s b,
      add_assoc]

/-- The relations at parameter zero for the rational Cherednik algebra of the
symmetric group. The convention for the off-diagonal bracket is `[X i, Y j] = (i j)`. -/
structure CherednikPair [Fintype ι] (ρ : Perm ι →* R) (X Y : ι → R) : Prop where
  commuteX : ∀ i j, Commute (X i) (X j)
  commuteY : ∀ i j, Commute (Y i) (Y j)
  permX : ∀ (σ : Perm ι) i, ρ σ * X i = X (σ i) * ρ σ
  permY : ∀ (σ : Perm ι) i, ρ σ * Y i = Y (σ i) * ρ σ
  off : ∀ i j, i ≠ j → X i * Y j - Y j * X i = ρ (swap i j)
  diag : ∀ i, Y i * X i - X i * Y i = ∑ j ∈ univ.erase i, ρ (swap i j)

/-- The Dunkl–Opdam operator at `i` when the labels in `s` precede it. -/
def dunklOpdam (ρ : Perm ι →* R) (X Y : ι → R) (i : ι) (s : Finset ι) : R :=
  X i * Y i + ∑ j ∈ s, ρ (swap i j)

theorem dunklOpdam_eq (ρ : Perm ι →* R) (X Y : ι → R) (i : ι) (s : Finset ι) :
    dunklOpdam ρ X Y i s = X i * Y i + ∑ j ∈ s, ρ (swap i j) := by rfl

namespace CherednikPair

variable [Fintype ι] {ρ : Perm ι →* R} {X Y : ι → R} (h : CherednikPair ρ X Y)
  {i j : ι} {s : Finset ι}

include h

private theorem perm_op (σ : Perm ι) (i : ι) (s : Finset ι) :
    ρ σ * dunklOpdam ρ X Y i s = dunklOpdam ρ X Y (σ i) (s.image σ) * ρ σ := by
  rw [dunklOpdam, dunklOpdam, mul_add, add_mul, ← mul_assoc, h.permX,
    mul_assoc, h.permY, ← mul_assoc, sum_image σ.injective.injOn, sum_mul, mul_sum]
  simp only [← map_mul, mul_swap_eq_swap_mul]

private theorem swap_op {j k : ι} (hj : j ∉ s) (hk : k ∉ s) (i : ι) :
    ρ (swap j k) * dunklOpdam ρ X Y i s =
      dunklOpdam ρ X Y (swap j k i) s * ρ (swap j k) := by
  rw [h.perm_op]
  rw [image_congr (s := s) (f := ⇑(swap j k)) (g := id) (fun x hx ↦ swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hx hj) (ne_of_mem_of_not_mem hx hk)), image_id]

private theorem prod_aux (hij : i ≠ j) :
    X i * Y i * (X j * Y j) =
      X i * X j * (Y i * Y j) - X i * Y i * ρ (swap i j) := by
  have he : Y i * X j = X j * Y i - ρ (swap j i) := by rw [← h.off j i hij.symm, sub_sub_cancel]
  rw [swap_comm] at he
  rw [← mul_assoc, mul_assoc (X i) (Y i), he, mul_sub, sub_mul,
    mul_assoc (X i) (ρ _), h.permY, swap_apply_right]
  simp only [mul_assoc]

private theorem op_commutator (hij : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) :
    dunklOpdam ρ X Y i s * dunklOpdam ρ X Y j s -
      dunklOpdam ρ X Y j s * dunklOpdam ρ X Y i s =
        (dunklOpdam ρ X Y j s - dunklOpdam ρ X Y i s) * ρ (swap i j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [dunklOpdam, sum_empty, add_zero, h.prod_aux hij, h.prod_aux hij.symm,
      (h.commuteX j i).eq, (h.commuteY j i).eq, swap_comm j i, sub_mul]
    abel
  | @insert k s hk ih =>
    simp only [mem_insert, not_or] at hi hj
    obtain ⟨hik, hi⟩ := hi
    obtain ⟨hjk, hj⟩ := hj
    have hc := h.swap_op hi hk j
    have hd := h.swap_op hj hk i
    rw [swap_apply_of_ne_of_ne hij.symm hjk] at hc
    rw [swap_apply_of_ne_of_ne hij hik] at hd
    have hstep (l : ι) : dunklOpdam ρ X Y l (insert k s) =
        dunklOpdam ρ X Y l s + ρ (swap l k) := by
      rw [dunklOpdam, dunklOpdam, sum_insert hk, add_comm (ρ _), add_assoc]
    have he (a b : ι) (ha : a ≠ k) (hab : a ≠ b) :
        ρ (swap a k) * ρ (swap b k) = ρ (swap b k) * ρ (swap a b) := by
      rw [← map_mul, ← map_mul, mul_swap_eq_swap_mul (swap b k) a b,
        swap_apply_left, swap_apply_of_ne_of_ne hab ha]
    rw [hstep, hstep, add_mul, add_mul, mul_add, mul_add,
      mul_add, mul_add, hc, hd, he i j hik hij, he j i hjk hij.symm, swap_comm j i]
    have h0 := ih hi hj
    rw [sub_mul] at h0
    rw [sub_mul, add_mul, add_mul]
    rw [sub_eq_iff_eq_add.mp h0]
    abel

private theorem exchange (k : ℕ) (i j : ι) (s : Finset ι) (hij : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) :
    dunklOpdam ρ X Y i s ^ k + dunklOpdam ρ X Y j (insert i s) ^ k =
      dunklOpdam ρ X Y j s ^ k + dunklOpdam ρ X Y i (insert j s) ^ k := by
  have ha := h.swap_op hi hj i
  have hb := h.swap_op hi hj j
  rw [swap_apply_left] at ha
  rw [swap_apply_right] at hb
  have hp := pair_power _ _ _ ha hb (h.op_commutator hij hi hj) k
  rw [add_comm (_ ^ k) (dunklOpdam _ _ _ i _ ^ k)]
  simpa only [dunklOpdam, sum_insert hi, sum_insert hj, swap_comm j i,
    add_comm (ρ (swap i j)), add_assoc] using hp

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {r : ι → α} {t : ι → β}

/-- Symmetric power sums of the Dunkl–Opdam operators are independent of the total
order used to define them. -/
theorem powerSum_eq (k : ℕ) (hr : Function.Injective r) (ht : Function.Injective t) :
    ∑ i, dunklOpdam ρ X Y i (univ.filter fun j ↦ r j < r i) ^ k =
      ∑ i, dunklOpdam ρ X Y i (univ.filter fun j ↦ t j < t i) ^ k :=
  chainSum_eq (fun i s ↦ dunklOpdam ρ X Y i s ^ k) r (h.exchange k) hr ht univ

private theorem powerSum_last (k : ℕ) (hr : Function.Injective r) (i : ι) :
    ∑ j, dunklOpdam ρ X Y j (univ.filter fun k ↦ r k < r j) ^ k =
      dunklOpdam ρ X Y i (univ.erase i) ^ k +
        ∑ j ∈ univ.erase i, dunklOpdam ρ X Y j ((univ.erase i).filter fun l ↦ r l < r j) ^ k := by
  have ht := chainSum_insert (fun j s ↦ dunklOpdam ρ X Y j s ^ k) r (h.exchange k)
    hr (notMem_erase i univ)
  rw [insert_erase (mem_univ i)] at ht
  exact ht

private theorem powerSum_first (k : ℕ) (hr : Function.Injective r) (i : ι) :
    ∑ j, dunklOpdam ρ X Y j (univ.filter fun l ↦ r l < r j) ^ k =
      dunklOpdam ρ X Y i ∅ ^ k +
        ∑ j ∈ univ.erase i, dunklOpdam ρ X Y j
          (insert i ((univ.erase i).filter fun l ↦ r l < r j)) ^ k := by
  let f := fun j s ↦ dunklOpdam ρ X Y j s ^ k
  suffices ∀ s : Finset ι, i ∉ s →
      chainSum f r (insert i s) = f i ∅ + chainSum (fun j u ↦ f j (insert i u)) r s by
    simpa only [insert_erase (mem_univ i), chainSum, f] using this _ (notMem_erase i univ)
  intro s hi
  induction s using Finset.strongInductionOn
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [chainSum, filter_singleton]
  obtain ⟨j, hj, hj'⟩ := s.exists_max_image r hs
  have hjm : j ∉ insert i (s.erase j) := by simp [ne_of_mem_of_not_mem hj hi]
  have hs' := chainSum_insert_max (fun j u ↦ f j (insert i u)) r hr (notMem_erase j s)
    (fun l hl ↦ hj' l (mem_of_mem_erase hl))
  rw [insert_erase hj] at hs'
  have ht := chainSum_insert f r (h.exchange k) hr hjm
  rw [insert_comm, insert_erase hj] at ht
  rw [hs', ht, ih _ (erase_ssubset hj) (fun hm ↦ hi (mem_of_mem_erase hm)), add_left_comm]

private theorem move_through (hij : i ≠ j) (hi : i ∉ s) :
    SemiconjBy (X i) (dunklOpdam ρ X Y j s) (dunklOpdam ρ X Y j (insert i s)) ∧
    SemiconjBy (Y i) (dunklOpdam ρ X Y j (insert i s)) (dunklOpdam ρ X Y j s) := by
  have ht (Z : ι → R) (he : ∀ (σ : Perm ι) i, ρ σ * Z i = Z (σ i) * ρ σ) :
      Commute (∑ l ∈ s, ρ (swap j l)) (Z i) :=
    Commute.sum_left _ _ _ fun l hl ↦ by
      rw [Commute, SemiconjBy, he, swap_apply_of_ne_of_ne hij (ne_of_mem_of_not_mem hl hi).symm]
  have hx := (ht X h.permX).eq
  have hy := (ht Y h.permY).eq
  have hxy := sub_eq_iff_eq_add.mp (h.off i j hij)
  rw [swap_comm] at hxy
  have hyx : Y i * X j = X j * Y i - ρ (swap j i) := by rw [← h.off j i hij.symm, sub_sub_cancel]
  simp only [SemiconjBy, dunklOpdam, sum_insert hi, mul_add, add_mul, hx, hy]
  constructor
  · rw [← mul_assoc, (h.commuteX i j).eq, mul_assoc, hxy, mul_add,
      h.permX (swap j i), swap_apply_right, mul_assoc (X j) (Y j)]
    abel
  · rw [← mul_assoc, hyx, sub_mul, mul_assoc, (h.commuteY i j).eq, mul_assoc (X j) (Y j),
      h.permY (swap j i), swap_apply_left]
    abel

theorem commute_powerSum_X (k : ℕ) (hr : Function.Injective r) (i : ι) :
    Commute (∑ j, dunklOpdam ρ X Y j (univ.filter fun l ↦ r l < r j) ^ k) (X i) := by
  have hd : SemiconjBy (X i) (dunklOpdam ρ X Y i (univ.erase i)) (dunklOpdam ρ X Y i ∅) := by
    simp only [SemiconjBy, dunklOpdam, sum_empty, add_zero, ← h.diag, add_sub_cancel,
      mul_assoc]
  rw [Commute, SemiconjBy, h.powerSum_first k hr i]
  conv_rhs => rw [← h.powerSum_first k hr i, h.powerSum_last k hr i]
  rw [add_mul, mul_add, (hd.pow_right k).eq, sum_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun j hj ↦
    ((h.move_through (mem_erase.mp hj).1.symm
      (fun hi ↦ notMem_erase i univ (mem_filter.mp hi).1)).1.pow_right k).eq.symm

theorem commute_powerSum_Y (k : ℕ) (hr : Function.Injective r) (i : ι) :
    Commute (∑ j, dunklOpdam ρ X Y j (univ.filter fun l ↦ r l < r j) ^ k) (Y i) := by
  have hd : SemiconjBy (Y i) (dunklOpdam ρ X Y i ∅) (dunklOpdam ρ X Y i (univ.erase i)) := by
    simp only [SemiconjBy, dunklOpdam, sum_empty, add_zero, ← h.diag, add_sub_cancel,
      ← mul_assoc]
  rw [Commute, SemiconjBy, h.powerSum_last k hr i]
  conv_rhs => rw [← h.powerSum_last k hr i, h.powerSum_first k hr i]
  rw [add_mul, mul_add, (hd.pow_right k).eq, sum_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun j hj ↦
    ((h.move_through (mem_erase.mp hj).1.symm
      (fun hi ↦ notMem_erase i univ (mem_filter.mp hi).1)).2.pow_right k).eq.symm

theorem commute_powerSum_perm (k : ℕ) (hr : Function.Injective r) (σ : Perm ι) :
    Commute (ρ σ) (∑ j, dunklOpdam ρ X Y j (univ.filter fun l ↦ r l < r j) ^ k) := by
  rw [Commute, SemiconjBy]
  conv_rhs =>
    rw [h.powerSum_eq k hr (hr.comp σ.symm.injective), ← Equiv.sum_comp σ]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have he : (univ.filter fun l ↦ r l < r j).image σ =
      univ.filter fun l ↦ (r ∘ σ.symm) l < (r ∘ σ.symm) (σ j) := by
    conv_rhs => rw [← image_univ_of_surjective σ.surjective, filter_image]
    simp
  have ht : SemiconjBy (ρ σ) (dunklOpdam ρ X Y j (univ.filter fun l ↦ r l < r j))
      (dunklOpdam ρ X Y (σ j) (univ.filter fun l ↦ (r ∘ σ.symm) l < (r ∘ σ.symm) (σ j))) :=
    by rw [SemiconjBy, h.perm_op, he]
  exact (ht.pow_right k).eq

end CherednikPair
end PaperLib.GarsiaHaiman
