module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Symmetric Discrete Interval Rearrangement and Tuple-Sum Majorization

This module develops under standard Lean axioms the discrete interval rearrangement and
majorization theory for sums of `ℓ` elements drawn from a finite integer set `A : Finset ℤ`,
following Leader and Radcliffe (*SIAM J. Discrete Math.* 7 (1994), 90–101) and the symmetric
hook-chain decomposition of de Bruijn, van Ebbenhorst Tengbergen, and Kruyswijk (1951):

1. **Integer tuple-sum representation counts (`Finset.intTupleSumCount`)**: for `A : Finset ℤ`,
   `ℓ : ℕ`, and `x : ℤ`, `intTupleSumCount A ℓ x` counts tuples `a ∈ A^ℓ` with `∑ i, a i = x`,
   equipped with base evaluations (`ℓ = 0`, `ℓ = 1`, `A = ∅`), convolution recurrence in `ℓ`,
   fiberwise subset summation, and translation/reflection invariance.
2. **Two-set hook-chain convolution majorization (`Finset.sum_card_two_sum_le_range`)**: for any
   finite subsets `S, T, U ⊆ ℤ`, partitioning `Fin |S| × Fin |T|` into L-shaped hook chains makes
   pair-sum evaluation injective on each hook while realizing nested symmetric integer intervals
   when `S = [0, |S|)` and `T = [0, |T|)`, bounding `|{(s, t) ∈ S × T : s + t ∈ U}|` by the
   corresponding count on `[0, |S|) × [0, |T|)` against a centered interval of length `|U|`.
3. **Symmetry, unimodality, and `ℓ`-fold majorization (`Finset.intTupleSumCount_Ico_symm`,
   `Finset.intTupleSumCount_Ico_le_of_abs_le`, `Finset.sum_intTupleSumCount_le_range`,
   `Finset.card_pi_sum_mem_le_range`)**: coordinate reflection and telescoping differences prove
   symmetry and unimodality of `intTupleSumCount [0, n) ℓ` around `ℓ(n - 1)/2`; combining discrete
   Abel summation along an explicit centered spiral enumeration of `ℤ` with the two-set hook bound
   yields full subset-sum majorization for every `ℓ : ℕ` and target set `S : Finset ℤ`.
4. **Pointwise midpoint maximum and strict sharpness (`Finset.card_pi_sum_eq_le_range_mid`,
   `Finset.card_pi_sum_range_eq_le_mid`, `Finset.intTupleSumCount_zero_one_three_lt_mid`)**:
   specializing `S = {x}` bounds `intTupleSumCount A ℓ x` by the midpoint count of `[0, |A|)` at
   `⌊ℓ(|A| - 1)/2⌋`, witnessed strictly on `A = {0, 1, 3}` for `ℓ = 3` (`6 < 7`).

## Main declarations

* `Finset.intTupleSumCount`, `Finset.intTupleSumCount_def`, `Finset.intTupleSumCount_zero`,
  `Finset.intTupleSumCount_empty_of_pos`, `Finset.intTupleSumCount_one`,
  `Finset.intTupleSumCount_succ`, `Finset.sum_intTupleSumCount_eq_card_filter_mem`,
  `Finset.intTupleSumCount_translate`, `Finset.intTupleSumCount_neg`: `ℓ`-tuple sum counts and
  elementary convolution and invariance identities.
* `Finset.card_two_sum_le_of_centered`, `Finset.sum_card_two_sum_le_range`: two-set hook-chain
  convolution majorization onto discrete intervals.
* `Finset.intTupleSumCount_Ico_symm`, `Finset.intTupleSumCount_Ico_le_of_abs_le`: reflection
  symmetry and midpoint unimodality of tuple-sum counts on `Finset.Ico 0 n`.
* `Finset.sum_intTupleSumCount_le_range`, `Finset.card_pi_sum_mem_le_range`,
  `Finset.card_pi_sum_eq_le_range_mid`, `Finset.card_pi_sum_range_eq_le_mid`: `ℓ`-fold discrete
  interval majorization and pointwise midpoint bounds.
* `Finset.intTupleSumCount_zero_one_three_lt_mid`: strict sharpness witness on `{0, 1, 3}` for
  `ℓ = 3`.

## References

* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Finset

/-! ### 1. Integer Tuple-Sum Representation Counts -/

/-- Number of `ℓ`-tuples `a : Fin ℓ → ℤ` with entries in `A` satisfying `∑ i, a i = x`. -/
def intTupleSumCount (A : Finset ℤ) (ℓ : ℕ) (x : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x).card

/-- Definitional unfolding of `Finset.intTupleSumCount` as a filtered `Fintype.piFinset`
cardinality. -/
theorem intTupleSumCount_def (A : Finset ℤ) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount A ℓ x =
      ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ ∑ i : Fin ℓ, a i = x).card := by
  rfl

@[simp]
theorem intTupleSumCount_zero (A : Finset ℤ) (x : ℤ) :
    intTupleSumCount A 0 x = if x = 0 then 1 else 0 := by
  have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ A) = {Fin.elim0} := by
    ext a
    rw [Fintype.mem_piFinset, mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim a Fin.elim0, fun _ i ↦ i.elim0⟩
  rw [intTupleSumCount_def, hpi, filter_singleton]
  by_cases hx : x = 0 <;> simp [hx, eq_comm]

@[simp]
theorem intTupleSumCount_empty_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (x : ℤ) :
    intTupleSumCount ∅ ℓ x = 0 := by
  have : Nonempty (Fin ℓ) := Fin.pos_iff_nonempty.mp hℓ
  rw [intTupleSumCount_def, Fintype.piFinset_empty, filter_empty, card_empty]

@[simp]
theorem intTupleSumCount_one (A : Finset ℤ) (x : ℤ) :
    intTupleSumCount A 1 x = if x ∈ A then 1 else 0 := by
  rw [intTupleSumCount_def]
  have hbij :
      ((Fintype.piFinset fun _ : Fin 1 ↦ A).filter fun a ↦ ∑ i : Fin 1, a i = x).card =
        (A.filter (· = x)).card := by
    refine card_bij (fun a _ ↦ a 0) ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_one] at ha
      exact mem_filter.mpr ⟨ha.1 0, ha.2⟩
    · intro a₁ _ a₂ _ h
      funext i
      rw [Fin.eq_zero i]
      exact h
    · intro y hy
      rw [mem_filter] at hy
      refine ⟨fun _ ↦ y, ?_, rfl⟩
      rw [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_one]
      exact ⟨fun _ ↦ hy.1, hy.2⟩
  rw [hbij, filter_eq']
  split_ifs <;> simp

/-- Convolution recurrence expressing `(ℓ + 1)`-tuple sum counts in terms of `ℓ`-tuple sum
counts. -/
theorem intTupleSumCount_succ (A : Finset ℤ) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount A (ℓ + 1) x = ∑ b ∈ A, intTupleSumCount A ℓ (x - b) := by
  simp only [intTupleSumCount_def]
  set P := Fintype.piFinset fun _ : Fin ℓ ↦ A
  have hbij :
      ((Fintype.piFinset fun _ : Fin (ℓ + 1) ↦ A).filter
          fun a ↦ ∑ i : Fin (ℓ + 1), a i = x).card =
        ((A ×ˢ P).filter fun p ↦ ∑ j : Fin ℓ, p.2 j = x - p.1).card := by
    refine card_bij (fun a _ ↦ (a 0, Fin.tail a)) ?_ ?_ ?_
    · intro a ha
      rw [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_succ] at ha
      rw [mem_filter, mem_product, Fintype.mem_piFinset]
      refine ⟨⟨ha.1 0, fun j ↦ ha.1 j.succ⟩, ?_⟩
      change ∑ j : Fin ℓ, a j.succ = x - a 0
      omega
    · intro a₁ _ a₂ _ h
      rw [Prod.mk.injEq] at h
      rw [← Fin.cons_self_tail a₁, ← Fin.cons_self_tail a₂, h.1, h.2]
    · intro p hp
      rw [mem_filter, mem_product, Fintype.mem_piFinset] at hp
      refine ⟨Fin.cons p.1 p.2, ?_, by simp⟩
      rw [mem_filter, Fintype.mem_piFinset, Fin.sum_univ_succ]
      refine ⟨Fin.cases hp.1.1 hp.1.2, ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
  rw [hbij, card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp hp).1).1)]
  refine sum_congr rfl fun b hb ↦ ?_
  refine card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
  · intro t ht
    rw [mem_filter] at ht
    refine ⟨(b, t), ?_, rfl⟩
    rw [mem_filter, mem_filter, mem_product]
    exact ⟨⟨⟨hb, ht.1⟩, ht.2⟩, rfl⟩

/-- Summing `intTupleSumCount A ℓ x` over `x ∈ S` counts `ℓ`-tuples in `A^ℓ` whose sum lies in
`S`. -/
theorem sum_intTupleSumCount_eq_card_filter_mem (A S : Finset ℤ) (ℓ : ℕ) :
    ∑ x ∈ S, intTupleSumCount A ℓ x =
      ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ (∑ i : Fin ℓ, a i) ∈ S).card := by
  simp only [intTupleSumCount_def]
  set P := Fintype.piFinset fun _ : Fin ℓ ↦ A
  symm
  rw [card_eq_sum_card_fiberwise (f := fun a : Fin ℓ → ℤ ↦ ∑ i, a i) (t := S)
    (fun a ha ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).2)]
  refine sum_congr rfl fun x hx ↦ congrArg card ?_
  ext a
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hx⟩, h.2⟩⟩

/-- Translating `A` by `c : ℤ` shifts `ℓ`-tuple sum counts by `ℓ * c`. -/
theorem intTupleSumCount_translate (A : Finset ℤ) (c : ℤ) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount (A.image (· + c)) ℓ x = intTupleSumCount A ℓ (x - ℓ * c) := by
  simp only [intTupleSumCount_def]
  refine card_bij (fun a _ i ↦ a i - c) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases mem_image.mp (ha.1 i) with ⟨z, hz, hzc⟩
      have hzeq : a i - c = z := by omega
      exact hzeq ▸ hz
    · simp only [sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ha.2]
  · intro a₁ _ a₂ _ h
    funext i
    have hi : a₁ i - c = a₂ i - c := congrFun h i
    omega
  · intro b hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    refine ⟨fun i ↦ b i + c, ?_, by funext i; simp⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ mem_image.mpr ⟨b i, hb.1 i, rfl⟩, ?_⟩
    simp only [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega

/-- Negating `A` reflects `ℓ`-tuple sum counts across `0`. -/
theorem intTupleSumCount_neg (A : Finset ℤ) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount (A.image (-·)) ℓ x = intTupleSumCount A ℓ (-x) := by
  simp only [intTupleSumCount_def]
  refine card_bij (fun a _ i ↦ -a i) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases mem_image.mp (ha.1 i) with ⟨z, hz, hzc⟩
      have hzeq : -a i = z := by omega
      exact hzeq ▸ hz
    · rw [sum_neg_distrib, ha.2]
  · intro a₁ _ a₂ _ h
    funext i
    have hi : -a₁ i = -a₂ i := congrFun h i
    omega
  · intro b hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    refine ⟨fun i ↦ -b i, ?_, by funext i; simp⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ mem_image.mpr ⟨b i, hb.1 i, rfl⟩, ?_⟩
    rw [sum_neg_distrib, hb.2, neg_neg]

/-! ### 2. Centered Integer Intervals, Spiral Order, and Hook-Chain Majorization -/

private def leftCenteredIco (M : ℤ) (r : ℕ) : Finset ℤ :=
  Ico ((M - r + 1) / 2) ((M - r + 1) / 2 + r)

private lemma card_inter_symm_Ico_eq_min (c u M : ℤ) (r q : ℕ) (hr : 1 ≤ r)
    (hc : 2 * c + r - 1 = M) (hu : q = 0 ∨ |2 * u + q - 1 - M| ≤ 1) :
    (Ico c (c + r) ∩ Ico u (u + q)).card = min r q := by
  rw [Ico_inter_Ico, Int.card_Ico]
  rcases hu with rfl | hu
  · simp
  · rw [abs_le] at hu
    omega

private def spiral (M : ℤ) (r : ℕ) : ℤ :=
  if (M - r) % 2 = 0 then (M - r) / 2 + r else (M - r) / 2

private lemma spiral_notMem_leftCenteredIco (M : ℤ) (r : ℕ) :
    spiral M r ∉ leftCenteredIco M r := by
  simp only [spiral, leftCenteredIco, mem_Ico]
  split_ifs <;> omega

private lemma insert_spiral_leftCenteredIco (M : ℤ) (r : ℕ) :
    insert (spiral M r) (leftCenteredIco M r) = leftCenteredIco M (r + 1) := by
  ext x
  simp only [mem_insert, spiral, leftCenteredIco, mem_Ico, Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

private lemma image_range_spiral (M : ℤ) (q : ℕ) :
    (range q).image (spiral M) = leftCenteredIco M q := by
  induction q with
  | zero => simp [leftCenteredIco]
  | succ q ih => rw [range_add_one, image_insert, ih, insert_spiral_leftCenteredIco]

private lemma spiral_injective (M : ℤ) : Function.Injective (spiral M) := by
  have hlt : ∀ {i j : ℕ}, i < j → spiral M i ≠ spiral M j := by
    intro i j hij h
    have hmem : spiral M i ∈ leftCenteredIco M j := by
      rw [← image_range_spiral]
      exact mem_image.mpr ⟨i, mem_range.mpr hij, rfl⟩
    exact spiral_notMem_leftCenteredIco M j (h ▸ hmem)
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (hlt h)
  · rfl
  · exact absurd hij.symm (hlt h)

private lemma sum_range_spiral {β : Type*} [AddCommMonoid β] (M : ℤ) (q : ℕ) (f : ℤ → β) :
    ∑ r ∈ range q, f (spiral M r) = ∑ y ∈ leftCenteredIco M q, f y := by
  rw [← image_range_spiral, sum_image (spiral_injective M).injOn]

private lemma abs_two_mul_spiral_mono (M E : ℤ) (hE : E = M ∨ E = M - 1) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : |2 * spiral M r₁ - E| ≤ |2 * spiral M r₂ - E| := by
  simp only [spiral, abs_eq_max_neg]
  split_ifs <;> rcases hE with rfl | rfl <;> omega

private def hookIdx {m n : ℕ} (p : Fin m × Fin n) : ℕ :=
  min p.1.val (n - 1 - p.2.val)

private def hookFiber (m n c : ℕ) : Finset (Fin m × Fin n) :=
  univ.filter fun p : Fin m × Fin n ↦ hookIdx p = c

private lemma hookFiber_injOn {m n : ℕ} (s : Fin m ↪o ℤ) (t : Fin n ↪o ℤ) (c : ℕ) :
    Set.InjOn (fun p : Fin m × Fin n ↦ s p.1 + t p.2) (hookFiber m n c) := by
  intro p hp q hq heq
  rw [mem_coe, hookFiber, mem_filter, hookIdx] at hp hq
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hq1 := q.1.isLt; have hq2 := q.2.isLt
  dsimp at heq
  have hord : (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
    simp only [Fin.le_def]
    omega
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hs : s p.1 ≤ s q.1 := s.monotone h1
    have ht : t p.2 ≤ t q.2 := t.monotone h2
    have hse : s p.1 = s q.1 := by omega
    have hte : t p.2 = t q.2 := by omega
    exact Prod.ext (s.injective hse) (t.injective hte)
  · have hs : s q.1 ≤ s p.1 := s.monotone h1
    have ht : t q.2 ≤ t p.2 := t.monotone h2
    have hse : s p.1 = s q.1 := by omega
    have hte : t p.2 = t q.2 := by omega
    exact Prod.ext (s.injective hse) (t.injective hte)

private lemma card_hookFiber_filter_le {m n : ℕ} (s : Fin m ↪o ℤ) (t : Fin n ↪o ℤ)
    (U : Finset ℤ) (c : ℕ) :
    ((hookFiber m n c).filter fun p ↦ s p.1 + t p.2 ∈ U).card ≤
      min (hookFiber m n c).card U.card := by
  refine le_min (card_filter_le _ _) ?_
  set F := (hookFiber m n c).filter fun p ↦ s p.1 + t p.2 ∈ U
  have hinj : Set.InjOn (fun p : Fin m × Fin n ↦ s p.1 + t p.2) F :=
    (hookFiber_injOn s t c).mono (coe_subset.mpr (filter_subset _ _))
  rw [← card_image_of_injOn hinj]
  refine card_le_card fun z hz ↦ ?_
  rcases mem_image.mp hz with ⟨p, hp, rfl⟩
  exact (mem_filter.mp hp).2

private lemma image_hookFiber_std {m n c : ℕ} (hc : c < min m n) :
    (hookFiber m n c).image (fun p : Fin m × Fin n ↦ (p.1 : ℤ) + (p.2 : ℤ)) =
      Ico (c : ℤ) ((c : ℤ) + (m + n - 1 - 2 * c : ℕ)) := by
  ext z
  rw [mem_image, mem_Ico]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hookFiber, mem_filter, hookIdx] at hp
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    omega
  · intro hz
    by_cases hzn : z ≤ (n : ℤ) - 1
    · refine ⟨(⟨c, by omega⟩, ⟨(z - c).toNat, by omega⟩), ?_, ?_⟩
      · rw [hookFiber, mem_filter]; refine ⟨mem_univ _, ?_⟩; dsimp [hookIdx]; omega
      · dsimp; omega
    · refine ⟨(⟨(z - ((n : ℤ) - 1 - c)).toNat, by omega⟩, ⟨n - 1 - c, by omega⟩), ?_, ?_⟩
      · rw [hookFiber, mem_filter]; refine ⟨mem_univ _, ?_⟩; dsimp [hookIdx]; omega
      · dsimp; omega

private lemma card_hookFiber_std_filter_eq {m n c : ℕ} (hc : c < min m n) (u : ℤ) (q : ℕ)
    (hu : q = 0 ∨ |2 * u + q - 1 - ((m : ℤ) + n - 2)| ≤ 1) :
    ((hookFiber m n c).filter fun p ↦ (p.1 : ℤ) + (p.2 : ℤ) ∈ Ico u (u + q)).card =
      min (hookFiber m n c).card q := by
  set stdEmbM : Fin m ↪o ℤ := OrderEmbedding.ofStrictMono (fun i : Fin m ↦ (i : ℤ))
    (fun _ _ hij ↦ Int.ofNat_lt.mpr hij)
  set stdEmbN : Fin n ↪o ℤ := OrderEmbedding.ofStrictMono (fun j : Fin n ↦ (j : ℤ))
    (fun _ _ hij ↦ Int.ofNat_lt.mpr hij)
  have hinj : Set.InjOn (fun p : Fin m × Fin n ↦ (p.1 : ℤ) + (p.2 : ℤ)) (hookFiber m n c) :=
    hookFiber_injOn stdEmbM stdEmbN c
  have hcard : (hookFiber m n c).card = m + n - 1 - 2 * c := by
    rw [← card_image_of_injOn hinj, image_hookFiber_std hc, Int.card_Ico]
    omega
  set F := (hookFiber m n c).filter fun p ↦ (p.1 : ℤ) + (p.2 : ℤ) ∈ Ico u (u + q)
  have himg : F.image (fun p : Fin m × Fin n ↦ (p.1 : ℤ) + (p.2 : ℤ)) =
      Ico (c : ℤ) ((c : ℤ) + (m + n - 1 - 2 * c : ℕ)) ∩ Ico u (u + q) := by
    ext z
    simp only [F, mem_image, mem_filter, mem_inter, ← image_hookFiber_std hc]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact ⟨⟨p, hp1, rfl⟩, hp2⟩
    · rintro ⟨⟨p, hp1, rfl⟩, hz2⟩
      exact ⟨p, ⟨hp1, hz2⟩, rfl⟩
  rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))), himg, hcard]
  refine card_inter_symm_Ico_eq_min c u ((m : ℤ) + n - 2) (m + n - 1 - 2 * c) q (by omega)
    (by omega) hu

private lemma card_univ_eq_sum_hookFiber {m n : ℕ} (P : Fin m × Fin n → Prop)
    [DecidablePred P] :
    (univ.filter P).card =
      ∑ c ∈ range (min m n), ((hookFiber m n c).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := hookIdx) (t := range (min m n))]
  · refine sum_congr rfl fun c _ ↦ congrArg card ?_
    ext p
    dsimp only [hookFiber]
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro p _
    rw [mem_coe, mem_range, hookIdx]
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    omega

/-- **Two-set hook-chain convolution majorization (general centered interval)**: for any finite
subsets `S, T, U ⊆ ℤ` and any `u : ℤ` such that either `U = ∅` or `[u, u + |U|)` is centered
within `1/2` of `(|S| + |T| - 2) / 2`, the number of pairs `(s, t) ∈ S × T` with `s + t ∈ U` is at
most the number of pairs in `[0, |S|) × [0, |T|)` whose sum lies in `[u, u + |U|)`. -/
theorem card_two_sum_le_of_centered (S T U : Finset ℤ) (u : ℤ)
    (hu : U.card = 0 ∨ |2 * u + U.card - 1 - ((S.card : ℤ) + T.card - 2)| ≤ 1) :
    ((S ×ˢ T).filter fun p ↦ p.1 + p.2 ∈ U).card ≤
      ((Ico (0 : ℤ) S.card ×ˢ Ico (0 : ℤ) T.card).filter fun p ↦
        p.1 + p.2 ∈ Ico u (u + U.card)).card := by
  set m := S.card
  set n := T.card
  set s := S.orderEmbOfFin (rfl : S.card = m)
  set t := T.orderEmbOfFin (rfl : T.card = n)
  have hLHS :
      ((S ×ˢ T).filter fun p ↦ p.1 + p.2 ∈ U).card =
        (univ.filter fun p : Fin m × Fin n ↦ s p.1 + t p.2 ∈ U).card := by
    symm
    refine card_bij (fun p _ ↦ (s p.1, t p.2)) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨mem_product.mpr ⟨orderEmbOfFin_mem S rfl p.1, orderEmbOfFin_mem T rfl p.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (s.injective h.1) (t.injective h.2)
    · intro x hx
      rw [mem_filter, mem_product] at hx
      have hx1 : x.1 ∈ Set.range s := by rw [range_orderEmbOfFin]; exact hx.1.1
      have hx2 : x.2 ∈ Set.range t := by rw [range_orderEmbOfFin]; exact hx.1.2
      rcases hx1 with ⟨i, hi⟩
      rcases hx2 with ⟨j, hj⟩
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      dsimp
      rw [hi, hj]
      exact hx.2
  have hRHS :
      ((Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) n).filter fun p ↦
          p.1 + p.2 ∈ Ico u (u + U.card)).card =
        (univ.filter fun p : Fin m × Fin n ↦
          (p.1 : ℤ) + (p.2 : ℤ) ∈ Ico u (u + U.card)).card := by
    symm
    refine card_bij (fun p _ ↦ ((p.1 : ℤ), (p.2 : ℤ))) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
        mem_Ico.mpr ⟨by omega, by omega⟩⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (Int.ofNat.inj h.1)) (Fin.ext (Int.ofNat.inj h.2))
    · intro x hx
      rw [mem_filter, mem_product, mem_Ico, mem_Ico] at hx
      refine ⟨(⟨x.1.toNat, by omega⟩, ⟨x.2.toNat, by omega⟩), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        dsimp
        have : (x.1.toNat : ℤ) + (x.2.toNat : ℤ) = x.1 + x.2 := by omega
        rw [this]
        exact hx.2
      · ext <;> dsimp <;> omega
  rw [hLHS, hRHS, card_univ_eq_sum_hookFiber, card_univ_eq_sum_hookFiber]
  refine sum_le_sum fun c hc ↦ ?_
  rw [card_hookFiber_std_filter_eq (mem_range.mp hc) u U.card hu]
  exact card_hookFiber_filter_le s t U c

/-- **Two-set hook-chain convolution majorization**: for any finite subsets `S, T, U ⊆ ℤ`, the
number of pairs `(s, t) ∈ S × T` with `s + t ∈ U` is at most the number of pairs in
`[0, |S|) × [0, |T|)` whose sum lies in the centered interval of length `|U|` around
`(|S| + |T| - 2) / 2`. -/
theorem sum_card_two_sum_le_range (S T U : Finset ℤ) :
    ((S ×ˢ T).filter fun p ↦ p.1 + p.2 ∈ U).card ≤
      ((Ico (0 : ℤ) S.card ×ˢ Ico (0 : ℤ) T.card).filter fun p ↦
        p.1 + p.2 ∈ Ico (((S.card : ℤ) + T.card - U.card - 1) / 2)
          (((S.card : ℤ) + T.card - U.card - 1) / 2 + U.card)).card := by
  refine card_two_sum_le_of_centered S T U (((S.card : ℤ) + T.card - U.card - 1) / 2) ?_
  by_cases hu : U.card = 0
  · exact Or.inl hu
  · right
    rw [abs_le]
    omega

/-! ### 3. Symmetry and Unimodality on Discrete Intervals -/

/-- Reflection symmetry of `intTupleSumCount` on `Finset.Ico 0 n` around `ℓ * (n - 1) / 2`. -/
theorem intTupleSumCount_Ico_symm {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount (Ico (0 : ℤ) n) ℓ (((ℓ * (n - 1) : ℕ) : ℤ) - x) =
      intTupleSumCount (Ico (0 : ℤ) n) ℓ x := by
  simp only [intTupleSumCount_def]
  refine card_bij (fun a _ i ↦ ((n : ℤ) - 1) - a i) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter, Fintype.mem_piFinset] at ha ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := mem_Ico.mp (ha.1 i)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · simp only [sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ha.2]
      push_cast [Nat.cast_sub hn]
      ring
  · intro a₁ _ a₂ _ h
    funext i
    have hi : ((n : ℤ) - 1) - a₁ i = ((n : ℤ) - 1) - a₂ i := congrFun h i
    omega
  · intro b hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    refine ⟨fun i ↦ ((n : ℤ) - 1) - b i, ?_, by funext i; simp⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := mem_Ico.mp (hb.1 i)
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · simp only [sum_sub_distrib, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hb.2]
      push_cast [Nat.cast_sub hn]
      ring

private lemma intTupleSumCount_Ico_step_identity {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount (Ico (0 : ℤ) n) (ℓ + 1) (x + 1) +
        intTupleSumCount (Ico (0 : ℤ) n) ℓ (x + 1 - n) =
      intTupleSumCount (Ico (0 : ℤ) n) (ℓ + 1) x +
        intTupleSumCount (Ico (0 : ℤ) n) ℓ (x + 1) := by
  rw [intTupleSumCount_succ, intTupleSumCount_succ]
  have h1 :
      ∑ b ∈ Ico (0 : ℤ) n, intTupleSumCount (Ico (0 : ℤ) n) ℓ (x + 1 - b) =
        intTupleSumCount (Ico (0 : ℤ) n) ℓ (x + 1) +
          ∑ c ∈ Ico (0 : ℤ) ((n : ℤ) - 1), intTupleSumCount (Ico (0 : ℤ) n) ℓ (x - c) := by
    have hsplit : Ico (0 : ℤ) n = insert (0 : ℤ) (Ico (1 : ℤ) n) := by
      ext z
      simp only [mem_Ico, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp)]
    congr 1
    · simp
    · refine sum_bij (fun b _ ↦ b - 1) ?_ ?_ ?_ ?_
      · intro b hb; rw [mem_Ico] at hb ⊢; omega
      · intro b₁ _ b₂ _ (h : b₁ - 1 = b₂ - 1); omega
      · intro c hc; rw [mem_Ico] at hc; exact ⟨c + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b _; congr 1; omega
  have h2 :
      ∑ c ∈ Ico (0 : ℤ) n, intTupleSumCount (Ico (0 : ℤ) n) ℓ (x - c) =
        (∑ c ∈ Ico (0 : ℤ) ((n : ℤ) - 1), intTupleSumCount (Ico (0 : ℤ) n) ℓ (x - c)) +
          intTupleSumCount (Ico (0 : ℤ) n) ℓ (x + 1 - n) := by
    have hsplit : Ico (0 : ℤ) n = insert ((n : ℤ) - 1) (Ico (0 : ℤ) ((n : ℤ) - 1)) := by
      ext z
      simp only [mem_Ico, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp)]
    have harg : x - ((n : ℤ) - 1) = x + 1 - n := by omega
    rw [harg]
    omega
  omega

private lemma unimodal_of_symm_and_step {h : ℤ → ℕ} {M : ℤ}
    (hsym : ∀ x, h (M - x) = h x)
    (hstep : ∀ x, 2 * (x + 1) ≤ M + 1 → h x ≤ h (x + 1)) :
    ∀ {u v : ℤ}, |2 * u - M| ≤ |2 * v - M| → h v ≤ h u := by
  have hmono : ∀ k : ℕ, ∀ v : ℤ, 2 * (v + k) ≤ M + 1 → h v ≤ h (v + k) := by
    intro k
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v hv
      have h1 : h v ≤ h (v + k) := ih v (by omega)
      have h2 : h (v + k) ≤ h (v + k + 1) := hstep (v + k) (by omega)
      have heq : v + ↑(k + 1) = v + k + 1 := by omega
      rw [heq]
      exact h1.trans h2
  intro u v huv
  set u' : ℤ := if 2 * u ≤ M then u else M - u
  set v' : ℤ := if 2 * v ≤ M then v else M - v
  have hu_eq : h u' = h u := by dsimp [u']; split_ifs <;> [rfl; exact hsym u]
  have hv_eq : h v' = h v := by dsimp [v']; split_ifs <;> [rfl; exact hsym v]
  have hvle : v' ≤ u' ∧ 2 * u' ≤ M + 1 := by
    simp only [abs_eq_max_neg] at huv
    dsimp [u', v']
    split_ifs <;> omega
  rw [← hv_eq, ← hu_eq]
  have hdiff : v' + (u' - v').toNat = u' := by omega
  rw [← hdiff]
  exact hmono (u' - v').toNat v' (by rw [hdiff]; exact hvle.2)

/-- **Symmetry and unimodality on `[0, n)`**: `intTupleSumCount (Ico 0 n) ℓ` increases
monotonically as the target `u` moves closer to the midpoint `ℓ * (n - 1) / 2`. -/
theorem intTupleSumCount_Ico_le_of_abs_le {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ∀ {u v : ℤ},
      |2 * u - ((ℓ * (n - 1) : ℕ) : ℤ)| ≤ |2 * v - ((ℓ * (n - 1) : ℕ) : ℤ)| →
        intTupleSumCount (Ico (0 : ℤ) n) ℓ v ≤ intTupleSumCount (Ico (0 : ℤ) n) ℓ u := by
  induction ℓ with
  | zero =>
    refine unimodal_of_symm_and_step (intTupleSumCount_Ico_symm hn 0) ?_
    intro x hx
    simp only [Nat.zero_mul, Nat.cast_zero] at hx
    simp only [intTupleSumCount_zero]
    split_ifs <;> omega
  | succ ℓ ih =>
    refine unimodal_of_symm_and_step (intTupleSumCount_Ico_symm hn (ℓ + 1)) ?_
    intro x hx
    have hM : (((ℓ + 1) * (n - 1) : ℕ) : ℤ) = ((ℓ * (n - 1) : ℕ) : ℤ) + ((n : ℤ) - 1) := by
      push_cast [Nat.cast_sub hn]
      ring
    rw [hM] at hx
    have habs :
        |2 * (x + 1) - ((ℓ * (n - 1) : ℕ) : ℤ)| ≤
          |2 * (x + 1 - n) - ((ℓ * (n - 1) : ℕ) : ℤ)| := by
      simp only [abs_eq_max_neg]
      omega
    have hle := ih habs
    have hid := intTupleSumCount_Ico_step_identity hn ℓ x
    omega

/-! ### 4. Discrete Abel Summation and `ℓ`-Fold Interval Majorization -/

private lemma abel_majorization :
    ∀ (N : ℕ) (a b u : ℕ → ℕ),
      (∀ i, i + 1 < N → u (i + 1) ≤ u i) →
      (∀ q, q ≤ N → ∑ i ∈ range q, a i ≤ ∑ i ∈ range q, b i) →
      ∑ i ∈ range N, a i * u i ≤ ∑ i ∈ range N, b i * u i
  | 0, _, _, _, _, _ => by simp
  | M + 1, a, b, u, hu, hab => by
    have hmin : ∀ i, i ≤ M → u M ≤ u i := by
      intro i hi
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
      subst hk
      clear hi
      induction k with
      | zero => simp
      | succ k ihk =>
        exact (hu (i + k) (by omega)).trans (ihk (fun j hj ↦ hu j (by omega))
          (fun q hq ↦ hab q (by omega)))
    set u' : ℕ → ℕ := fun i ↦ u i - u M
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ i ∈ range (M + 1), f i * u i =
          (∑ i ∈ range M, f i * u' i) + (∑ i ∈ range (M + 1), f i) * u M := by
      intro f
      have hpoint : ∑ i ∈ range (M + 1), f i * u i =
          (∑ i ∈ range (M + 1), f i * u' i) + ∑ i ∈ range (M + 1), f i * u M := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        have hle : u M ≤ u i := hmin i (Nat.lt_succ_iff.mp (mem_range.mp hi))
        dsimp [u']
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      rw [hpoint, sum_mul]
      congr 1
      rw [sum_range_succ]
      simp [u']
    rw [hsplit a, hsplit b]
    refine Nat.add_le_add ?_ (Nat.mul_le_mul_right (u M) (hab (M + 1) le_rfl))
    refine abel_majorization M a b u' (fun i hi ↦ ?_) (fun q hq ↦ hab q (by omega))
    have h1 := hu i (by omega)
    dsimp [u']
    omega

private lemma exists_antitone_enum :
    ∀ (N : ℕ) (F : Finset ℤ) (_ : F.card = N) (w : ℤ → ℕ),
      ∃ e : ℕ → ℤ,
        Set.InjOn e (range N) ∧
        (range N).image e = F ∧
        (∀ i, i + 1 < N → w (e (i + 1)) ≤ w (e i))
  | 0, F, hF, _ => ⟨fun _ ↦ 0, by simp, by simp [card_eq_zero.mp hF], by simp⟩
  | M + 1, F, hF, w => by
    have hne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨y₀, hy₀, hmax⟩ := exists_max_image F w hne
    set F' := F.erase y₀
    have hF' : F'.card = M := by rw [card_erase_of_mem hy₀, hF]; rfl
    obtain ⟨e', hinj', himg', hant'⟩ := exists_antitone_enum M F' hF' w
    let e : ℕ → ℤ := fun k ↦ match k with | 0 => y₀ | k + 1 => e' k
    have hy₀_not : ∀ k < M, e' k ≠ y₀ := by
      intro k hk heq
      have hmem : e' k ∈ F' := himg' ▸ mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
      dsimp only [F'] at hmem
      rw [heq] at hmem
      exact notMem_erase y₀ F hmem
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      simp only [mem_coe, mem_range] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact absurd hij.symm (hy₀_not j (by omega))
      | succ i =>
        cases j with
        | zero => exact absurd hij (hy₀_not i (by omega))
        | succ j =>
          exact congrArg Nat.succ (hinj' (mem_coe.mpr (mem_range.mpr (by omega)))
            (mem_coe.mpr (mem_range.mpr (by omega))) hij)
    · ext z
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        cases k with
        | zero => exact hy₀
        | succ k =>
          have : e' k ∈ F' := himg' ▸ mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
          exact erase_subset y₀ F this
      · intro hz
        by_cases hzy : z = y₀
        · exact ⟨0, by omega, hzy.symm⟩
        · have hz' : z ∈ F' := mem_erase.mpr ⟨hzy, hz⟩
          rw [← himg'] at hz'
          rcases mem_image.mp hz' with ⟨k, hk, rfl⟩
          exact ⟨k + 1, by rw [mem_range] at hk; omega, rfl⟩
    · intro i hi
      cases i with
      | zero =>
        have h0 : e' 0 ∈ F' := himg' ▸ mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
        exact hmax (e' 0) (erase_subset y₀ F h0)
      | succ i => exact hant' i (by omega)

private lemma sum_intTupleSumCount_succ_eq_fiber (X B F : Finset ℤ) (ℓ : ℕ)
    (hF : ∀ x ∈ X, ∀ b ∈ B, x - b ∈ F) :
    ∑ x ∈ X, intTupleSumCount B (ℓ + 1) x =
      ∑ y ∈ F, intTupleSumCount B ℓ y * ((X ×ˢ B).filter fun p ↦ p.1 - p.2 = y).card := by
  simp_rw [intTupleSumCount_succ, ← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ ↦ p.1 - p.2)
    (fun p hp ↦ hF p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)]
  refine sum_congr rfl fun y _ ↦ ?_
  have : ∀ p ∈ (X ×ˢ B).filter (fun p : ℤ × ℤ ↦ p.1 - p.2 = y),
      intTupleSumCount B ℓ (p.1 - p.2) = intTupleSumCount B ℓ y :=
    fun p hp ↦ congrArg (intTupleSumCount B ℓ) (mem_filter.mp hp).2
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

private lemma sum_diff_weight_le_leftCenteredIco (A S : Finset ℤ) (M : ℤ) (Y : Finset ℤ) :
    ∑ y ∈ Y, ((S ×ˢ A).filter fun p ↦ p.1 - p.2 = y).card ≤
      ∑ y ∈ leftCenteredIco M Y.card,
        ((leftCenteredIco (M + ((A.card : ℤ) - 1)) S.card ×ˢ Ico (0 : ℤ) A.card).filter
          fun p ↦ p.1 - p.2 = y).card := by
  set m := S.card
  set n := A.card
  set q := Y.card
  set s₀ := (M + ((n : ℤ) - 1) - m + 1) / 2
  set u₀ := (M - q + 1) / 2
  have hsum_eq : ∀ (X B Z : Finset ℤ),
      ∑ y ∈ Z, ((X ×ˢ B).filter fun p ↦ p.1 - p.2 = y).card =
        ((X ×ˢ B).filter fun p ↦ p.1 - p.2 ∈ Z).card := by
    intro X B Z
    symm
    rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ ↦ p.1 - p.2) (t := Z)
      (fun p hp ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp hp)).2)]
    refine sum_congr rfl fun y hy ↦ congrArg card ?_
    ext p
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩⟩
  rw [hsum_eq, hsum_eq]
  set B := A.image (fun a ↦ ((n : ℤ) - 1) - a)
  have hBcard : B.card = n :=
    card_image_of_injective A (fun a₁ a₂ (h : ((n : ℤ) - 1) - a₁ = ((n : ℤ) - 1) - a₂) ↦ by omega)
  set U := Y.image (fun y ↦ y + ((n : ℤ) - 1))
  have hUcard : U.card = q :=
    card_image_of_injective Y (fun y₁ y₂ (h : y₁ + ((n : ℤ) - 1) = y₂ + ((n : ℤ) - 1)) ↦ by omega)
  have hLHS :
      ((S ×ˢ A).filter fun p ↦ p.1 - p.2 ∈ Y).card =
        ((S ×ˢ B).filter fun p ↦ p.1 + p.2 ∈ U).card := by
    refine card_bij (fun p _ ↦ (p.1, ((n : ℤ) - 1) - p.2)) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter, mem_product] at hp ⊢
      refine ⟨⟨hp.1.1, mem_image.mpr ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
      refine mem_image.mpr ⟨p.1 - p.2, hp.2, ?_⟩
      dsimp
      omega
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by have h2 := h.2; omega)
    · intro x hx
      rw [mem_filter, mem_product] at hx
      rcases mem_image.mp hx.1.2 with ⟨a, ha, hab⟩
      rcases mem_image.mp hx.2 with ⟨y, hy, hxy⟩
      refine ⟨(x.1, a), ?_, Prod.ext rfl hab⟩
      rw [mem_filter, mem_product]
      refine ⟨⟨hx.1.1, ha⟩, ?_⟩
      have : x.1 - a = y := by omega
      exact this ▸ hy
  have hRHS :
      ((leftCenteredIco (M + ((n : ℤ) - 1)) m ×ˢ Ico (0 : ℤ) n).filter
          fun p ↦ p.1 - p.2 ∈ leftCenteredIco M q).card =
        ((Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) n).filter fun p ↦
          p.1 + p.2 ∈ Ico (u₀ + ((n : ℤ) - 1) - s₀) (u₀ + ((n : ℤ) - 1) - s₀ + q)).card := by
    refine card_bij (fun p _ ↦ (p.1 - s₀, ((n : ℤ) - 1) - p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, leftCenteredIco, mem_Ico] at hp ⊢
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext (by have h1 := h.1; omega) (by have h2 := h.2; omega)
    · intro x hx
      simp only [mem_filter, mem_product, mem_Ico] at hx
      refine ⟨(x.1 + s₀, ((n : ℤ) - 1) - x.2), ?_, by ext <;> dsimp <;> omega⟩
      simp only [mem_filter, mem_product, leftCenteredIco, mem_Ico]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩
  rw [hLHS, hRHS]
  have hbound := card_two_sum_le_of_centered S B U (u₀ + ((n : ℤ) - 1) - s₀) ?_
  · simpa only [hBcard, hUcard] using hbound
  · rw [hBcard, hUcard]
    by_cases hq : q = 0
    · exact Or.inl hq
    · right
      rw [abs_le]
      omega

/-- **`ℓ`-fold discrete interval majorization (sum form)**: for any nonempty `A : Finset ℤ`,
target set `S : Finset ℤ`, and `ℓ : ℕ`, the sum of `intTupleSumCount A ℓ` over `S` is bounded
above by the sum of `intTupleSumCount (Ico 0 |A|) ℓ` over the centered interval of length `|S|`
around `ℓ(|A| - 1)/2`. -/
theorem sum_intTupleSumCount_le_range {A : Finset ℤ} (hA : A.Nonempty) (S : Finset ℤ) (ℓ : ℕ) :
    ∑ x ∈ S, intTupleSumCount A ℓ x ≤
      ∑ x ∈ Ico ((((ℓ * (A.card - 1) : ℕ) : ℤ) - S.card + 1) / 2)
          ((((ℓ * (A.card - 1) : ℕ) : ℤ) - S.card + 1) / 2 + S.card),
        intTupleSumCount (Ico (0 : ℤ) A.card) ℓ x := by
  have hn : 1 ≤ A.card := card_pos.mpr hA
  change ∑ x ∈ S, intTupleSumCount A ℓ x ≤
    ∑ x ∈ leftCenteredIco ((ℓ * (A.card - 1) : ℕ) : ℤ) S.card,
      intTupleSumCount (Ico (0 : ℤ) A.card) ℓ x
  induction ℓ generalizing S with
  | zero =>
    simp only [Nat.zero_mul, Nat.cast_zero, intTupleSumCount_zero, sum_boole, filter_eq']
    by_cases hS : S.card = 0
    · rw [card_eq_zero.mp hS]
      simp [leftCenteredIco]
    · have h0 : (0 : ℤ) ∈ leftCenteredIco 0 S.card := by
        simp only [leftCenteredIco, mem_Ico]
        omega
      split_ifs <;> simp_all
  | succ ℓ ih =>
    set n := A.card
    set m := S.card
    set M : ℤ := ((ℓ * (n - 1) : ℕ) : ℤ)
    have hMsucc : (((ℓ + 1) * (n - 1) : ℕ) : ℤ) = M + ((n : ℤ) - 1) := by
      dsimp [M]
      push_cast [Nat.cast_sub hn]
      ring
    rw [hMsucc]
    set Jstar := leftCenteredIco (M + ((n : ℤ) - 1)) m
    set w : ℤ → ℕ := fun y ↦ ((S ×ˢ A).filter fun p ↦ p.1 - p.2 = y).card
    set wStar : ℤ → ℕ := fun y ↦ ((Jstar ×ˢ Ico (0 : ℤ) n).filter fun p ↦ p.1 - p.2 = y).card
    set g : ℤ → ℕ := intTupleSumCount A ℓ
    set h : ℤ → ℕ := intTupleSumCount (Ico (0 : ℤ) n) ℓ
    set F := (S ×ˢ A).image fun p ↦ p.1 - p.2
    set N := F.card
    have hLHS : ∑ x ∈ S, intTupleSumCount A (ℓ + 1) x = ∑ y ∈ F, g y * w y :=
      sum_intTupleSumCount_succ_eq_fiber S A F ℓ
        (fun x hx b hb ↦ mem_image.mpr ⟨(x, b), mem_product.mpr ⟨hx, hb⟩, rfl⟩)
    obtain ⟨e, hinj, himg, hant_w⟩ := exists_antitone_enum N F rfl w
    have hLHS_enum : ∑ y ∈ F, g y * w y = ∑ i ∈ range N, g (e i) * w (e i) := by
      rw [← himg, sum_image hinj]
    have hstep1 :
        ∑ i ∈ range N, g (e i) * w (e i) ≤ ∑ i ∈ range N, h (spiral M i) * w (e i) := by
      refine abel_majorization N (fun i ↦ g (e i)) (fun i ↦ h (spiral M i)) (fun i ↦ w (e i))
        hant_w fun q hq ↦ ?_
      have hinj_q : Set.InjOn e (range q) := hinj.mono (coe_subset.mpr (range_mono hq))
      have hcard_q : ((range q).image e).card = q := by
        rw [card_image_of_injOn hinj_q, card_range]
      rw [← sum_image hinj_q, sum_range_spiral]
      simpa only [hcard_q] using ih ((range q).image e)
    have hant_h : ∀ i, i + 1 < N → h (spiral M (i + 1)) ≤ h (spiral M i) := fun i _ ↦
      intTupleSumCount_Ico_le_of_abs_le hn ℓ
        (abs_two_mul_spiral_mono M M (Or.inl rfl) (Nat.le_succ i))
    have hstep2 :
        ∑ i ∈ range N, h (spiral M i) * w (e i) ≤
          ∑ i ∈ range N, h (spiral M i) * wStar (spiral M i) := by
      simp_rw [Nat.mul_comm (h _)]
      refine abel_majorization N (fun i ↦ w (e i)) (fun i ↦ wStar (spiral M i))
        (fun i ↦ h (spiral M i)) (fun i hi ↦ hant_h i hi) fun q hq ↦ ?_
      have hinj_q : Set.InjOn e (range q) := hinj.mono (coe_subset.mpr (range_mono hq))
      have hcard_q : ((range q).image e).card = q := by
        rw [card_image_of_injOn hinj_q, card_range]
      rw [← sum_image hinj_q, sum_range_spiral]
      simpa only [hcard_q] using sum_diff_weight_le_leftCenteredIco A S M ((range q).image e)
    have hstep2' :
        ∑ i ∈ range N, g (e i) * w (e i) ≤
          ∑ y ∈ leftCenteredIco M N, h y * wStar y := by
      have htmp := hstep1.trans hstep2
      rwa [← sum_range_spiral M N (fun y ↦ h y * wStar y)]
    set Fstar := leftCenteredIco M N ∪ (Jstar ×ˢ Ico (0 : ℤ) n).image (fun p ↦ p.1 - p.2)
    have hRHS :
        ∑ x ∈ Jstar, intTupleSumCount (Ico (0 : ℤ) n) (ℓ + 1) x =
          ∑ y ∈ Fstar, h y * wStar y :=
      sum_intTupleSumCount_succ_eq_fiber Jstar (Ico (0 : ℤ) n) Fstar ℓ (fun x hx b hb ↦
        mem_union_right _ (mem_image.mpr ⟨(x, b), mem_product.mpr ⟨hx, hb⟩, rfl⟩))
    rw [hLHS, hLHS_enum, hRHS]
    exact hstep2'.trans
      (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ ↦ Nat.zero_le _))

/-- **`ℓ`-fold discrete interval majorization (`piFinset` cardinality form)**: for any nonempty
`A : Finset ℤ`, target set `S : Finset ℤ`, and `ℓ : ℕ`, the number of tuples `a ∈ A^ℓ` with
`∑ i, a i ∈ S` is bounded above by the number of tuples in `[0, |A|)^ℓ` whose sum lies in the
centered interval of length `|S|` around `ℓ(|A| - 1)/2`. -/
theorem card_pi_sum_mem_le_range {A : Finset ℤ} (hA : A.Nonempty) (S : Finset ℤ) (ℓ : ℕ) :
    ((Fintype.piFinset fun _ : Fin ℓ ↦ A).filter fun a ↦ (∑ i : Fin ℓ, a i) ∈ S).card ≤
      ((Fintype.piFinset fun _ : Fin ℓ ↦ Ico (0 : ℤ) A.card).filter fun a ↦
        (∑ i : Fin ℓ, a i) ∈
          Ico ((((ℓ * (A.card - 1) : ℕ) : ℤ) - S.card + 1) / 2)
            ((((ℓ * (A.card - 1) : ℕ) : ℤ) - S.card + 1) / 2 + S.card)).card := by
  rw [← sum_intTupleSumCount_eq_card_filter_mem, ← sum_intTupleSumCount_eq_card_filter_mem]
  exact sum_intTupleSumCount_le_range hA S ℓ

/-! ### 5. Pointwise Midpoint Maximum and Strict Sharpness Witness -/

/-- **Pointwise discrete rearrangement inequality (Leader–Radcliffe)**: for any nonempty finite
subset `A ⊆ ℤ`, `ℓ : ℕ`, and `x : ℤ`, the number of `ℓ`-tuples in `A^ℓ` summing to `x` is at most
the number of `ℓ`-tuples in `[0, |A|)^ℓ` summing to the midpoint `⌊ℓ(|A| - 1)/2⌋`. -/
theorem card_pi_sum_eq_le_range_mid {A : Finset ℤ} (hA : A.Nonempty) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount A ℓ x ≤
      intTupleSumCount (Ico (0 : ℤ) A.card) ℓ ((ℓ * (A.card - 1) / 2 : ℕ) : ℤ) := by
  have h := sum_intTupleSumCount_le_range hA {x} ℓ
  rw [sum_singleton, card_singleton] at h
  have hmid :
      ((((ℓ * (A.card - 1) : ℕ) : ℤ) - (1 : ℕ) + 1) / 2) =
        ((ℓ * (A.card - 1) / 2 : ℕ) : ℤ) := by
    omega
  have hsing :
      Ico ((ℓ * (A.card - 1) / 2 : ℕ) : ℤ) (((ℓ * (A.card - 1) / 2 : ℕ) : ℤ) + 1) =
        {((ℓ * (A.card - 1) / 2 : ℕ) : ℤ)} := by
    ext z; simp only [mem_Ico, mem_singleton]; omega
  rw [hmid, Nat.cast_one, hsing, sum_singleton] at h
  exact h

/-- For `n ≥ 1`, `ℓ : ℕ`, and any `x : ℤ`, `intTupleSumCount (Ico 0 n) ℓ x` attains its global
maximum at the midpoint `⌊ℓ(n - 1)/2⌋`. -/
theorem card_pi_sum_range_eq_le_mid {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (x : ℤ) :
    intTupleSumCount (Ico (0 : ℤ) n) ℓ x ≤
      intTupleSumCount (Ico (0 : ℤ) n) ℓ ((ℓ * (n - 1) / 2 : ℕ) : ℤ) := by
  have hcard : (Ico (0 : ℤ) n).card = n := by rw [Int.card_Ico]; omega
  have hne : (Ico (0 : ℤ) n).Nonempty := card_pos.mp (by omega)
  simpa only [hcard] using card_pi_sum_eq_le_range_mid hne ℓ x

/-- **Strict sharpness witness**: for the non-interval set `A = {0, 1, 3}` of size `3` and
`ℓ = 3`, every target `x : ℤ` has strictly fewer `3`-tuple representations in `A^3` (at most `6`)
than the midpoint count `7` achieved by `{0, 1, 2}` at `x = 3`. -/
theorem intTupleSumCount_zero_one_three_lt_mid (x : ℤ) :
    intTupleSumCount ({0, 1, 3} : Finset ℤ) 3 x <
      intTupleSumCount (Ico (0 : ℤ) 3) 3 3 := by
  have hmid : intTupleSumCount (Ico (0 : ℤ) 3) 3 3 = 7 := by decide
  rw [hmid]
  by_cases hx : 0 ≤ x ∧ x ≤ 9
  · rcases hx with ⟨hx0, hx9⟩
    interval_cases x <;> decide
  · have hzero : intTupleSumCount ({0, 1, 3} : Finset ℤ) 3 x = 0 := by
      rw [intTupleSumCount_def, card_eq_zero, filter_eq_empty_iff]
      intro a ha hsum
      rw [Fintype.mem_piFinset] at ha
      have h0 := ha 0
      have h1 := ha 1
      have h2 := ha 2
      simp only [mem_insert, mem_singleton] at h0 h1 h2
      rw [Fin.sum_univ_three] at hsum
      omega
    omega

end Finset
