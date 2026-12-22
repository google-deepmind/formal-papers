/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Harmonic.Defs

/-!
# Maximum-of-Minimums Lattice Identities and Alternating Binomial-Harmonic Sums

This module develops two general combinatorial and algebraic tools, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Maximum-of-minimums and minimum-of-maximums identities on finite sets**:
   For any nonempty finite subset $s$ of an index type $\iota$ and a map $f : \iota \to \alpha$
   into a linearly ordered commutative additive group,
   $$\sup'_{i \in s} f(i)
     = \sum_{\emptyset \neq t \subseteq s} (-1)^{|t| - 1} \cdot \inf'_{i \in t} f(i),$$
   together with the dual minimum-of-maximums formula, cardinality-grouped versions, and
   real-valued specializations.
2. **Alternating binomial-harmonic and multiple-reciprocal identities**:
   For all integers $n \ge 1$ and $r \ge 0$,
   $$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r}
     = \sum_{1 \le i_1 \le i_2 \le \dots \le i_r \le n} \frac{1}{i_1 i_2 \cdots i_r},$$
   established via a two-parameter finite polynomial identity
   $$\sum_{k=1}^n (-1)^{k-1} \binom{n}{k} \frac{x^k}{k}
     = \sum_{k=1}^n \frac{1 - (1 - x)^k}{k}$$
   and Pascal-identity recursion, together with specializations at $r = 1$ (giving $H_n$),
   $r = 2$ (giving $\sum_{1 \le j \le k \le n} \frac{1}{jk}$), the symmetric double-sum identity
   $2 \sum_{1 \le j \le k \le n} \frac{1}{jk} = H_{n,2} + H_n^2$, and strict-inequality
   sharpness counterexamples.

## Main definitions

* `Harmonic.iteratedReciprocalSum`: `r`-fold nested harmonic sum over `ℚ`.
* `Harmonic.nondecreasingIccTuples`: finite set of nondecreasing `r`-tuples in `{1, ..., n}^r`.

## Main results

* `Finset.sup'_eq_sum_powerset_inf'`, `Finset.inf'_eq_sum_powerset_sup'`,
  `Finset.sup'_eq_sum_powersetCard_inf'`, `Finset.sup'_eq_sum_powerset_inf'_real`:
  maximum-of-minimums and minimum-of-maximums identities on nonempty finite sets.
* `Harmonic.iteratedReciprocalSum_one_right`, `Harmonic.iteratedReciprocalSum_two_right`,
  `Harmonic.iteratedReciprocalSum_eq_sum_nondecreasingIccTuples`:
  specializations at `r = 1, 2` and equivalence with nondecreasing-tuple reciprocal sums.
* `Harmonic.sum_neg_one_pow_mul_choose_div_pow`,
  `Harmonic.sum_neg_one_pow_mul_choose_div_pow_eq_tupleSum`,
  `Harmonic.sum_neg_one_pow_mul_choose_div_pow_real`,
  `Harmonic.sum_neg_one_pow_mul_choose_div_eq_harmonic`,
  `Harmonic.sum_neg_one_pow_mul_choose_div_sq_eq`:
  alternating binomial-harmonic identities of arbitrary order `r` and specializations `r = 1, 2`.
* `Harmonic.two_mul_sum_Icc_inv_mul_eq_rat`, `Harmonic.two_mul_sum_Icc_inv_mul_eq`:
  symmetric double-sum harmonic identities.
* `Harmonic.sum_neg_one_pow_mul_choose_div_sq_two_ne_strict`:
  sharpness witness showing strict index inequalities `i₁ < i₂` fail at `n = 2, r = 2`.

## References

* L. Comtet (1974), *Advanced Combinatorics*, Springer, doi:10.1007/978-94-010-2196-8.
* R. P. Stanley (2011), *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  doi:10.1017/cbo9781139058520.
* A. Sofo and H. M. Srivastava (2010), *Identities for the harmonic numbers and binomial
  coefficients*, The Ramanujan Journal **25**, no. 1, 93–113, doi:10.1007/s11139-010-9228-3.
* M. Genčev (2011), *Binomial sums involving harmonic numbers*, Mathematica Slovaca **61** (2011),
  no. 2, 215–226, doi:10.2478/s12175-011-0006-5.
* J. Choi (2013), *Finite summation formulas involving binomial coefficients, harmonic numbers and
  generalized harmonic numbers*, Journal of Inequalities and Applications **2013** (2013),
  doi:10.1186/1029-242x-2013-49.
* Rohit Pandey, *The mean and variance in coupons required to complete a collection*,
  arXiv:2003.04720 (2020) (source licensed under CC BY 4.0).

## Tags

inclusion-exclusion, maximum-of-minimums, binomial sums, harmonic numbers, multiple harmonic sums
-/

public section

/-! ### Maximum-of-Minimums and Minimum-of-Maximums Identities -/

namespace Finset

section MaxMin

variable {ι α : Type*} [LinearOrder α] [AddCommGroup α]

omit [AddCommGroup α] in
private lemma min_sup'_eq (x : α) (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    min x (s.sup' hs f) = s.sup' hs (fun i ↦ min x (f i)) := by
  apply le_antisymm
  · obtain ⟨i, hi, hsup⟩ := exists_mem_eq_sup' hs f
    rw [hsup]
    exact le_sup' (fun j ↦ min x (f j)) hi
  · refine sup'_le hs _ fun i hi ↦ le_min (min_le_left _ _) ?_
    exact (min_le_right _ _).trans (le_sup' f hi)

omit [AddCommGroup α] in
private lemma inf'_insert_min [DecidableEq ι] (a : ι) (t : Finset ι) (ht : t.Nonempty)
    (f : ι → α) :
    (insert a t).inf' (insert_nonempty a t) f = t.inf' ht (fun i ↦ min (f a) (f i)) := by
  rw [inf'_insert ht]
  apply le_antisymm
  · exact le_inf' ht _ fun _ hi ↦ min_le_min_left (f a) (inf'_le f hi)
  · have ⟨i₀, hi₀⟩ := ht
    refine le_min
      ((inf'_le (fun j ↦ min (f a) (f j)) hi₀).trans (min_le_left (f a) (f i₀)))
      (le_inf' ht _ fun i hi ↦
        (inf'_le (fun j ↦ min (f a) (f j)) hi).trans (min_le_right (f a) (f i)))

private def inf'0 (t : Finset ι) (f : ι → α) : α :=
  if ht : t.Nonempty then t.inf' ht f else 0

private lemma inf'0_eq {t : Finset ι} (ht : t.Nonempty) (f : ι → α) :
    inf'0 t f = t.inf' ht f :=
  dite_eq_left ht

omit [LinearOrder α] in
private lemma sum_powerset_nonempty_insert [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (g : Finset ι → α) :
    (∑ t ∈ (insert a s).powerset.filter Finset.Nonempty, g t) =
      g {a} +
        (∑ t ∈ s.powerset.filter Finset.Nonempty, g t) +
        (∑ t ∈ s.powerset.filter Finset.Nonempty, g (insert a t)) := by
  -- Step 1: decompose nonempty subsets of `insert a s` into `{a}`, subsets of `s`, and
  -- `insert a t` for nonempty `t ⊆ s`.
  have hpart : (insert a s).powerset.filter Finset.Nonempty =
      insert {a} ((s.powerset.filter Finset.Nonempty) ∪
        (s.powerset.filter Finset.Nonempty).image (insert a)) := by
    ext t
    simp only [mem_filter, mem_powerset, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨htsub, htne⟩
      by_cases hat : a ∈ t
      · have hsub : t.erase a ⊆ s := by
          intro x hx
          rcases mem_insert.mp (htsub (erase_subset a t hx)) with hxa | hxs
          · exact False.elim (ne_of_mem_erase hx hxa)
          · exact hxs
        rcases eq_empty_or_nonempty (t.erase a) with hemp | hne
        · left
          rw [← insert_erase hat, hemp, insert_empty_eq]
        · right; right
          exact ⟨t.erase a, ⟨hsub, hne⟩, insert_erase hat⟩
      · right; left
        refine ⟨fun x hx ↦ ?_, htne⟩
        rcases mem_insert.mp (htsub hx) with hxa | hxs
        · exact False.elim (hat (hxa ▸ hx))
        · exact hxs
    · rintro (rfl | ⟨hts, htne⟩ | ⟨u, ⟨hus, _⟩, rfl⟩)
      · exact ⟨fun x hx ↦ (mem_singleton.mp hx) ▸ mem_insert_self a s, singleton_nonempty a⟩
      · exact ⟨hts.trans (subset_insert a s), htne⟩
      · refine ⟨fun x hx ↦ ?_, insert_nonempty a u⟩
        rcases mem_insert.mp hx with hxa | hxu
        · rw [hxa]
          exact mem_insert_self a s
        · exact mem_insert_of_mem (hus hxu)
  -- Step 2: verify disjointness of the three pieces and injectivity of `insert a`.
  have ha_not_union : ({a} : Finset ι) ∉
      (s.powerset.filter Finset.Nonempty) ∪
        (s.powerset.filter Finset.Nonempty).image (insert a) := by
    simp only [mem_union, mem_filter, mem_powerset, mem_image, not_or, not_and]
    refine ⟨fun h _ ↦ ha (h (mem_singleton_self a)), ?_⟩
    rintro ⟨u, ⟨hus, hu⟩, heq⟩
    have hcard := congrArg Finset.card heq
    rw [card_insert_of_notMem (fun hau ↦ ha (hus hau)), card_singleton] at hcard
    have hpos : 0 < u.card := hu.card_pos
    omega
  have hdisj : Disjoint (s.powerset.filter Finset.Nonempty)
      ((s.powerset.filter Finset.Nonempty).image (insert a)) := by
    rw [disjoint_left]
    intro t htP htImg
    rcases mem_image.mp htImg with ⟨u, _, rfl⟩
    exact ha ((mem_powerset.mp (mem_filter.mp htP).1) (mem_insert_self a u))
  have hinj : Set.InjOn (insert a) ((s.powerset.filter Finset.Nonempty) : Set (Finset ι)) := by
    intro u hu v hv heq
    have hau : a ∉ u := fun h ↦ ha (mem_powerset.mp (mem_filter.mp hu).1 h)
    have hav : a ∉ v := fun h ↦ ha (mem_powerset.mp (mem_filter.mp hv).1 h)
    rw [← erase_insert hau, ← erase_insert hav, heq]
  rw [hpart, sum_insert ha_not_union, sum_union hdisj, sum_image hinj, add_assoc]

private lemma sup'_eq_sum_powerset_inf'0 (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    s.sup' hs f =
      ∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (t.card - 1) • inf'0 t f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact False.elim (not_nonempty_empty hs)
  | insert a s ha ih =>
    rcases eq_empty_or_nonempty s with rfl | hs'
    · -- Step 1: base case for singleton `{a}`.
      have hpart : (insert a (∅ : Finset ι)).powerset.filter Finset.Nonempty = {{a}} := by
        ext t
        simp only [insert_empty_eq, mem_filter, mem_powerset, subset_singleton_iff,
          mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, htne⟩
          · exact False.elim (not_nonempty_empty htne)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, singleton_nonempty a⟩
      rw [hpart, sum_singleton, inf'0_eq (singleton_nonempty a) f]
      simp
    · -- Step 2: inductive step via `sum_powerset_nonempty_insert` and `min_sup'_eq`.
      rw [sum_powerset_nonempty_insert ha (fun t ↦ (-1 : ℤ) ^ (t.card - 1) • inf'0 t f)]
      have h1 : (-1 : ℤ) ^ (({a} : Finset ι).card - 1) • inf'0 {a} f = f a := by
        rw [inf'0_eq (singleton_nonempty a) f]
        simp
      have h2 :
          (∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (t.card - 1) • inf'0 t f) =
          s.sup' hs' f := (ih hs' f).symm
      have h3 :
          (∑ t ∈ s.powerset.filter Finset.Nonempty,
            (-1 : ℤ) ^ ((insert a t).card - 1) • inf'0 (insert a t) f) =
          - min (f a) (s.sup' hs' f) := by
        rw [min_sup'_eq (f a) s hs' f, ih hs' (fun i ↦ min (f a) (f i)), ← sum_neg_distrib]
        refine sum_congr rfl fun t ht ↦ ?_
        have htne : t.Nonempty := (mem_filter.mp ht).2
        have hat : a ∉ t := fun h ↦ ha (mem_powerset.mp (mem_filter.mp ht).1 h)
        rw [inf'0_eq (insert_nonempty a t) f,
          inf'0_eq htne (fun i ↦ min (f a) (f i)),
          card_insert_of_notMem hat, Nat.add_sub_cancel, inf'_insert_min a t htne f]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero htne.card_pos.ne'
        have hpow : (-1 : ℤ) ^ t.card = - ((-1 : ℤ) ^ (t.card - 1)) := by
          rw [hk, Nat.succ_sub_one, pow_succ, mul_neg_one]
        rw [hpow, neg_zsmul]
      rw [h1, h2, h3, sup'_insert hs', eq_sub_of_add_eq (max_add_min (f a) (s.sup' hs' f)),
        sub_eq_add_neg]

/-- **Maximum-of-minimums identity on finite sets.** For any nonempty finite set `s` and any map
`f : ι → α` into a linearly ordered commutative additive group,
$$\sup'_{i \in s} f(i)
  = \sum_{\emptyset \neq t \subseteq s} (-1)^{|t| - 1} \cdot \inf'_{i \in t} f(i).$$ -/
theorem sup'_eq_sum_powerset_inf' (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    s.sup' hs f =
      ∑ t ∈ (s.powerset.filter Finset.Nonempty).attach,
        (-1 : ℤ) ^ (t.val.card - 1) • t.val.inf' (mem_filter.mp t.property).2 f := by
  rw [sup'_eq_sum_powerset_inf'0 s hs f,
    ← sum_attach (s.powerset.filter Finset.Nonempty)
      (fun t ↦ (-1 : ℤ) ^ (t.card - 1) • inf'0 t f)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [inf'0_eq (mem_filter.mp t.property).2 f]

omit [LinearOrder α] in
private lemma toDual_sum {β : Type*} (u : Finset β) (g : β → α) :
    OrderDual.toDual (∑ x ∈ u, g x) = ∑ x ∈ u, OrderDual.toDual (g x) := by
  classical
  induction u using Finset.induction_on with
  | empty => rfl
  | insert a u ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    rfl

/-- **Minimum-of-maximums identity on finite sets.** Dual to
`Finset.sup'_eq_sum_powerset_inf'`. -/
theorem inf'_eq_sum_powerset_sup' (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    s.inf' hs f =
      ∑ t ∈ (s.powerset.filter Finset.Nonempty).attach,
        (-1 : ℤ) ^ (t.val.card - 1) • t.val.sup' (mem_filter.mp t.property).2 f := by
  have hdual : (s.sup' hs (fun i ↦ OrderDual.toDual (f i))) =
      ∑ t ∈ (s.powerset.filter Finset.Nonempty).attach,
        (-1 : ℤ) ^ (t.val.card - 1) • t.val.inf' (mem_filter.mp t.property).2
          (fun i ↦ OrderDual.toDual (f i)) :=
    sup'_eq_sum_powerset_inf' (α := αᵒᵈ) s hs (fun i ↦ OrderDual.toDual (f i))
  change OrderDual.toDual (s.inf' hs f) =
    OrderDual.toDual (∑ t ∈ (s.powerset.filter Finset.Nonempty).attach,
      (-1 : ℤ) ^ (t.val.card - 1) • t.val.sup' (mem_filter.mp t.property).2 f)
  rw [toDual_sum]
  exact hdual

/-- Cardinality-grouped maximum-of-minimums identity on finite sets. -/
theorem sup'_eq_sum_powersetCard_inf' (s : Finset ι) (hs : s.Nonempty) (f : ι → α) :
    s.sup' hs f =
      ∑ k ∈ (Icc 1 s.card).attach, (-1 : ℤ) ^ (k.val - 1) •
        ∑ t ∈ (s.powersetCard k.val).attach,
          t.val.inf' (card_pos.mp (by
            have hk : 1 ≤ k.val := (mem_Icc.mp k.property).1
            rw [(mem_powersetCard.mp t.property).2]
            exact hk)) f := by
  classical
  rw [sup'_eq_sum_powerset_inf'0 s hs f]
  have hpart : s.powerset.filter Finset.Nonempty =
      (Icc 1 s.card).biUnion s.powersetCard := by
    ext t
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hts, htne⟩
      exact ⟨t.card, ⟨htne.card_pos, card_le_card hts⟩, hts, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, hts, hcard⟩
      exact ⟨hts, card_pos.mp (by omega)⟩
  have hdisj : Set.PairwiseDisjoint (Icc 1 s.card : Set ℕ) s.powersetCard := by
    intro j _ k _ hjk
    change Disjoint (s.powersetCard j) (s.powersetCard k)
    rw [disjoint_left]
    intro t ht1 ht2
    rw [mem_powersetCard] at ht1 ht2
    exact hjk (ht1.2.symm.trans ht2.2)
  rw [hpart, sum_biUnion hdisj, ← sum_attach (Icc 1 s.card)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcard_eq :
      (∑ t ∈ s.powersetCard k.val, (-1 : ℤ) ^ (t.card - 1) • inf'0 t f) =
      ∑ t ∈ s.powersetCard k.val, (-1 : ℤ) ^ (k.val - 1) • inf'0 t f := by
    refine sum_congr rfl fun t ht ↦ ?_
    rw [(mem_powersetCard.mp ht).2]
  rw [hcard_eq, ← sum_attach (s.powersetCard k.val)
    (fun t ↦ (-1 : ℤ) ^ (k.val - 1) • inf'0 t f), smul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  have hk1 : 1 ≤ k.val := (mem_Icc.mp k.property).1
  have htc : t.val.card = k.val := (mem_powersetCard.mp t.property).2
  have htne : t.val.Nonempty := card_pos.mp (by omega)
  rw [inf'0_eq htne f]

/-- Real-valued maximum-of-minimums identity on finite sets. -/
theorem sup'_eq_sum_powerset_inf'_real (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs f =
      ∑ t ∈ (s.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (t.val.card - 1) * t.val.inf' (mem_filter.mp t.property).2 f := by
  rw [sup'_eq_sum_powerset_inf' s hs f]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [zsmul_eq_mul]
  norm_cast

end MaxMin

end Finset

/-! ### Alternating Binomial-Harmonic and Multiple-Reciprocal Identities -/

namespace Harmonic

open Finset

/-- For `n, r : ℕ`, `iteratedReciprocalSum n r` is the `r`-fold nested harmonic sum
$$\sum_{k_1 = 1}^n \frac{1}{k_1} \sum_{k_2 = 1}^{k_1} \frac{1}{k_2}
  \cdots \sum_{k_r = 1}^{k_{r-1}} \frac{1}{k_r}$$
over $\mathbb{Q}$ (with `iteratedReciprocalSum n 0 = if n = 0 then 0 else 1`). -/
def iteratedReciprocalSum (n : ℕ) : ℕ → ℚ
  | 0 => if n = 0 then 0 else 1
  | r + 1 => ∑ k ∈ Icc 1 n, (k : ℚ)⁻¹ * iteratedReciprocalSum k r

/-- Base equation for `iteratedReciprocalSum` at order `r = 0`. -/
@[simp]
lemma iteratedReciprocalSum_zero_right (n : ℕ) :
    iteratedReciprocalSum n 0 = if n = 0 then 0 else 1 := by
  simp [iteratedReciprocalSum]

/-- Recursive step equation for `iteratedReciprocalSum` at order `r + 1`. -/
@[simp]
lemma iteratedReciprocalSum_succ_right (n r : ℕ) :
    iteratedReciprocalSum n (r + 1) =
      ∑ k ∈ Icc 1 n, (k : ℚ)⁻¹ * iteratedReciprocalSum k r := by
  simp [iteratedReciprocalSum]

/-- Vanishing of `iteratedReciprocalSum 0 r` for every `r : ℕ`. -/
@[simp]
lemma iteratedReciprocalSum_zero_left (r : ℕ) :
    iteratedReciprocalSum 0 r = 0 := by
  cases r <;> simp

private lemma harmonic_eq_sum_Icc_rat (n : ℕ) :
    harmonic n = ∑ k ∈ Icc 1 n, (k : ℚ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, sum_Icc_succ_top (Nat.le_add_left 1 n), ih, add_comm]

/-- Specialization of `iteratedReciprocalSum n r` at `r = 1`, recovering `harmonic n`. -/
lemma iteratedReciprocalSum_one_right (n : ℕ) :
    iteratedReciprocalSum n 1 = harmonic n := by
  rw [iteratedReciprocalSum_succ_right, harmonic_eq_sum_Icc_rat]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  rw [iteratedReciprocalSum_zero_right, ite_eq_right hk0, mul_one]

/-- Specialization of `iteratedReciprocalSum n r` at `r = 2` as a triangular double sum. -/
lemma iteratedReciprocalSum_two_right (n : ℕ) :
    iteratedReciprocalSum n 2 =
      ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j, ((j * k : ℕ) : ℚ)⁻¹ := by
  rw [iteratedReciprocalSum_succ_right]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iteratedReciprocalSum_one_right, harmonic_eq_sum_Icc_rat, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- The finite set of nondecreasing `r`-tuples in `{1, ..., n}^r`. -/
def nondecreasingIccTuples (n r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Icc 1 n).filter Monotone

/-- Membership characterization for `nondecreasingIccTuples`. -/
@[simp]
lemma mem_nondecreasingIccTuples {n r : ℕ} {f : Fin r → ℕ} :
    f ∈ nondecreasingIccTuples n r ↔ (∀ j, f j ∈ Icc 1 n) ∧ Monotone f := by
  simp [nondecreasingIccTuples]

private lemma snoc_mem_nondecreasingIccTuples_iff {n r : ℕ} (g : Fin r → ℕ) (k : ℕ) :
    Fin.snoc g k ∈ nondecreasingIccTuples n (r + 1) ↔
      k ∈ Icc 1 n ∧ g ∈ nondecreasingIccTuples k r := by
  rw [mem_nondecreasingIccTuples, mem_nondecreasingIccTuples]
  constructor
  · rintro ⟨hmem, hmono⟩
    have hk : k ∈ Icc 1 n := by simpa using hmem (Fin.last r)
    refine ⟨hk, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hj1 : 1 ≤ g j := by
        simpa using (mem_Icc.mp (hmem j.castSucc)).1
      have hjk : g j ≤ k := by
        simpa using hmono (Fin.le_last j.castSucc)
      exact mem_Icc.mpr ⟨hj1, hjk⟩
    · simpa using hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rintro ⟨hk, hgmem, hgmono⟩
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa using hk
      | cast j =>
        have hj := mem_Icc.mp (hgmem j)
        simpa using mem_Icc.mpr ⟨hj.1, hj.2.trans hkn⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          have hi := mem_Icc.mp (hgmem i)
          simpa using hi.2
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact False.elim (not_le_of_gt (Fin.castSucc_lt_last j) hij)
        | cast i =>
          simpa using hgmono (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Equivalence between `iteratedReciprocalSum n r` and the sum of products of reciprocals over
all nondecreasing tuples `1 ≤ i₁ ≤ i₂ ≤ ... ≤ iᵣ ≤ n`. -/
theorem iteratedReciprocalSum_eq_sum_nondecreasingIccTuples {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    iteratedReciprocalSum n r =
      ∑ f ∈ nondecreasingIccTuples n r, ∏ j : Fin r, (f j : ℚ)⁻¹ := by
  induction r generalizing n with
  | zero =>
    have hn0 : n ≠ 0 := by omega
    rw [iteratedReciprocalSum_zero_right, ite_eq_right hn0]
    have huniv : nondecreasingIccTuples n 0 = {Fin.elim0} := by
      ext f
      simp only [mem_nondecreasingIccTuples, mem_singleton]
      constructor
      · intro _
        ext j
        exact Fin.elim0 j
      · rintro rfl
        exact ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
    rw [huniv, sum_singleton]
    simp
  | succ r ih =>
    rw [iteratedReciprocalSum_succ_right]
    let e : (Σ k : Icc 1 n, nondecreasingIccTuples k.val r) ≃
        nondecreasingIccTuples n (r + 1) :=
      { toFun := fun ⟨k, g⟩ ↦
          ⟨Fin.snoc g.val k.val,
              (snoc_mem_nondecreasingIccTuples_iff g.val k.val).mpr ⟨k.property, g.property⟩⟩
        invFun := fun f ↦
          let hk := (snoc_mem_nondecreasingIccTuples_iff (Fin.init f.val) (f.val (Fin.last r))).mp
            (by simp [f.property])
          ⟨⟨f.val (Fin.last r), hk.1⟩, ⟨Fin.init f.val, hk.2⟩⟩
        left_inv := fun ⟨k, g⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by ext j; simp }
    have hsum :
        (∑ f ∈ nondecreasingIccTuples n (r + 1), ∏ j : Fin (r + 1), (f j : ℚ)⁻¹) =
        ∑ p : (Σ k : Icc 1 n, nondecreasingIccTuples k.val r),
          ∏ j : Fin (r + 1), ((e p).val j : ℚ)⁻¹ := by
      rw [← sum_coe_sort (nondecreasingIccTuples n (r + 1))]
      exact (Equiv.sum_comp e (fun f : nondecreasingIccTuples n (r + 1) ↦
        ∏ j : Fin (r + 1), (f.val j : ℚ)⁻¹)).symm
    rw [hsum, Fintype.sum_sigma, ← sum_coe_sort (Icc 1 n)]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk1 : 1 ≤ k.val := (mem_Icc.mp k.property).1
    rw [ih hk1, ← sum_coe_sort (nondecreasingIccTuples k.val r), mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_comm]

private def altBinomRat (n r : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) * x ^ k / (k : ℚ) ^ r

private lemma altBinomRat_zero_left (r : ℕ) (x : ℚ) : altBinomRat 0 r x = 0 := by
  simp [altBinomRat]

private lemma altBinomRat_zero_right (n : ℕ) (x : ℚ) :
    altBinomRat n 0 x = 1 - (1 - x) ^ n := by
  have hbin : (1 - x) ^ n = ∑ k ∈ range (n + 1), (-x) ^ k * (Nat.choose n k : ℚ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hbin, sum_range_succ', Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one]
  have hsub : 1 - ((∑ k ∈ range n, (-x) ^ (k + 1) * (Nat.choose n (k + 1) : ℚ)) + 1) =
      - ∑ k ∈ range n, (-x) ^ (k + 1) * (Nat.choose n (k + 1) : ℚ) := by ring
  rw [hsub, ← sum_neg_distrib, altBinomRat]
  have hIcc : Icc 1 n = (range n).image (· + 1) := by
    ext k
    simp only [mem_Icc, mem_image, mem_range]
    rcases k with _ | k <;> simp
  rw [hIcc, sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hpow : (-x) ^ (k + 1) = - ((-1 : ℚ) ^ k * x ^ (k + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
    ring
  simp only [Nat.succ_sub_one, pow_zero, div_one, hpow, Nat.succ_eq_add_one]
  ring

private lemma altBinomRat_succ_step (n r : ℕ) (x : ℚ) :
    altBinomRat (n + 1) (r + 1) x - altBinomRat n (r + 1) x =
      ((n + 1 : ℕ) : ℚ)⁻¹ * altBinomRat (n + 1) r x := by
  simp only [altBinomRat]
  have hsplit :
      (∑ k ∈ Icc 1 (n + 1), (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) * x ^ k /
        (k : ℚ) ^ (r + 1)) =
      ∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) * x ^ k /
        (k : ℚ) ^ (r + 1) := by
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  rw [← hsplit, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (mem_Icc.mp hk).1; omega : k ≠ 0)
  have hchoose : (Nat.choose (n + 1) (m + 1) : ℚ) - (Nat.choose n (m + 1) : ℚ) =
      (Nat.choose n m : ℚ) := by
    have hq : (Nat.choose (n + 1) (m + 1) : ℚ) =
        (Nat.choose n m : ℚ) + (Nat.choose n (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    linarith
  have hmul : ((n + 1 : ℕ) : ℚ) * (Nat.choose n m : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (Nat.choose (n + 1) (m + 1) : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n m).trans (mul_comm _ _)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [Nat.succ_sub_one]
  calc
    (-1 : ℚ) ^ m * (Nat.choose (n + 1) (m + 1) : ℚ) * x ^ (m + 1) /
        ((m + 1 : ℕ) : ℚ) ^ (r + 1) -
      (-1 : ℚ) ^ m * (Nat.choose n (m + 1) : ℚ) * x ^ (m + 1) /
        ((m + 1 : ℕ) : ℚ) ^ (r + 1)
      = (-1 : ℚ) ^ m * ((Nat.choose (n + 1) (m + 1) : ℚ) -
          (Nat.choose n (m + 1) : ℚ)) * x ^ (m + 1) / ((m + 1 : ℕ) : ℚ) ^ (r + 1) := by
        ring
    _ = (-1 : ℚ) ^ m * (Nat.choose n m : ℚ) * x ^ (m + 1) / ((m + 1 : ℕ) : ℚ) ^ (r + 1) := by
        rw [hchoose]
    _ = (-1 : ℚ) ^ m * (((n + 1 : ℕ) : ℚ)⁻¹ * (((m + 1 : ℕ) : ℚ) *
          (Nat.choose (n + 1) (m + 1) : ℚ))) * x ^ (m + 1) /
          (((m + 1 : ℕ) : ℚ) ^ r * ((m + 1 : ℕ) : ℚ)) := by
        rw [← hmul, inv_mul_cancel_left₀ hn1, pow_succ]
        ring
    _ = ((n + 1 : ℕ) : ℚ)⁻¹ * ((-1 : ℚ) ^ m *
          (Nat.choose (n + 1) (m + 1) : ℚ) * x ^ (m + 1) / ((m + 1 : ℕ) : ℚ) ^ r) := by
        field_simp

private def polyHarmonicRat (n : ℕ) : ℕ → ℚ → ℚ
  | 0, x => 1 - (1 - x) ^ n
  | r + 1, x => ∑ k ∈ Icc 1 n, (k : ℚ)⁻¹ * polyHarmonicRat k r x

private lemma altBinomRat_eq_polyHarmonicRat (n r : ℕ) (x : ℚ) :
    altBinomRat n r x = polyHarmonicRat n r x := by
  induction r generalizing n with
  | zero => exact altBinomRat_zero_right n x
  | succ r ihr =>
    induction n with
    | zero => simp [altBinomRat_zero_left, polyHarmonicRat]
    | succ n ihn =>
      have h1 := altBinomRat_succ_step n r x
      rw [ihn, ihr (n + 1)] at h1
      have h2 : polyHarmonicRat (n + 1) (r + 1) x - polyHarmonicRat n (r + 1) x =
          ((n + 1 : ℕ) : ℚ)⁻¹ * polyHarmonicRat (n + 1) r x := by
        simp only [polyHarmonicRat, sum_Icc_succ_top (Nat.le_add_left 1 n),
          add_sub_cancel_left]
      linarith

private lemma polyHarmonicRat_at_one (n r : ℕ) :
    polyHarmonicRat n r 1 = iteratedReciprocalSum n r := by
  induction r generalizing n with
  | zero =>
    simp only [polyHarmonicRat, iteratedReciprocalSum_zero_right, sub_self]
    cases n <;> simp
  | succ r ih =>
    simp only [polyHarmonicRat, iteratedReciprocalSum_succ_right]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ih k]

/-- **Alternating binomial-harmonic identity (rational form).** For all `n, r : ℕ`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r} = \mathrm{iteratedReciprocalSum}\,n\,r,$$
and when `1 ≤ n`, this equals the sum over all nondecreasing `r`-tuples
`1 ≤ i₁ ≤ i₂ ≤ ... ≤ iᵣ ≤ n` of `(i₁ * i₂ * ... * iᵣ)⁻¹`. -/
theorem sum_neg_one_pow_mul_choose_div_pow (n r : ℕ) :
    (∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) / (k : ℚ) ^ r) =
      iteratedReciprocalSum n r := by
  have h := (altBinomRat_eq_polyHarmonicRat n r 1).trans (polyHarmonicRat_at_one n r)
  simpa [altBinomRat] using h

/-- **Alternating binomial-harmonic identity over nondecreasing tuples.** For all integers `n ≥ 1`
and `r ≥ 0`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r}
  = \sum_{1 \le i_1 \le i_2 \le \dots \le i_r \le n} \frac{1}{i_1 i_2 \cdots i_r}.$$ -/
theorem sum_neg_one_pow_mul_choose_div_pow_eq_tupleSum {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ k ∈ Icc 1 n, (-1 : ℚ) ^ (k - 1) * (Nat.choose n k : ℚ) / (k : ℚ) ^ r) =
      ∑ f ∈ nondecreasingIccTuples n r, ∏ j : Fin r, (f j : ℚ)⁻¹ := by
  rw [sum_neg_one_pow_mul_choose_div_pow, iteratedReciprocalSum_eq_sum_nondecreasingIccTuples hn]

/-- **Real-valued alternating binomial-harmonic identity.** For integers `n ≥ 1` and `r ≥ 0`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^r}
  = \sum_{1 \le i_1 \le i_2 \le \dots \le i_r \le n} \frac{1}{i_1 i_2 \cdots i_r}$$
in `ℝ`. -/
theorem sum_neg_one_pow_mul_choose_div_pow_real {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) ^ r) =
      ∑ f ∈ nondecreasingIccTuples n r, ∏ j : Fin r, (f j : ℝ)⁻¹ := by
  have hq := congrArg (Rat.cast : ℚ → ℝ)
    (sum_neg_one_pow_mul_choose_div_pow_eq_tupleSum hn r)
  simpa using hq

/-- **Order-one alternating binomial-harmonic identity.** For all `n : ℕ`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k} = H_n.$$ -/
theorem sum_neg_one_pow_mul_choose_div_eq_harmonic (n : ℕ) :
    (∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ)) =
      (harmonic n : ℝ) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_neg_one_pow_mul_choose_div_pow n 1)
  rw [iteratedReciprocalSum_one_right] at hq
  simpa using hq

/-- **Order-two alternating binomial-harmonic identity.** For all `n : ℕ`,
$$\sum_{k=1}^n (-1)^{k-1} \frac{\binom{n}{k}}{k^2}
  = \sum_{j=1}^n \sum_{k=1}^j \frac{1}{jk}.$$ -/
theorem sum_neg_one_pow_mul_choose_div_sq_eq (n : ℕ) :
    (∑ k ∈ Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.choose n k : ℝ) / (k : ℝ) ^ 2) =
      ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹ := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_neg_one_pow_mul_choose_div_pow n 2)
  rw [iteratedReciprocalSum_two_right] at hq
  simpa using hq

/-- **Symmetric double-sum harmonic identity (rational form).** For all `n : ℕ`,
$$2 \sum_{j=1}^n \sum_{k=1}^j \frac{1}{jk}
  = \sum_{i=1}^n \frac{1}{i^2} + \left(\sum_{i=1}^n \frac{1}{i}\right)^2.$$ -/
theorem two_mul_sum_Icc_inv_mul_eq_rat (n : ℕ) :
    2 * (∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j, ((j * k : ℕ) : ℚ)⁻¹) =
      (∑ i ∈ Icc 1 n, ((i : ℚ) ^ 2)⁻¹) + (harmonic n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih,
      sum_Icc_succ_top (Nat.le_add_left 1 n)
        (f := fun i ↦ ((i : ℚ) ^ 2)⁻¹)]
    have hrow :
        (∑ k ∈ Icc 1 (n + 1), (((n + 1) * k : ℕ) : ℚ)⁻¹) =
        ((n + 1 : ℕ) : ℚ)⁻¹ * (harmonic n + ((n + 1 : ℕ) : ℚ)⁻¹) := by
      rw [sum_Icc_succ_top (Nat.le_add_left 1 n)]
      have hpref : (∑ k ∈ Icc 1 n, (((n + 1) * k : ℕ) : ℚ)⁻¹) =
          ((n + 1 : ℕ) : ℚ)⁻¹ * harmonic n := by
        rw [harmonic_eq_sum_Icc_rat n, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [Nat.cast_mul, mul_inv]
      rw [hpref, Nat.cast_mul, mul_inv, mul_add]
    rw [hrow, harmonic_succ]
    push_cast
    simp only [← inv_pow]
    ring

/-- **Symmetric double-sum harmonic identity (real form).** For all `n : ℕ`,
$$2 \sum_{j=1}^n \sum_{k=1}^j \frac{1}{jk}
  = H_{n,2} + H_n^2.$$ -/
theorem two_mul_sum_Icc_inv_mul_eq (n : ℕ) :
    2 * (∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 j, ((j * k : ℕ) : ℝ)⁻¹) =
      genHarmonic n 2 + (harmonic n : ℝ) ^ 2 := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (two_mul_sum_Icc_inv_mul_eq_rat n)
  have hgen2 : genHarmonic n 2 = ∑ i ∈ Icc 1 n, ((i : ℝ) ^ 2)⁻¹ := by
    rw [genHarmonic_def]
    refine sum_congr rfl fun i _ ↦ ?_
    have hrpow : (i : ℝ) ^ (-2 : ℝ) = ((i : ℝ) ^ (2 : ℕ))⁻¹ := by
      simp
    rw [hrpow]
  rw [hgen2]
  simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_pow] at hq
  exact hq

/-- **Strict-inequality sharpness counterexample.** At `n = 2, r = 2`, the alternating binomial sum
equals `7 / 4`, whereas the sum over strictly increasing pairs `1 ≤ i₁ < i₂ ≤ 2` equals `1 / 2`. -/
theorem sum_neg_one_pow_mul_choose_div_sq_two_ne_strict :
    (∑ k ∈ Icc (1 : ℕ) 2, (-1 : ℚ) ^ (k - 1) * (Nat.choose 2 k : ℚ) / (k : ℚ) ^ 2) ≠
      ∑ f ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Icc (1 : ℕ) 2).filter StrictMono,
        ∏ j : Fin 2, (f j : ℚ)⁻¹ := by
  have hlhs : (∑ k ∈ Icc (1 : ℕ) 2, (-1 : ℚ) ^ (k - 1) * (Nat.choose 2 k : ℚ) / (k : ℚ) ^ 2) =
      7 / 4 := by
    norm_num [sum_Icc_succ_top]
  have hrhs :
      (∑ f ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Icc (1 : ℕ) 2).filter StrictMono,
        ∏ j : Fin 2, (f j : ℚ)⁻¹) = 1 / 2 := by
    have hset : ((Fintype.piFinset fun _ : Fin 2 ↦ Icc (1 : ℕ) 2).filter StrictMono) =
        {![1, 2]} := by
      ext f
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, Fin.forall_fin_two,
        mem_singleton]
      constructor
      · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hsm⟩
        have hlt : f 0 < f 1 := hsm (by decide)
        ext j
        fin_cases j
        · simp; omega
        · simp; omega
      · rintro rfl
        refine ⟨⟨by simp, by simp⟩, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> revert hij <;> decide
    rw [hset, sum_singleton, Fin.prod_univ_two]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Harmonic
