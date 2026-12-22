module

public import PaperLib.NumberTheory.Beatty.Repetition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sortjoin of Bounded-Below Integer Sequences and Beatty Multiplicity Decompositions

This module formalizes the sortjoin operation $a \star b$ of two integer sequences with finite
prefix counts (the nondecreasing merge of their terms with multiplicity), proves uniqueness of
nondecreasing sequences from their fiber multiplicities, establishes commutativity, associativity,
and iterated sortjoin with $\mathbb{N}$ ($\mathbb{Z}_{\{0\}}^k$), and connects $k$-fold Beatty
multiplicities to $D \star \mathbb{Z}_{\{0\}}^k$.

## Main declarations

* `Beatty.HasFinitePrefix`, `Beatty.prefixCountSeq`, `Beatty.fiberCountSeq`: finite-prefix
  condition, cumulative count $\#\{i : a_i \le t\}$, and fiber multiplicity $\#\{i : a_i = t\}$.
* `Beatty.le_iff_lt_prefixCountSeq`, `Beatty.eq_of_monotone_of_prefixCountSeq_eq`,
  `Beatty.eq_of_monotone_of_fiberCountSeq_eq`: uniqueness of monotone sequences from cumulative
  counts or fiber multiplicities.
* `Beatty.sortJoin`, `Beatty.sortJoin_le_iff`, `Beatty.sortJoin_monotone`,
  `Beatty.hasFinitePrefix_sortJoin`, `Beatty.prefixCountSeq_sortJoin`,
  `Beatty.fiberCountSeq_sortJoin`, `Beatty.sortJoin_comm`, `Beatty.sortJoin_assoc`,
  `Beatty.sortJoin_eq_iff`: canonical sortjoin sequence $a \star b$ and its full algebraic API.
* `Beatty.sortJoinIter`, `Beatty.sortJoinIter_id`, `Beatty.sortJoinNat`,
  `Beatty.fiberCountSeq_sortJoinNat`, `Beatty.sortJoinNat_eq_iff`: iterated self-sortjoin
  $a^{\star (m + 1)}$ and sortjoin with $k$ copies of $\mathbb{N}$ ($d \star \mathbb{Z}_{\{0\}}^k$).
* `Beatty.natSeq_succ_eq_sortJoinNat`: sortjoin representation of positive-index Beatty sequences
  with slope $1 / (k + 1) < \alpha < 1 / k$.

## References

* Geremias Polanco, *Decomposition of Beatty and Complementary Sequences*, arXiv:2305.15361
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Beatty

section PrefixAndFiber

/-- A sequence `a : ℕ → ℕ` has finite prefixes if `{i : ℕ | a i ≤ t}` is finite for every
`t : ℕ`. -/
def HasFinitePrefix (a : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, {i : ℕ | a i ≤ t}.Finite

/-- Cumulative count of indices `i : ℕ` with `a i ≤ t`. -/
noncomputable def prefixCountSeq (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  Set.ncard {i : ℕ | a i ≤ t}

/-- Definitional unfolding of `Beatty.prefixCountSeq`. -/
theorem prefixCountSeq_def (a : ℕ → ℕ) (t : ℕ) :
    prefixCountSeq a t = Set.ncard {i : ℕ | a i ≤ t} :=
  rfl

/-- Fiber multiplicity of `t : ℕ` in the sequence `a : ℕ → ℕ`. -/
noncomputable def fiberCountSeq (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  Set.ncard {i : ℕ | a i = t}

/-- Definitional unfolding of `Beatty.fiberCountSeq`. -/
theorem fiberCountSeq_def (a : ℕ → ℕ) (t : ℕ) :
    fiberCountSeq a t = Set.ncard {i : ℕ | a i = t} :=
  rfl

/-- Every strictly increasing sequence `a : ℕ → ℕ` has finite prefixes. -/
theorem hasFinitePrefix_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) : HasFinitePrefix a := by
  intro t
  refine (Set.finite_Iic t).subset fun i hi ↦ ?_
  exact (ha.id_le i).trans hi

/-- The identity sequence `id : ℕ → ℕ` has finite prefixes. -/
theorem hasFinitePrefix_id : HasFinitePrefix id :=
  hasFinitePrefix_of_strictMono strictMono_id

/-- The integer-division sequence `n ↦ n / k` has finite prefixes whenever `0 < k`. -/
theorem hasFinitePrefix_div_const {k : ℕ} (hk : 0 < k) : HasFinitePrefix (fun n ↦ n / k) := by
  intro t
  refine (Set.finite_lt_nat ((t + 1) * k)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn ⊢
  exact (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_of_le hn)

/-- The shifted Beatty sequence `m ↦ natSeq α (m + 1)` has finite prefixes for `0 < α`. -/
theorem hasFinitePrefix_natSeq_succ {α : ℝ} (hα : 0 < α) :
    HasFinitePrefix (fun m ↦ natSeq α (m + 1)) := by
  intro t
  refine (Set.finite_lt_nat ⌈((t + 1 : ℕ) : ℝ) / α⌉₊).subset fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm ⊢
  dsimp only at hm
  rw [natSeq_def] at hm
  have hlt : ((m + 1 : ℕ) : ℝ) * α < ((t + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * α)
    have hle : (⌊((m + 1 : ℕ) : ℝ) * α⌋₊ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm
    push_cast at hfl hle ⊢
    linarith
  have hdiv : ((m + 1 : ℕ) : ℝ) < ((t + 1 : ℕ) : ℝ) / α := (lt_div_iff₀ hα).2 hlt
  have hceil : m + 1 ≤ ⌈((t + 1 : ℕ) : ℝ) / α⌉₊ :=
    Nat.cast_le.1 (le_trans hdiv.le (Nat.le_ceil _))
  omega

/-- Monotonicity of `prefixCountSeq a` in the threshold `t`. -/
theorem prefixCountSeq_mono {a : ℕ → ℕ} (ha : HasFinitePrefix a) : Monotone (prefixCountSeq a) := by
  intro t₁ t₂ ht
  exact Set.ncard_le_ncard (fun i hi ↦ le_trans hi ht) (ha t₂)

/-- At `t = 0`, `prefixCountSeq a 0` equals `fiberCountSeq a 0`. -/
theorem prefixCountSeq_zero (a : ℕ → ℕ) : prefixCountSeq a 0 = fiberCountSeq a 0 := by
  simp [prefixCountSeq_def, fiberCountSeq_def]

/-- Cumulative count step identity: `prefixCountSeq a (t + 1) = prefixCountSeq a t +
fiberCountSeq a (t + 1)`. -/
theorem prefixCountSeq_succ {a : ℕ → ℕ} (ha : HasFinitePrefix a) (t : ℕ) :
    prefixCountSeq a (t + 1) = prefixCountSeq a t + fiberCountSeq a (t + 1) := by
  have hunion : {i : ℕ | a i ≤ t + 1} = {i : ℕ | a i ≤ t} ∪ {i : ℕ | a i = t + 1} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hdisj : Disjoint {i : ℕ | a i ≤ t} {i : ℕ | a i = t + 1} := by
    rw [Set.disjoint_left]
    intro i hi1 hi2
    rw [Set.mem_ofPred_eq] at hi1 hi2
    omega
  have hfin2 : {i : ℕ | a i = t + 1}.Finite :=
    (ha (t + 1)).subset fun i hi ↦ by rw [Set.mem_ofPred_eq] at hi ⊢; omega
  rw [prefixCountSeq_def, prefixCountSeq_def, fiberCountSeq_def, hunion]
  exact Set.ncard_union_eq hdisj (ha t) hfin2

/-- For a monotone sequence `a : ℕ → ℕ` with finite prefixes, `a i ≤ t` holds if and only if
`i < prefixCountSeq a t`. -/
theorem le_iff_lt_prefixCountSeq {a : ℕ → ℕ} (hm : Monotone a) (ha : HasFinitePrefix a)
    (i t : ℕ) : a i ≤ t ↔ i < prefixCountSeq a t := by
  classical
  have hfin : {j : ℕ | a j ≤ t}.Finite := ha t
  have hncard : hfin.toFinset.card = prefixCountSeq a t := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, prefixCountSeq_def]
  constructor
  · intro hait
    have hsub : Finset.range (i + 1) ⊆ hfin.toFinset := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hfin.mem_toFinset, Set.mem_ofPred_eq]
      exact (hm (by omega : j ≤ i)).trans hait
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, hncard] at hcard
    omega
  · intro hilt
    by_contra hgt
    push Not at hgt
    have hsub : hfin.toFinset ⊆ Finset.range i := by
      intro j hj
      rw [hfin.mem_toFinset, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_range]
      by_contra hji
      push Not at hji
      have := hm hji
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, hncard] at hcard
    omega

/-- Two monotone sequences with finite prefixes and identical cumulative counts are equal. -/
theorem eq_of_monotone_of_prefixCountSeq_eq {a b : ℕ → ℕ} (hma : Monotone a)
    (ha : HasFinitePrefix a) (hmb : Monotone b) (hb : HasFinitePrefix b)
    (h : ∀ t : ℕ, prefixCountSeq a t = prefixCountSeq b t) : a = b := by
  funext i
  refine le_antisymm ?_ ?_
  · rw [le_iff_lt_prefixCountSeq hma ha i (b i), h (b i),
      ← le_iff_lt_prefixCountSeq hmb hb i (b i)]
  · rw [le_iff_lt_prefixCountSeq hmb hb i (a i), ← h (a i),
      ← le_iff_lt_prefixCountSeq hma ha i (a i)]

/-- Two monotone sequences with finite prefixes and identical fiber multiplicities are equal. -/
theorem eq_of_monotone_of_fiberCountSeq_eq {a b : ℕ → ℕ} (hma : Monotone a)
    (ha : HasFinitePrefix a) (hmb : Monotone b) (hb : HasFinitePrefix b)
    (h : ∀ t : ℕ, fiberCountSeq a t = fiberCountSeq b t) : a = b := by
  refine eq_of_monotone_of_prefixCountSeq_eq hma ha hmb hb fun t ↦ ?_
  induction t with
  | zero => rw [prefixCountSeq_zero, prefixCountSeq_zero, h 0]
  | succ t ih => rw [prefixCountSeq_succ ha, prefixCountSeq_succ hb, ih, h (t + 1)]

/-- Fiber multiplicity of `t` in the shifted Beatty sequence `m ↦ natSeq α (m + 1)` equals
`Beatty.multiplicity α t` whenever `0 < α`. -/
theorem fiberCountSeq_natSeq_succ {α : ℝ} (h0 : 0 < α) (t : ℕ) :
    fiberCountSeq (fun m ↦ natSeq α (m + 1)) t = multiplicity α t := by
  rw [fiberCountSeq_def, multiplicity_def, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun n _ ↦ n - 1) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, mem_fiber_iff h0] at hn
    rw [Set.mem_ofPred_eq, Nat.sub_add_cancel hn.1]
    exact hn.2
  · intro n₁ n₂ hn₁ hn₂ heq
    rw [Finset.mem_coe, mem_fiber_iff h0] at hn₁ hn₂
    omega
  · intro m hm
    rw [Set.mem_ofPred_eq] at hm
    refine ⟨m + 1, ?_, Nat.add_sub_cancel m 1⟩
    rw [Finset.mem_coe, mem_fiber_iff h0]
    exact ⟨Nat.succ_pos m, hm⟩

/-- For a strictly increasing sequence `a : ℕ → ℕ`, any value `a m` has fiber multiplicity `1`. -/
theorem fiberCountSeq_strictMono_eq_one {a : ℕ → ℕ} (ha : StrictMono a) (m : ℕ) :
    fiberCountSeq a (a m) = 1 := by
  rw [fiberCountSeq_def]
  have hset : {i : ℕ | a i = a m} = {m} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ha.injective h, fun h ↦ h ▸ rfl⟩
  rw [hset, Set.ncard_singleton]

/-- Any value outside the range of `a : ℕ → ℕ` has fiber multiplicity `0`. -/
theorem fiberCountSeq_eq_zero_of_forall_ne {a : ℕ → ℕ} {t : ℕ}
    (ht : ∀ m : ℕ, a m ≠ t) : fiberCountSeq a t = 0 := by
  rw [fiberCountSeq_def]
  have hset : {i : ℕ | a i = t} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ht i
  rw [hset, Set.ncard_empty]

end PrefixAndFiber

section SortJoin

/-- Existence of a threshold `t : ℕ` where `n < prefixCountSeq a t + prefixCountSeq b t`. -/
theorem exists_lt_add_prefixCountSeq {a : ℕ → ℕ} (ha : HasFinitePrefix a) (b : ℕ → ℕ)
    (n : ℕ) : ∃ t : ℕ, n < prefixCountSeq a t + prefixCountSeq b t := by
  classical
  set T : ℕ := (Finset.range (n + 1)).sup a
  have hfin : {i : ℕ | a i ≤ T}.Finite := ha T
  refine ⟨T, ?_⟩
  have hsub : Finset.range (n + 1) ⊆ hfin.toFinset := by
    intro i hi
    rw [hfin.mem_toFinset, Set.mem_ofPred_eq]
    exact Finset.le_sup (f := a) hi
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, ← Set.ncard_coe_finset, hfin.coe_toFinset, ← prefixCountSeq_def] at hcard
  omega

/-- The sortjoin $a \star b$ of two sequences `a b : ℕ → ℕ`, defined as the nondecreasing merge
with multiplicity of their terms: at index `n : ℕ`, it is the least `t : ℕ` such that
`n < prefixCountSeq a t + prefixCountSeq b t`. -/
noncomputable def sortJoin (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  by
    classical
    exact if ha : HasFinitePrefix a then Nat.find (exists_lt_add_prefixCountSeq ha b n) else 0

/-- Characterization of `sortJoin a b n ≤ t` when `a` and `b` have finite prefixes. -/
theorem sortJoin_le_iff {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b)
    (n t : ℕ) : sortJoin a b n ≤ t ↔ n < prefixCountSeq a t + prefixCountSeq b t := by
  classical
  rw [sortJoin, dite_eq_left ha]
  constructor
  · intro hle
    have hspec := Nat.find_spec (exists_lt_add_prefixCountSeq ha b n)
    have hmono := add_le_add (prefixCountSeq_mono ha hle) (prefixCountSeq_mono hb hle)
    exact lt_of_lt_of_le hspec hmono
  · intro hlt
    exact Nat.find_min' (exists_lt_add_prefixCountSeq ha b n) hlt

/-- The sortjoin `sortJoin a b` is nondecreasing whenever `a` and `b` have finite prefixes. -/
theorem sortJoin_monotone {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b) :
    Monotone (sortJoin a b) := by
  intro m n hmn
  rw [sortJoin_le_iff ha hb]
  exact lt_of_le_of_lt hmn ((sortJoin_le_iff ha hb n (sortJoin a b n)).1 le_rfl)

/-- The sortjoin `sortJoin a b` has finite prefixes whenever `a` and `b` do. -/
theorem hasFinitePrefix_sortJoin {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b) :
    HasFinitePrefix (sortJoin a b) := by
  intro t
  refine (Set.finite_lt_nat (prefixCountSeq a t + prefixCountSeq b t)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn ⊢
  exact (sortJoin_le_iff ha hb n t).1 hn

/-- Cumulative counts add under sortjoin:
`prefixCountSeq (sortJoin a b) t = prefixCountSeq a t + prefixCountSeq b t`. -/
theorem prefixCountSeq_sortJoin {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b)
    (t : ℕ) : prefixCountSeq (sortJoin a b) t = prefixCountSeq a t + prefixCountSeq b t := by
  have hset : {n : ℕ | sortJoin a b n ≤ t} =
      ↑(Finset.range (prefixCountSeq a t + prefixCountSeq b t)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    exact sortJoin_le_iff ha hb n t
  rw [prefixCountSeq_def, hset, Set.ncard_coe_finset, Finset.card_range]

/-- Fiber multiplicities add under sortjoin:
`fiberCountSeq (sortJoin a b) t = fiberCountSeq a t + fiberCountSeq b t`. -/
theorem fiberCountSeq_sortJoin {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b)
    (t : ℕ) : fiberCountSeq (sortJoin a b) t = fiberCountSeq a t + fiberCountSeq b t := by
  induction t with
  | zero =>
    rw [← prefixCountSeq_zero, prefixCountSeq_sortJoin ha hb 0, prefixCountSeq_zero,
      prefixCountSeq_zero]
  | succ t ih =>
    have h1 := prefixCountSeq_succ (hasFinitePrefix_sortJoin ha hb) t
    have h2 := prefixCountSeq_succ ha t
    have h3 := prefixCountSeq_succ hb t
    rw [prefixCountSeq_sortJoin ha hb (t + 1), prefixCountSeq_sortJoin ha hb t] at h1
    omega

/-- Uniqueness characterization of `c = sortJoin a b` for monotone finite-prefix sequences. -/
theorem sortJoin_eq_iff {a b c : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b)
    (hmc : Monotone c) (hc : HasFinitePrefix c) :
    c = sortJoin a b ↔ ∀ t : ℕ, fiberCountSeq c t = fiberCountSeq a t + fiberCountSeq b t := by
  constructor
  · rintro rfl t
    exact fiberCountSeq_sortJoin ha hb t
  · intro h
    refine eq_of_monotone_of_fiberCountSeq_eq hmc hc (sortJoin_monotone ha hb)
      (hasFinitePrefix_sortJoin ha hb) fun t ↦ ?_
    rw [h t, fiberCountSeq_sortJoin ha hb t]

/-- Commutativity of `Beatty.sortJoin`. -/
theorem sortJoin_comm {a b : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b) :
    sortJoin a b = sortJoin b a := by
  rw [sortJoin_eq_iff hb ha (sortJoin_monotone ha hb) (hasFinitePrefix_sortJoin ha hb)]
  intro t
  rw [fiberCountSeq_sortJoin ha hb t, add_comm]

/-- Associativity of `Beatty.sortJoin`. -/
theorem sortJoin_assoc {a b c : ℕ → ℕ} (ha : HasFinitePrefix a) (hb : HasFinitePrefix b)
    (hc : HasFinitePrefix c) :
    sortJoin (sortJoin a b) c = sortJoin a (sortJoin b c) := by
  have hab := hasFinitePrefix_sortJoin ha hb
  have hbc := hasFinitePrefix_sortJoin hb hc
  rw [sortJoin_eq_iff ha hbc (sortJoin_monotone hab hc) (hasFinitePrefix_sortJoin hab hc)]
  intro t
  rw [fiberCountSeq_sortJoin hab hc t, fiberCountSeq_sortJoin ha hb t,
    fiberCountSeq_sortJoin hb hc t, add_assoc]

/-- Iterated self-sortjoin $a^{\star (m + 1)}$ of `m + 1` copies of `a`. -/
noncomputable def sortJoinIter (a : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => a
  | m + 1 => sortJoin (sortJoinIter a m) a

/-- Base case of `Beatty.sortJoinIter`. -/
@[simp, grind =]
theorem sortJoinIter_zero (a : ℕ → ℕ) : sortJoinIter a 0 = a :=
  rfl

/-- Recursive step of `Beatty.sortJoinIter`. -/
@[simp, grind =]
theorem sortJoinIter_succ (a : ℕ → ℕ) (m : ℕ) :
    sortJoinIter a (m + 1) = sortJoin (sortJoinIter a m) a :=
  rfl

/-- `sortJoinIter a m` has finite prefixes whenever `a` does. -/
theorem hasFinitePrefix_sortJoinIter {a : ℕ → ℕ} (ha : HasFinitePrefix a) (m : ℕ) :
    HasFinitePrefix (sortJoinIter a m) := by
  induction m with
  | zero => exact ha
  | succ m ih => exact hasFinitePrefix_sortJoin ih ha

/-- `sortJoinIter a m` is monotone whenever `a` is monotone with finite prefixes. -/
theorem sortJoinIter_monotone {a : ℕ → ℕ} (hma : Monotone a) (ha : HasFinitePrefix a) (m : ℕ) :
    Monotone (sortJoinIter a m) := by
  induction m with
  | zero => exact hma
  | succ m ih => exact sortJoin_monotone (hasFinitePrefix_sortJoinIter ha m) ha

/-- Fiber multiplicity of `sortJoinIter a m` equals `(m + 1) * fiberCountSeq a t`. -/
theorem fiberCountSeq_sortJoinIter {a : ℕ → ℕ} (ha : HasFinitePrefix a) (m t : ℕ) :
    fiberCountSeq (sortJoinIter a m) t = (m + 1) * fiberCountSeq a t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sortJoinIter_succ, fiberCountSeq_sortJoin (hasFinitePrefix_sortJoinIter ha m) ha t, ih]
    ring

/-- Fiber multiplicity of `n ↦ n / k` equals `k` for every `k ≥ 1` and `t : ℕ`. -/
theorem fiberCountSeq_div_const {k : ℕ} (hk : 0 < k) (t : ℕ) :
    fiberCountSeq (fun n ↦ n / k) t = k := by
  have hset : {n : ℕ | n / k = t} = ↑(Finset.Ico (t * k) ((t + 1) * k)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
    have hdivmod := Nat.div_add_mod n k
    rw [mul_comm k (n / k)] at hdivmod
    have hmod := Nat.mod_lt n hk
    constructor
    · intro h
      rw [h] at hdivmod
      have h1 : t * k ≤ n := by omega
      have h2 : n < (t + 1) * k := by
        have : (t + 1) * k = t * k + k := by ring
        omega
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : n / k + 1 ≤ t := hlt
        have hmul : (n / k + 1) * k ≤ t * k := Nat.mul_le_mul_right k hle
        have hadd : (n / k + 1) * k = (n / k) * k + k := by ring
        omega
      · have hle : t + 1 ≤ n / k := hgt
        have hmul : (t + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hle
        omega
  rw [fiberCountSeq_def, hset, Set.ncard_coe_finset, Nat.card_Ico]
  have : (t + 1) * k = t * k + k := by ring
  omega

/-- Closed form for `sortJoinIter id m`: merging `m + 1` copies of `ℕ` yields `n ↦ n / (m + 1)`. -/
theorem sortJoinIter_id (m : ℕ) : sortJoinIter id m = fun n ↦ n / (m + 1) := by
  refine eq_of_monotone_of_fiberCountSeq_eq (sortJoinIter_monotone monotone_id hasFinitePrefix_id m)
    (hasFinitePrefix_sortJoinIter hasFinitePrefix_id m)
    (fun a b hab ↦ Nat.div_le_div_right hab) (hasFinitePrefix_div_const (Nat.succ_pos m))
    fun t ↦ ?_
  rw [fiberCountSeq_sortJoinIter hasFinitePrefix_id m t, fiberCountSeq_div_const (Nat.succ_pos m) t]
  have hid : fiberCountSeq id t = 1 := fiberCountSeq_strictMono_eq_one strictMono_id t
  rw [hid, mul_one]

/-- Sortjoin $d \star \mathbb{Z}_{\{0\}}^k$ of a sequence `d : ℕ → ℕ` with `k` copies of `ℕ`. -/
noncomputable def sortJoinNat (d : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => d
  | k + 1 => sortJoin d (sortJoinIter id k)

/-- Base case `k = 0` of `Beatty.sortJoinNat`. -/
@[simp, grind =]
theorem sortJoinNat_zero (d : ℕ → ℕ) : sortJoinNat d 0 = d :=
  rfl

/-- Positive case `k + 1` of `Beatty.sortJoinNat`. -/
@[simp, grind =]
theorem sortJoinNat_succ (d : ℕ → ℕ) (k : ℕ) :
    sortJoinNat d (k + 1) = sortJoin d (sortJoinIter id k) :=
  rfl

/-- `sortJoinNat d k` has finite prefixes whenever `d` does. -/
theorem hasFinitePrefix_sortJoinNat {d : ℕ → ℕ} (hd : HasFinitePrefix d) (k : ℕ) :
    HasFinitePrefix (sortJoinNat d k) := by
  cases k with
  | zero => exact hd
  | succ k =>
    exact hasFinitePrefix_sortJoin hd (hasFinitePrefix_sortJoinIter hasFinitePrefix_id k)

/-- `sortJoinNat d k` is monotone whenever `d` is monotone with finite prefixes. -/
theorem sortJoinNat_monotone {d : ℕ → ℕ} (hmd : Monotone d) (hd : HasFinitePrefix d) (k : ℕ) :
    Monotone (sortJoinNat d k) := by
  cases k with
  | zero => exact hmd
  | succ k =>
    exact sortJoin_monotone hd (hasFinitePrefix_sortJoinIter hasFinitePrefix_id k)

/-- Fiber multiplicity of `sortJoinNat d k`: every `t : ℕ` appears `fiberCountSeq d t + k`
times. -/
theorem fiberCountSeq_sortJoinNat {d : ℕ → ℕ} (hd : HasFinitePrefix d) (k t : ℕ) :
    fiberCountSeq (sortJoinNat d k) t = fiberCountSeq d t + k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sortJoinNat_succ,
      fiberCountSeq_sortJoin hd (hasFinitePrefix_sortJoinIter hasFinitePrefix_id k) t,
      sortJoinIter_id k, fiberCountSeq_div_const (Nat.succ_pos k) t]

/-- Characterization of `c = sortJoinNat d k` for monotone finite-prefix sequences `c` and `d`. -/
theorem sortJoinNat_eq_iff {c d : ℕ → ℕ} (hmc : Monotone c) (hc : HasFinitePrefix c)
    (hmd : Monotone d) (hd : HasFinitePrefix d) (k : ℕ) :
    c = sortJoinNat d k ↔ ∀ t : ℕ, fiberCountSeq c t = fiberCountSeq d t + k := by
  constructor
  · rintro rfl t
    exact fiberCountSeq_sortJoinNat hd k t
  · intro h
    refine eq_of_monotone_of_fiberCountSeq_eq hmc hc (sortJoinNat_monotone hmd hd k)
      (hasFinitePrefix_sortJoinNat hd k) fun t ↦ ?_
    rw [h t, fiberCountSeq_sortJoinNat hd k t]

/-- **Beatty sortjoin decomposition**: for `k ≥ 1`, irrational `α` with
`1 / (k + 1) < α < 1 / k`, and `β = iterStepSlope α k`, the positive-index Beatty sequence
`m ↦ natSeq α (m + 1)` equals the sortjoin `sortJoinNat (fun m ↦ natSeq β (m + 1)) k`. -/
theorem natSeq_succ_eq_sortJoinNat {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) :
    (fun m ↦ natSeq α (m + 1)) =
      sortJoinNat (fun m ↦ natSeq (iterStepSlope α k) (m + 1)) k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have hka : (k : ℝ) * α < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hhi
  have hβ1 : 1 < iterStepSlope α k := one_lt_iterStepSlope hk hlo hhi
  have hβ0 : 0 < iterStepSlope α k := zero_lt_one.trans hβ1
  have hmc : Monotone (fun m ↦ natSeq α (m + 1)) := by
    intro m n hmn
    exact Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hmn) h0.le)
  have hmd : Monotone (fun m ↦ natSeq (iterStepSlope α k) (m + 1)) :=
    (natSeq_strictMono hβ1).monotone.comp fun _ _ h ↦ Nat.succ_le_succ h
  rw [sortJoinNat_eq_iff hmc (hasFinitePrefix_natSeq_succ h0) hmd
    (hasFinitePrefix_natSeq_succ hβ0) k]
  intro t
  rw [fiberCountSeq_natSeq_succ h0 t, fiberCountSeq_natSeq_succ hβ0 t,
    multiplicity_eq_multiplicity_iterStepSlope_add h0 hka hi t]

end SortJoin

end Beatty
