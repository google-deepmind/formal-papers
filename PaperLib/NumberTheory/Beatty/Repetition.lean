module

public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repetition Multiplicities in Beatty Sequences and Möbius Slope Reduction

This module develops the multiplicity theory of Beatty sequences
$n \mapsto \lfloor n \alpha \rfloor_+$ for slopes $0 < \alpha < 1$, where values repeat either $k$
or $k + 1$ times when $1 / (k + 1) < \alpha < 1 / k$, together with the Möbius and
continued-fraction reduction transforming the $(k + 1)$-repetition locus into a genuine Beatty
sequence of slope $\beta > 1$ and the $k$-repetition locus into its Rayleigh complement.

## Main declarations

* `Beatty.fiber`, `Beatty.mem_fiber_iff`, `Beatty.coe_fiber_eq`, `Beatty.multiplicity`,
  `Beatty.multiplicity_eq_ncard`: positive-index fiber and multiplicity of $t \in \mathbb{N}$ in
  `Beatty.natSeq α`.
* `Beatty.multiplicity_zero`, `Beatty.multiplicity_zero_eq`, `Beatty.multiplicity_pos_eq_floor_sub`:
  exact floor formulas for multiplicities at $t = 0$ and $t > 0$.
* `Beatty.multiplicity_eq_or_succ`, `Beatty.infinite_multiplicity_eq`,
  `Beatty.infinite_multiplicity_eq_succ`: dichotomy of multiplicities $\{k, k + 1\}$ and
  infinitude of both value sets for any real $\alpha$ with $1 / (k + 1) < \alpha < 1 / k$.
* `Beatty.stepSlope`, `Beatty.iterStepSlope`, `Beatty.twoTailCF`, `Beatty.iterCF`,
  `Beatty.iterCF_eq_iterStepSlope`: Möbius step slope $\alpha / (1 - \alpha)$, iterated slope
  $\alpha / (1 - k \alpha)$, and recursive continued-fraction expansion
  $-1 + 1 / (2 - \cdots - 1 / (1 - \alpha))$.
* `Beatty.inv_stepSlope`, `Beatty.irrational_stepSlope`, `Beatty.one_lt_iterStepSlope`,
  `Beatty.irrational_iterStepSlope`: reciprocal shift, irrationality preservation, and
  $\beta > 1$ criterion.
* `Beatty.multiplicity_eq_multiplicity_stepSlope_add_one`,
  `Beatty.multiplicity_eq_succ_iff_stepSlope`, `Beatty.multiplicity_zero_stepSlope`,
  `Beatty.multiplicity_eq_succ_iff_mem_natSeq`, `Beatty.compl_multiplicity_eq_natSeq`:
  one-step and $k$-step multiplicity reductions identifying the $(k + 1)$-repetition and
  $k$-repetition sets with complementary Beatty sequences.
* `Beatty.inv_sqrt_five_bounds`, `Beatty.irrational_inv_sqrt_five`,
  `Beatty.iterStepSlope_inv_sqrt_five_two`, `Beatty.iterCF_inv_sqrt_five_one`,
  `Beatty.multiplicity_zero_one_witness`, `Beatty.multiplicity_four_witness`: concrete
  non-vacuity and sharpness witnesses at $\alpha = 1 / \sqrt{5}$, $k = 2$.

## References

* Geremias Polanco, *Decomposition of Beatty and Complementary Sequences*, arXiv:2305.15361
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Beatty

/-!
## Positive-index fibers and multiplicities
-/

section Multiplicity

/-- Finite positive-index fiber of elements $n \ge 1$ satisfying $\lfloor n \alpha \rfloor_+ = t$.
When $0 < \alpha$, this matches
$\{n \in \mathbb{N} : 0 < n \wedge \mathrm{natSeq}\; \alpha\; n = t\}$. -/
noncomputable def fiber (α : ℝ) (t : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌈((t + 1 : ℕ) : ℝ) / α⌉₊).filter (fun n ↦ natSeq α n = t)

/-- Definitional unfolding of `Beatty.fiber`. -/
theorem fiber_def (α : ℝ) (t : ℕ) :
    fiber α t = (Finset.Icc 1 ⌈((t + 1 : ℕ) : ℝ) / α⌉₊).filter (fun n ↦ natSeq α n = t) :=
  rfl

/-- For $0 < \alpha$, membership in `Beatty.fiber α t` characterizes all positive indices $n > 0$
with `natSeq α n = t`. -/
theorem mem_fiber_iff {α : ℝ} (h0 : 0 < α) {t n : ℕ} :
    n ∈ fiber α t ↔ 0 < n ∧ natSeq α n = t := by
  rw [fiber_def, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, _⟩, hnat⟩
    exact ⟨hn1, hnat⟩
  · rintro ⟨hn0, hnat⟩
    refine ⟨⟨hn0, ?_⟩, hnat⟩
    have hlt : (n : ℝ) * α < ((t + 1 : ℕ) : ℝ) := by
      rw [natSeq_def] at hnat
      have hfl := Nat.lt_floor_add_one ((n : ℝ) * α)
      rw [hnat] at hfl
      push_cast
      exact hfl
    have hdiv : (n : ℝ) < ((t + 1 : ℕ) : ℝ) / α := (lt_div_iff₀ h0).2 hlt
    exact Nat.cast_le.1 (le_trans hdiv.le (Nat.le_ceil _))

/-- For $0 < \alpha$, the set of positive indices with `natSeq α n = t` equals the coercion of
`Beatty.fiber α t`. -/
theorem coe_fiber_eq {α : ℝ} (h0 : 0 < α) (t : ℕ) :
    {n : ℕ | 0 < n ∧ natSeq α n = t} = ↑(fiber α t) := by
  ext n
  simp [mem_fiber_iff h0]

/-- Multiplicity of $t \in \mathbb{N}$ in the positive-index Beatty sequence
`n ↦ natSeq α n` ($n \ge 1$). -/
noncomputable def multiplicity (α : ℝ) (t : ℕ) : ℕ :=
  (fiber α t).card

/-- Definitional unfolding of `Beatty.multiplicity`. -/
theorem multiplicity_def (α : ℝ) (t : ℕ) : multiplicity α t = (fiber α t).card :=
  rfl

/-- For $0 < \alpha$, `Beatty.multiplicity α t` agrees with the `Set.ncard` of the positive-index
preimage `{n : ℕ | 0 < n ∧ natSeq α n = t}`. -/
theorem multiplicity_eq_ncard {α : ℝ} (h0 : 0 < α) (t : ℕ) :
    multiplicity α t = Set.ncard {n : ℕ | 0 < n ∧ natSeq α n = t} := by
  rw [multiplicity_def, coe_fiber_eq h0 t, Set.ncard_coe_finset]

private lemma fiber_eq_Ioc {α : ℝ} (h0 : 0 < α) (hi : Irrational α) (t : ℕ) :
    fiber α t = Finset.Ioc ⌊(t : ℝ) / α⌋₊ ⌊((t + 1 : ℕ) : ℝ) / α⌋₊ := by
  ext n
  rw [mem_fiber_iff h0, Finset.mem_Ioc, natSeq_def]
  have hn_nonneg : ∀ m : ℕ, 0 ≤ (m : ℝ) * α := fun m ↦ mul_nonneg m.cast_nonneg h0.le
  constructor
  · rintro ⟨hn0, hfl⟩
    have hlow : (t : ℝ) ≤ (n : ℝ) * α := by
      rw [← hfl]
      exact Nat.floor_le (hn_nonneg n)
    have hhi : (n : ℝ) * α < ((t + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one ((n : ℝ) * α)
      rw [hfl] at h
      push_cast
      exact h
    have hne : (n : ℝ) * α ≠ (t : ℝ) := by
      intro heq
      exact (hi.natCast_mul hn0.ne').ne_nat t heq
    have hlt_low : (t : ℝ) < (n : ℝ) * α := lt_of_le_of_ne hlow hne.symm
    have hdiv_low : (t : ℝ) / α < (n : ℝ) := (div_lt_iff₀ h0).2 hlt_low
    have hdiv_hi : (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / α := (le_div_iff₀ h0).2 hhi.le
    refine ⟨?_, Nat.le_floor hdiv_hi⟩
    exact (Nat.floor_lt (div_nonneg t.cast_nonneg h0.le)).2 hdiv_low
  · rintro ⟨hlow, hhi⟩
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlow
    have hdiv_low : (t : ℝ) / α < (n : ℝ) :=
      (Nat.floor_lt (div_nonneg t.cast_nonneg h0.le)).1 hlow
    have hlt_low : (t : ℝ) < (n : ℝ) * α := (div_lt_iff₀ h0).1 hdiv_low
    have hdiv_hi : (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / α := by
      have h := Nat.floor_le (div_nonneg (Nat.cast_nonneg (t + 1)) h0.le)
      exact le_trans (Nat.cast_le.2 hhi) h
    have hle_hi : (n : ℝ) * α ≤ ((t + 1 : ℕ) : ℝ) := (le_div_iff₀ h0).1 hdiv_hi
    have hne_hi : (n : ℝ) * α ≠ ((t + 1 : ℕ) : ℝ) := by
      intro heq
      exact (hi.natCast_mul hn0.ne').ne_nat (t + 1) heq
    have hlt_hi : (n : ℝ) * α < (t : ℝ) + 1 := by
      have h := lt_of_le_of_ne hle_hi hne_hi
      push_cast at h
      exact h
    refine ⟨hn0, ?_⟩
    exact (Nat.floor_eq_iff (hn_nonneg n)).2 ⟨hlt_low.le, hlt_hi⟩

/-- For irrational $\alpha > 0$, the multiplicity of $0$ in `natSeq α` equals
$\lfloor 1 / \alpha \rfloor_+$. -/
theorem multiplicity_zero {α : ℝ} (h0 : 0 < α) (hi : Irrational α) :
    multiplicity α 0 = ⌊1 / α⌋₊ := by
  rw [multiplicity_def, fiber_eq_Ioc h0 hi 0]
  simp [Nat.card_Ioc]

/-- For any real $\alpha$ (rational or irrational) with $k \ge 1$ and
$1 / (k + 1) < \alpha < 1 / k$, the multiplicity of $0$ in `natSeq α` is $k$. -/
theorem multiplicity_zero_eq {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    multiplicity α 0 = k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have h1 : (k : ℝ) * α < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hhi
  have h2 : 1 < ((k : ℝ) + 1) * α := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo
  have hfib : fiber α 0 = Finset.Icc 1 k := by
    ext n
    rw [mem_fiber_iff h0, Finset.mem_Icc, natSeq_def]
    constructor
    · rintro ⟨hn0, hfl⟩
      refine ⟨hn0, ?_⟩
      have hlt : (n : ℝ) * α < 1 := by
        have h := Nat.lt_floor_add_one ((n : ℝ) * α)
        rw [hfl] at h
        simpa using h
      by_contra hnk
      push Not at hnk
      have hk1_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnk
      nlinarith
    · rintro ⟨hn1, hnk⟩
      refine ⟨hn1, ?_⟩
      have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
      have hmul : (n : ℝ) * α < 1 := by nlinarith
      exact (Nat.floor_eq_zero).2 hmul
  rw [multiplicity_def, hfib, Nat.card_Icc]
  omega

/-- For irrational $\alpha > 0$ and $t > 0$, the multiplicity of $t$ in `natSeq α` equals
$\lfloor (t + 1) / \alpha \rfloor_+ - \lfloor t / \alpha \rfloor_+$. -/
theorem multiplicity_pos_eq_floor_sub {α : ℝ} (h0 : 0 < α) (hi : Irrational α)
    {t : ℕ} (_ht : 0 < t) :
    multiplicity α t = ⌊((t + 1 : ℕ) : ℝ) / α⌋₊ - ⌊(t : ℝ) / α⌋₊ := by
  rw [multiplicity_def, fiber_eq_Ioc h0 hi t, Nat.card_Ioc]

end Multiplicity

/-!
## Multiplicity dichotomy and infinitude of both multiplicity sets
-/

section Dichotomy

/-- For any real $\alpha$ with $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, every
$t \in \mathbb{N}$ has multiplicity either $k$ or $k + 1$ in `natSeq α`. -/
theorem multiplicity_eq_or_succ {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (t : ℕ) :
    multiplicity α t = k ∨ multiplicity α t = k + 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have hka : (k : ℝ) * α < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hhi
  have hk1a : 1 < ((k : ℝ) + 1) * α := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo
  let m : ℕ := if t = 0 then 1 else ⌈(t : ℝ) / α⌉₊
  have hsub : Finset.Ico m (m + k) ⊆ fiber α t := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨hmn, hnmk⟩ := hn
    rw [mem_fiber_iff h0, natSeq_def]
    have hm0 : 0 < m := by
      dsimp only [m]
      split_ifs with ht0
      · exact Nat.one_pos
      · exact Nat.ceil_pos.2 (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)) h0)
    have hn0 : 0 < n := lt_of_lt_of_le hm0 hmn
    have hlow : (t : ℝ) ≤ (n : ℝ) * α := by
      dsimp only [m] at hmn
      split_ifs at hmn with ht0
      · subst ht0
        simpa using mul_nonneg n.cast_nonneg h0.le
      · have h1 : (t : ℝ) / α ≤ (⌈(t : ℝ) / α⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(t : ℝ) / α⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        exact (div_le_iff₀ h0).1 (le_trans h1 h2)
    have hupper : (n : ℝ) * α < (t : ℝ) + 1 := by
      dsimp only [m] at hnmk
      split_ifs at hnmk with ht0
      · subst ht0
        have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n ≤ k)
        nlinarith
      · have hceil : (⌈(t : ℝ) / α⌉₊ : ℝ) < (t : ℝ) / α + 1 :=
          Nat.ceil_lt_add_one (div_nonneg t.cast_nonneg h0.le)
        have hn_lt : (n : ℝ) + 1 ≤ (⌈(t : ℝ) / α⌉₊ : ℝ) + (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hnmk
        have hdiv_lt : (n : ℝ) < (t : ℝ) / α + (k : ℝ) := by linarith
        have hmul : (n : ℝ) * α < ((t : ℝ) / α + (k : ℝ)) * α :=
          mul_lt_mul_of_pos_right hdiv_lt h0
        have hrewrite : ((t : ℝ) / α + (k : ℝ)) * α = (t : ℝ) + (k : ℝ) * α := by
          field_simp [h0.ne']
        linarith
    exact ⟨hn0, (Nat.floor_eq_iff (mul_nonneg n.cast_nonneg h0.le)).2 ⟨hlow, hupper⟩⟩
  have hge : k ≤ multiplicity α t := by
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
    simpa [multiplicity_def] using hcard
  have hne : (fiber α t).Nonempty := by
    rw [← Finset.card_pos]
    rw [multiplicity_def] at hge
    omega
  let a := (fiber α t).min' hne
  have hsup : fiber α t ⊆ Finset.Icc a (a + k) := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨Finset.min'_le _ n hn, ?_⟩
    have ha_mem : a ∈ fiber α t := Finset.min'_mem _ hne
    rw [mem_fiber_iff h0, natSeq_def] at ha_mem hn
    have ha_low : (t : ℝ) ≤ (a : ℝ) * α := by
      rw [← ha_mem.2]
      exact Nat.floor_le (mul_nonneg a.cast_nonneg h0.le)
    have hn_hi : (n : ℝ) * α < (t : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one ((n : ℝ) * α)
      rw [hn.2] at h
      exact h
    by_contra hgt
    push Not at hgt
    have hle : (a : ℝ) + ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hgt
    nlinarith
  have hle : multiplicity α t ≤ k + 1 := by
    have hcard := Finset.card_le_card hsup
    rw [Nat.card_Icc] at hcard
    rw [multiplicity_def]
    omega
  omega

private lemma sum_multiplicity_range {α : ℝ} (h0 : 0 < α) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), multiplicity α t =
      ⌈((N + 1 : ℕ) : ℝ) / α⌉₊ - 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) (fiber α) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [mem_fiber_iff h0] at hn1 hn2
    exact hne (hn1.2.symm.trans hn2.2)
  have hunion : (Finset.range (N + 1)).biUnion (fiber α) =
      Finset.Ico 1 ⌈((N + 1 : ℕ) : ℝ) / α⌉₊ := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_fiber_iff h0, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ht, hn0, rfl⟩
      refine ⟨hn0, ?_⟩
      rw [natSeq_def] at ht
      have hlt : (n : ℝ) * α < ((N + 1 : ℕ) : ℝ) :=
        (Nat.floor_lt (mul_nonneg n.cast_nonneg h0.le)).1 ht
      exact Nat.lt_ceil.2 ((lt_div_iff₀ h0).2 hlt)
    · rintro ⟨hn1, hn_ceil⟩
      have hlt : (n : ℝ) * α < ((N + 1 : ℕ) : ℝ) := (lt_div_iff₀ h0).1 (Nat.lt_ceil.1 hn_ceil)
      have hfl : natSeq α n < N + 1 := by
        rw [natSeq_def]
        exact (Nat.floor_lt (mul_nonneg n.cast_nonneg h0.le)).2 hlt
      exact ⟨natSeq α n, hfl, hn1, rfl⟩
  simp_rw [multiplicity_def]
  rw [← Finset.card_biUnion hdisj, hunion, Nat.card_Ico]

private lemma sum_multiplicity_range_lt {α : ℝ} (h0 : 0 < α) (N : ℕ) :
    ((∑ t ∈ Finset.range (N + 1), multiplicity α t : ℕ) : ℝ) <
      ((N + 1 : ℕ) : ℝ) / α := by
  rw [sum_multiplicity_range h0 N]
  have hX : 0 < ((N + 1 : ℕ) : ℝ) / α := div_pos (by positivity) h0
  have hceil_pos : 1 ≤ ⌈((N + 1 : ℕ) : ℝ) / α⌉₊ := Nat.ceil_pos.2 hX
  have hceil_lt : (⌈((N + 1 : ℕ) : ℝ) / α⌉₊ : ℝ) < ((N + 1 : ℕ) : ℝ) / α + 1 :=
    Nat.ceil_lt_add_one hX.le
  rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  linarith

private lemma sub_one_le_sum_multiplicity_range {α : ℝ} (h0 : 0 < α) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) / α - 1 ≤
      ((∑ t ∈ Finset.range (N + 1), multiplicity α t : ℕ) : ℝ) := by
  rw [sum_multiplicity_range h0 N]
  have hX : 0 < ((N + 1 : ℕ) : ℝ) / α := div_pos (by positivity) h0
  have hceil_pos : 1 ≤ ⌈((N + 1 : ℕ) : ℝ) / α⌉₊ := Nat.ceil_pos.2 hX
  have hle_ceil : ((N + 1 : ℕ) : ℝ) / α ≤ (⌈((N + 1 : ℕ) : ℝ) / α⌉₊ : ℝ) := Nat.le_ceil _
  rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  linarith

/-- For any real $\alpha$ with $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, infinitely many
natural numbers $t$ occur with multiplicity $k$ in `natSeq α`. -/
theorem infinite_multiplicity_eq {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    {t : ℕ | multiplicity α t = k}.Infinite := by
  have h0 : 0 < α := lt_trans (by positivity) hlo
  intro hfin
  let T : ℕ := hfin.toFinset.sup id + 1
  have hsucc : ∀ t ≥ T, multiplicity α t = k + 1 := by
    intro t ht
    have hnot : multiplicity α t ≠ k := by
      intro hmem
      have hle : t ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.2 hmem)
      omega
    rcases multiplicity_eq_or_succ hk hlo hhi t with heq | heq
    · exact (hnot heq).elim
    · exact heq
  have hpos_gap : 0 < (k : ℝ) + 1 - 1 / α := by
    have : 1 / α < (k : ℝ) + 1 := (div_lt_iff₀ h0).2 (by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo
      linarith)
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (((T : ℝ) / α) / ((k : ℝ) + 1 - 1 / α))
  let N : ℕ := T + M
  have hN1 : N + 1 = T + (M + 1) := by dsimp [N]; omega
  have hsum_split : ∑ t ∈ Finset.range (N + 1), multiplicity α t =
      (∑ t ∈ Finset.range T, multiplicity α t) +
        ∑ i ∈ Finset.range (M + 1), multiplicity α (T + i) := by
    rw [hN1, Finset.sum_range_add]
  have htail : ∑ i ∈ Finset.range (M + 1), multiplicity α (T + i) = (M + 1) * (k + 1) := by
    calc ∑ i ∈ Finset.range (M + 1), multiplicity α (T + i)
        = ∑ _i ∈ Finset.range (M + 1), (k + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ hsucc (T + i) (by omega)
      _ = (M + 1) * (k + 1) := by simp
  have hlt := sum_multiplicity_range_lt h0 N
  rw [hsum_split, htail] at hlt
  have hbound : ((M + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) < ((N + 1 : ℕ) : ℝ) / α := by
    have hnonneg : (0 : ℝ) ≤ (∑ t ∈ Finset.range T, multiplicity α t : ℕ) := Nat.cast_nonneg _
    push_cast at hnonneg hlt ⊢
    linarith
  have hN_cast : ((N + 1 : ℕ) : ℝ) / α = ((M + 1 : ℕ) : ℝ) * (1 / α) + (T : ℝ) / α := by
    push_cast [N]
    field_simp [h0.ne']
    ring
  rw [hN_cast] at hbound
  have hM_bound : (T : ℝ) / α < (M : ℝ) * ((k : ℝ) + 1 - 1 / α) :=
    (div_lt_iff₀ hpos_gap).1 hM
  have hM1 : (M : ℝ) * ((k : ℝ) + 1 - 1 / α) < ((M + 1 : ℕ) : ℝ) * ((k : ℝ) + 1 - 1 / α) := by
    push_cast
    nlinarith
  linarith

/-- For any real $\alpha$ with $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, infinitely many
natural numbers $t$ occur with multiplicity $k + 1$ in `natSeq α`. -/
theorem infinite_multiplicity_eq_succ {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    {t : ℕ | multiplicity α t = k + 1}.Infinite := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  intro hfin
  let T : ℕ := hfin.toFinset.sup id + 1
  have hkeq : ∀ t ≥ T, multiplicity α t = k := by
    intro t ht
    have hnot : multiplicity α t ≠ k + 1 := by
      intro hmem
      have hle : t ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.2 hmem)
      omega
    rcases multiplicity_eq_or_succ hk hlo hhi t with heq | heq
    · exact heq
    · exact (hnot heq).elim
  let C : ℕ := ∑ t ∈ Finset.range T, multiplicity α t
  have hpos_gap : 0 < 1 / α - (k : ℝ) := by
    have h1 : (k : ℝ) < 1 / α := (lt_div_iff₀ h0).2 (by
      rw [mul_comm]
      exact (lt_div_iff₀ hk0).1 hhi)
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (((C : ℝ) + 1) / (1 / α - (k : ℝ)))
  let N : ℕ := max T M
  have hTN : T ≤ N := le_max_left T M
  have hMN : M ≤ N := le_max_right T M
  have hN1 : N + 1 = T + (N + 1 - T) := by omega
  have hsum_split : ∑ t ∈ Finset.range (N + 1), multiplicity α t =
      C + ∑ i ∈ Finset.range (N + 1 - T), multiplicity α (T + i) := by
    dsimp only [C]
    rw [hN1, Finset.sum_range_add, Nat.add_sub_cancel_left]
  have htail : ∑ i ∈ Finset.range (N + 1 - T), multiplicity α (T + i) = (N + 1 - T) * k := by
    calc ∑ i ∈ Finset.range (N + 1 - T), multiplicity α (T + i)
        = ∑ _i ∈ Finset.range (N + 1 - T), k := by
          refine Finset.sum_congr rfl fun i _ ↦ hkeq (T + i) (by omega)
      _ = (N + 1 - T) * k := by simp
  have hlow := sub_one_le_sum_multiplicity_range h0 N
  rw [hsum_split, htail] at hlow
  have hle_sum : ((C + (N + 1 - T) * k : ℕ) : ℝ) ≤ (C : ℝ) + ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by
    have hsub : N + 1 - T ≤ N + 1 := Nat.sub_le _ _
    have hmul : (N + 1 - T) * k ≤ (N + 1) * k := Nat.mul_le_mul_right k hsub
    exact_mod_cast Nat.add_le_add_left hmul C
  have hN_mul : ((N + 1 : ℕ) : ℝ) * (1 / α - (k : ℝ)) ≤ (C : ℝ) + 1 := by
    have hdiv : ((N + 1 : ℕ) : ℝ) / α = ((N + 1 : ℕ) : ℝ) * (1 / α) := by ring
    linarith
  have hM_bound : (C : ℝ) + 1 < (M : ℝ) * (1 / α - (k : ℝ)) := (div_lt_iff₀ hpos_gap).1 hM
  have hMN_cast : (M : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hMN
  have hcontra : (M : ℝ) * (1 / α - (k : ℝ)) < ((N + 1 : ℕ) : ℝ) * (1 / α - (k : ℝ)) :=
    mul_lt_mul_of_pos_right hMN_cast hpos_gap
  linarith

end Dichotomy

/-!
## Möbius reduction slopes and continued-fraction expansion
-/

section SlopeReduction

/-- One-step Möbius slope reduction $\alpha \mapsto \alpha / (1 - \alpha)$. -/
noncomputable def stepSlope (α : ℝ) : ℝ :=
  α / (1 - α)

/-- Definitional unfolding of `Beatty.stepSlope`. -/
theorem stepSlope_def (α : ℝ) : stepSlope α = α / (1 - α) :=
  rfl

/-- For $\alpha \neq 1$, $\alpha / (1 - \alpha) = -1 + 1 / (1 - \alpha)$. -/
theorem stepSlope_eq_neg_one_add {α : ℝ} (hα : α ≠ 1) :
    stepSlope α = -1 + 1 / (1 - α) := by
  rw [stepSlope_def]
  have hne : 1 - α ≠ 0 := sub_ne_zero.2 hα.symm
  field_simp [hne]
  ring

/-- $k$-step iterated Möbius slope reduction $\alpha \mapsto \alpha / (1 - k \alpha)$. -/
noncomputable def iterStepSlope (α : ℝ) (k : ℕ) : ℝ :=
  α / (1 - (k : ℝ) * α)

/-- Definitional unfolding of `Beatty.iterStepSlope`. -/
theorem iterStepSlope_def (α : ℝ) (k : ℕ) :
    iterStepSlope α k = α / (1 - (k : ℝ) * α) :=
  rfl

/-- Zero iterations of the Möbius slope reduction leave $\alpha$ unchanged. -/
@[simp, grind =]
theorem iterStepSlope_zero (α : ℝ) : iterStepSlope α 0 = α := by
  simp [iterStepSlope_def]

/-- One iteration of the Möbius slope reduction equals `Beatty.stepSlope`. -/
@[simp, grind =]
theorem iterStepSlope_one (α : ℝ) : iterStepSlope α 1 = stepSlope α := by
  simp [iterStepSlope_def, stepSlope_def]

/-- Stepwise recurrence for `Beatty.iterStepSlope`:
`iterStepSlope α (k + 1) = stepSlope (iterStepSlope α k)` whenever `1 - k * α ≠ 0`. -/
theorem iterStepSlope_succ {α : ℝ} {k : ℕ} (hk : 1 - (k : ℝ) * α ≠ 0) :
    iterStepSlope α (k + 1) = stepSlope (iterStepSlope α k) := by
  rw [iterStepSlope_def, stepSlope_def, iterStepSlope_def]
  have hsub : 1 - α / (1 - (k : ℝ) * α) =
      (1 - ((k + 1 : ℕ) : ℝ) * α) / (1 - (k : ℝ) * α) := by
    calc 1 - α / (1 - (k : ℝ) * α)
        = (1 - (k : ℝ) * α) / (1 - (k : ℝ) * α) - α / (1 - (k : ℝ) * α) := by rw [div_self hk]
      _ = (1 - ((k + 1 : ℕ) : ℝ) * α) / (1 - (k : ℝ) * α) := by
          rw [← sub_div]
          congr 1
          push_cast
          ring
  rw [hsub, div_div_div_cancel_right₀ hk]

/-- Recursive continued-fraction tail with $m$ leading twos:
`twoTailCF 0 x = 1 - x` and `twoTailCF (m + 1) x = 2 - 1 / twoTailCF m x`. -/
noncomputable def twoTailCF : ℕ → ℝ → ℝ
  | 0, x => 1 - x
  | m + 1, x => 2 - 1 / twoTailCF m x

/-- Base case of `Beatty.twoTailCF`. -/
@[simp, grind =]
theorem twoTailCF_zero (x : ℝ) : twoTailCF 0 x = 1 - x :=
  rfl

/-- Recursive step of `Beatty.twoTailCF`. -/
@[simp, grind =]
theorem twoTailCF_succ (m : ℕ) (x : ℝ) :
    twoTailCF (m + 1) x = 2 - 1 / twoTailCF m x :=
  rfl

/-- Continued-fraction expansion $-1 + 1 / (2 - \cdots - 1 / (1 - \alpha))$ with $m$ twos. -/
noncomputable def iterCF (m : ℕ) (α : ℝ) : ℝ :=
  -1 + 1 / twoTailCF m α

/-- Definitional unfolding of `Beatty.iterCF`. -/
theorem iterCF_def (m : ℕ) (α : ℝ) : iterCF m α = -1 + 1 / twoTailCF m α :=
  rfl

private lemma twoTailCF_eq (m : ℕ) {α : ℝ} (hα : ∀ j ≤ m, (j : ℝ) * α ≠ 1) :
    twoTailCF m α = (1 - ((m : ℝ) + 1) * α) / (1 - (m : ℝ) * α) := by
  induction m with
  | zero =>
    simp [twoTailCF_zero]
  | succ m ih =>
    have hm : ∀ j ≤ m, (j : ℝ) * α ≠ 1 := fun j hj ↦ hα j (Nat.le_succ_of_le hj)
    have hih := ih hm
    have hne0 : 1 - (m : ℝ) * α ≠ 0 := sub_ne_zero.2 (hα m (Nat.le_succ m)).symm
    have hne1 : 1 - ((m : ℝ) + 1) * α ≠ 0 := by
      have h := hα (m + 1) le_rfl
      push_cast at h
      exact sub_ne_zero.2 h.symm
    rw [twoTailCF_succ, hih]
    push_cast
    field_simp [hne0, hne1]
    ring

/-- The continued-fraction expansion with $m$ twos equals the $(m + 1)$-step iterated Möbius
slope reduction `iterStepSlope α (m + 1)` whenever no denominator vanishes. -/
theorem iterCF_eq_iterStepSlope (m : ℕ) {α : ℝ} (hα : ∀ j ≤ m + 1, (j : ℝ) * α ≠ 1) :
    iterCF m α = iterStepSlope α (m + 1) := by
  have hm : ∀ j ≤ m, (j : ℝ) * α ≠ 1 := fun j hj ↦ hα j (Nat.le_succ_of_le hj)
  have htail := twoTailCF_eq m hm
  have hne0 : 1 - (m : ℝ) * α ≠ 0 := sub_ne_zero.2 (hα m (Nat.le_succ m)).symm
  have hne1 : 1 - ((m : ℝ) + 1) * α ≠ 0 := by
    have h := hα (m + 1) le_rfl
    push_cast at h
    exact sub_ne_zero.2 h.symm
  rw [iterCF_def, htail, iterStepSlope_def]
  push_cast
  field_simp [hne0, hne1]
  ring

/-- Reciprocal identity $1 / \text{stepSlope}(\alpha) = 1 / \alpha - 1$ for $\alpha \neq 0, 1$. -/
theorem inv_stepSlope {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    1 / stepSlope α = 1 / α - 1 := by
  rw [stepSlope_def]
  have hne : 1 - α ≠ 0 := sub_ne_zero.2 h1.symm
  field_simp [h0, hne]

/-- Reciprocal identity $1 / \text{iterStepSlope}(\alpha, k) = 1 / \alpha - k$ for
$\alpha \neq 0$ and $k \alpha \neq 1$. -/
theorem inv_iterStepSlope {α : ℝ} (k : ℕ) (h0 : α ≠ 0) (hk : (k : ℝ) * α ≠ 1) :
    1 / iterStepSlope α k = 1 / α - (k : ℝ) := by
  rw [iterStepSlope_def]
  have hne : 1 - (k : ℝ) * α ≠ 0 := sub_ne_zero.2 hk.symm
  field_simp [h0, hne]

/-- The one-step Möbius reduction preserves irrationality. -/
theorem irrational_stepSlope {α : ℝ} (hi : Irrational α) : Irrational (stepSlope α) := by
  rw [stepSlope_eq_neg_one_add hi.ne_one]
  have h1 : Irrational (1 - α) := by
    simpa [sub_eq_add_neg] using hi.neg.intCast_add 1
  have h2 : Irrational (1 / (1 - α)) := by
    simpa [one_div] using h1.inv
  simpa using h2.intCast_add (-1)

/-- The $k$-step iterated Möbius reduction preserves irrationality for all $k \in \mathbb{N}$. -/
theorem irrational_iterStepSlope (k : ℕ) {α : ℝ} (hi : Irrational α) :
    Irrational (iterStepSlope α k) := by
  induction k with
  | zero =>
    simpa using hi
  | succ k ih =>
    have hk : 1 - (k : ℝ) * α ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · exact sub_ne_zero.2 ((hi.natCast_mul hk0.ne').ne_one).symm
    rw [iterStepSlope_succ hk]
    exact irrational_stepSlope ih

/-- If $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, then the $k$-step Möbius reduced slope
satisfies $1 < \text{iterStepSlope } \alpha\, k$. -/
theorem one_lt_iterStepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    1 < iterStepSlope α k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hden : 0 < 1 - (k : ℝ) * α := by
    have := (lt_div_iff₀ hk0).1 hhi
    linarith
  have hnum : 1 - (k : ℝ) * α < α := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo
    linarith
  rw [iterStepSlope_def]
  exact (one_lt_div hden).2 hnum

end SlopeReduction

/-!
## Multiplicity shift and complementary Beatty characterization
-/

section Characterization

/-- For irrational $\alpha$ with $0 < \alpha < 1$, every $t \in \mathbb{N}$ satisfies
`multiplicity α t = multiplicity (stepSlope α) t + 1`. -/
theorem multiplicity_eq_multiplicity_stepSlope_add_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hi : Irrational α) (t : ℕ) :
    multiplicity α t = multiplicity (stepSlope α) t + 1 := by
  have hβ_pos : 0 < stepSlope α := div_pos h0 (sub_pos.2 h1)
  have hβ_irr : Irrational (stepSlope α) := irrational_stepSlope hi
  have hinv : 1 / α = 1 / stepSlope α + 1 := by
    linarith [inv_stepSlope h0.ne' h1.ne]
  have hfloor : ∀ m : ℕ, ⌊(m : ℝ) / α⌋₊ = ⌊(m : ℝ) / stepSlope α⌋₊ + m := by
    intro m
    have hnn : 0 ≤ (m : ℝ) / stepSlope α := div_nonneg m.cast_nonneg hβ_pos.le
    have heq : (m : ℝ) / α = (m : ℝ) / stepSlope α + (m : ℕ) := by
      calc (m : ℝ) / α = (m : ℝ) * (1 / α) := by ring
        _ = (m : ℝ) * (1 / stepSlope α + 1) := by rw [hinv]
        _ = (m : ℝ) / stepSlope α + (m : ℕ) := by ring
    rw [heq, Nat.floor_add_natCast hnn]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [multiplicity_zero h0 hi, multiplicity_zero hβ_pos hβ_irr]
    simpa using hfloor 1
  · rw [multiplicity_pos_eq_floor_sub h0 hi ht, multiplicity_pos_eq_floor_sub hβ_pos hβ_irr ht]
    rw [hfloor (t + 1), hfloor t]
    have hmono : ⌊(t : ℝ) / stepSlope α⌋₊ ≤ ⌊((t + 1 : ℕ) : ℝ) / stepSlope α⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by norm_cast; omega) hβ_pos.le)
    omega

/-- One-step multiplicity equivalence at $t > 0$ for irrational $\alpha$ with
$1 / (k + 1) < \alpha < 1 / k$. -/
theorem multiplicity_eq_succ_iff_stepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α)
    {t : ℕ} (_ht : 0 < t) :
    multiplicity α t = k + 1 ↔ multiplicity (stepSlope α) t = k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have h1 : α < 1 := lt_of_lt_of_le hhi (div_le_one_of_le₀ (by exact_mod_cast hk) hk0.le)
  rw [multiplicity_eq_multiplicity_stepSlope_add_one h0 h1 hi t]
  omega

/-- At $t = 0$, for any real $\alpha$ with $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$, we have
`multiplicity α 0 = k` and `multiplicity (stepSlope α) 0 = k - 1`. -/
theorem multiplicity_zero_stepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    multiplicity α 0 = k ∧ multiplicity (stepSlope α) 0 = k - 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have h1 : α < 1 := lt_of_lt_of_le hhi (div_le_one_of_le₀ (by exact_mod_cast hk) hk0.le)
  refine ⟨multiplicity_zero_eq hk hlo hhi, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hβ1 : 1 < stepSlope α := by
      simpa using one_lt_iterStepSlope (le_refl 1) hlo hhi
    have hfib : fiber (stepSlope α) 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rw [mem_fiber_iff (zero_lt_one.trans hβ1)] at hn
      have hpos := natSeq_pos hβ1.le hn.1
      omega
    simp [multiplicity_def, hfib]
  · have hkm1 : 1 ≤ k - 1 := by omega
    have hinv_s : 1 / stepSlope α = 1 / α - 1 := inv_stepSlope h0.ne' h1.ne
    have hβ_pos : 0 < stepSlope α := div_pos h0 (sub_pos.2 h1)
    have hinv_lo : (k : ℝ) < 1 / α := (lt_div_iff₀ h0).2 (by
      rw [mul_comm]
      exact (lt_div_iff₀ hk0).1 hhi)
    have hinv_hi : 1 / α < (k : ℝ) + 1 := (div_lt_iff₀ h0).2 (by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).1 hlo)
    have hlo' : 1 / (((k - 1 : ℕ) : ℝ) + 1) < stepSlope α := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hstep : 1 / stepSlope α < (k : ℝ) := by linarith
      have hpos_k : (0 : ℝ) < (k : ℝ) - 1 + 1 := by linarith
      have hmul : 1 < stepSlope α * ((k : ℝ) - 1 + 1) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hβ_pos).1 (by linarith : 1 / stepSlope α < (k : ℝ) - 1 + 1)
      exact (div_lt_iff₀ hpos_k).2 hmul
    have hhi' : stepSlope α < 1 / ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hstep : (k : ℝ) - 1 < 1 / stepSlope α := by linarith
      have hmul : stepSlope α * ((k : ℝ) - 1) < 1 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hβ_pos).1 hstep
      exact (lt_div_iff₀ hk1_pos).2 hmul
    exact multiplicity_zero_eq hkm1 hlo' hhi'

/-- Exact $k$-step multiplicity identity: for irrational $\alpha > 0$ with $k \alpha < 1$ and
every $t \in \mathbb{N}$, `multiplicity α t = multiplicity (iterStepSlope α k) t + k`. -/
theorem multiplicity_eq_multiplicity_iterStepSlope_add {k : ℕ} {α : ℝ}
    (h0 : 0 < α) (hk : (k : ℝ) * α < 1) (hi : Irrational α) (t : ℕ) :
    multiplicity α t = multiplicity (iterStepSlope α k) t + k := by
  have hden : 0 < 1 - (k : ℝ) * α := sub_pos.2 hk
  have hβ_pos : 0 < iterStepSlope α k := div_pos h0 hden
  have hβ_irr : Irrational (iterStepSlope α k) := irrational_iterStepSlope k hi
  have hinv : 1 / α = 1 / iterStepSlope α k + (k : ℝ) := by
    linarith [inv_iterStepSlope k h0.ne' hk.ne]
  have hfloor : ∀ m : ℕ, ⌊(m : ℝ) / α⌋₊ = ⌊(m : ℝ) / iterStepSlope α k⌋₊ + m * k := by
    intro m
    have hnn : 0 ≤ (m : ℝ) / iterStepSlope α k := div_nonneg m.cast_nonneg hβ_pos.le
    have heq : (m : ℝ) / α = (m : ℝ) / iterStepSlope α k + ((m * k : ℕ) : ℝ) := by
      calc (m : ℝ) / α = (m : ℝ) * (1 / α) := by ring
        _ = (m : ℝ) * (1 / iterStepSlope α k + (k : ℝ)) := by rw [hinv]
        _ = (m : ℝ) / iterStepSlope α k + ((m * k : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Nat.floor_add_natCast hnn]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [multiplicity_zero h0 hi, multiplicity_zero hβ_pos hβ_irr]
    simpa using hfloor 1
  · rw [multiplicity_pos_eq_floor_sub h0 hi ht, multiplicity_pos_eq_floor_sub hβ_pos hβ_irr ht]
    rw [hfloor (t + 1), hfloor t]
    have hmono :
        ⌊(t : ℝ) / iterStepSlope α k⌋₊ ≤ ⌊((t + 1 : ℕ) : ℝ) / iterStepSlope α k⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by norm_cast; omega) hβ_pos.le)
    have hmul : (t + 1) * k = t * k + k := by ring
    omega

/-- **Full $k$-step multiplicity-to-Beatty theorem**: for $k \ge 1$, irrational $\alpha$ with
$1 / (k + 1) < \alpha < 1 / k$, and $\beta = \text{iterStepSlope } \alpha\, k$, a natural number
$t \in \mathbb{N}$ has multiplicity $k + 1$ in `natSeq α` if and only if $t$ appears in the
positive-index Beatty sequence `natSeq β`. -/
theorem multiplicity_eq_succ_iff_mem_natSeq {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α) (t : ℕ) :
    multiplicity α t = k + 1 ↔ ∃ n : ℕ, 0 < n ∧ natSeq (iterStepSlope α k) n = t := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have h0 : 0 < α := lt_trans (by positivity) hlo
  have hka : (k : ℝ) * α < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hk0).1 hhi
  have hβ1 : 1 < iterStepSlope α k := one_lt_iterStepSlope hk hlo hhi
  have hβ0 : 0 < iterStepSlope α k := zero_lt_one.trans hβ1
  rw [multiplicity_eq_multiplicity_iterStepSlope_add h0 hka hi t]
  have hle1 : multiplicity (iterStepSlope α k) t ≤ 1 := by
    rw [multiplicity_def, Finset.card_le_one]
    intro n₁ hn₁ n₂ hn₂
    rw [mem_fiber_iff hβ0] at hn₁ hn₂
    exact natSeq_injective hβ1 (hn₁.2.trans hn₂.2.symm)
  have hcard1 : multiplicity (iterStepSlope α k) t = 1 ↔
      (fiber (iterStepSlope α k) t).Nonempty := by
    rw [multiplicity_def]
    constructor
    · intro h
      exact Finset.card_pos.1 (by omega)
    · intro hne
      have hpos : 0 < (fiber (iterStepSlope α k) t).card := Finset.card_pos.2 hne
      rw [multiplicity_def] at hle1
      omega
  calc multiplicity (iterStepSlope α k) t + k = k + 1
      ↔ multiplicity (iterStepSlope α k) t = 1 := by omega
    _ ↔ (fiber (iterStepSlope α k) t).Nonempty := hcard1
    _ ↔ ∃ n : ℕ, 0 < n ∧ natSeq (iterStepSlope α k) n = t := by
      simp [Finset.Nonempty, mem_fiber_iff hβ0]

private lemma holderConjugate_div_sub_one {β : ℝ} (hβ : 1 < β) :
    β.HolderConjugate (β / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.2 hβ
  have hγ0 : 0 < β / (β - 1) := div_pos hβ0 hsub
  refine ⟨?_, hβ0, hγ0⟩
  rw [inv_one]
  field_simp [hβ0.ne', hsub.ne']
  ring

/-- The reduced slope $\beta = \text{iterStepSlope } \alpha\, k$ and $\gamma = \beta / (\beta - 1)$
form a real Hölder conjugate pair whenever $k \ge 1$ and $1 / (k + 1) < \alpha < 1 / k$. -/
theorem holderConjugate_iterStepSlope {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) :
    (iterStepSlope α k).HolderConjugate (iterStepSlope α k / (iterStepSlope α k - 1)) :=
  holderConjugate_div_sub_one (one_lt_iterStepSlope hk hlo hhi)

/-- **Partition corollary**: under the same hypotheses, with
$\gamma = \beta / (\beta - 1)$ ($\beta = \text{iterStepSlope } \alpha\, k$), a positive integer
$t > 0$ has multiplicity $k$ in `natSeq α` if and only if $t$ appears in the complementary
positive-index Beatty sequence `natSeq γ`. -/
theorem compl_multiplicity_eq_natSeq {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : 1 / ((k : ℝ) + 1) < α) (hhi : α < 1 / (k : ℝ)) (hi : Irrational α)
    {t : ℕ} (ht : 0 < t) :
    multiplicity α t = k ↔
      ∃ n : ℕ, 0 < n ∧ natSeq (iterStepSlope α k / (iterStepSlope α k - 1)) n = t := by
  have hconj := holderConjugate_iterStepSlope hk hlo hhi
  have hβ_irr : Irrational (iterStepSlope α k) := irrational_iterStepSlope k hi
  have hdisj := disjoint_natSeq_pos hconj hβ_irr
  have hunion := natSeq_pos_union hconj hβ_irr
  have hdich := multiplicity_eq_or_succ hk hlo hhi t
  have hsucc := multiplicity_eq_succ_iff_mem_natSeq hk hlo hhi hi t
  have hnot : multiplicity α t = k ↔ multiplicity α t ≠ k + 1 := by omega
  rw [hnot, ne_eq, hsucc]
  constructor
  · intro hnot_mem
    have ht_mem : t ∈ natSeq (iterStepSlope α k) '' Set.Ioi 0 ∪
        natSeq (iterStepSlope α k / (iterStepSlope α k - 1)) '' Set.Ioi 0 := by
      rw [hunion]
      exact ht
    rcases ht_mem with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · exact (hnot_mem ⟨n, hn, rfl⟩).elim
    · exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩ ⟨m, hm, hm_eq⟩
    exact Set.disjoint_left.1 hdisj ⟨m, hm, hm_eq⟩ ⟨n, hn, rfl⟩

end Characterization

/-!
## Concrete non-vacuity and sharpness witnesses
-/

section Examples

private lemma two_lt_sqrt_five_lt_three : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Bounds $1 / 3 < 1 / \sqrt{5} < 1 / 2$ placing $\alpha = 1 / \sqrt{5}$ in the $k = 2$ regime. -/
theorem inv_sqrt_five_bounds :
    1 / ((2 : ℝ) + 1) < 1 / Real.sqrt 5 ∧ 1 / Real.sqrt 5 < 1 / (2 : ℝ) := by
  obtain ⟨h2, h3⟩ := two_lt_sqrt_five_lt_three
  have hs0 : 0 < Real.sqrt 5 := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hs0]
    linarith
  · rw [div_lt_div_iff₀ hs0 (by norm_num)]
    linarith

/-- Irrationality of $1 / \sqrt{5}$. -/
theorem irrational_inv_sqrt_five : Irrational (1 / Real.sqrt 5) := by
  have hnsq : ¬ IsSquare 5 := by
    rintro ⟨m, hm⟩
    have hm_lt : m < 3 := by nlinarith
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> omega
  have hsqrt : Irrational (Real.sqrt 5) := by
    simpa using irrational_sqrt_natCast_iff.2 hnsq
  simpa [one_div] using hsqrt.inv

/-- At $\alpha = 1 / \sqrt{5}$ and $k = 2$, the reduced slope is $\sqrt{5} + 2 > 2$, witnessing
that the reduced Beatty slope $\beta > 1$ need not lie in $(1, 2)$. -/
theorem iterStepSlope_inv_sqrt_five_two :
    iterStepSlope (1 / Real.sqrt 5) 2 = Real.sqrt 5 + 2 ∧
      2 < iterStepSlope (1 / Real.sqrt 5) 2 := by
  obtain ⟨h2, _⟩ := two_lt_sqrt_five_lt_three
  have hs0 : Real.sqrt 5 ≠ 0 := by linarith
  have hsub : Real.sqrt 5 - 2 ≠ 0 := by linarith
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : iterStepSlope (1 / Real.sqrt 5) 2 = Real.sqrt 5 + 2 := by
    rw [iterStepSlope_def]
    push_cast
    have hden : 1 - 2 * (1 / Real.sqrt 5) = (Real.sqrt 5 - 2) / Real.sqrt 5 := by
      field_simp [hs0]
    rw [hden, div_div_div_cancel_right₀ hs0]
    rw [div_eq_iff hsub]
    nlinarith
  exact ⟨heq, by linarith⟩

/-- At $\alpha = 1 / \sqrt{5}$ and $m = 1$, the recursive continued-fraction expansion
`iterCF 1 α` equals `iterStepSlope α 2`. -/
theorem iterCF_inv_sqrt_five_one :
    iterCF 1 (1 / Real.sqrt 5) = iterStepSlope (1 / Real.sqrt 5) 2 := by
  refine iterCF_eq_iterStepSlope 1 ?_
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · norm_num
  · exact (irrational_inv_sqrt_five.natCast_mul hj0.ne').ne_one

/-- Concrete multiplicity witness at $t = 0$: `multiplicity (1 / Real.sqrt 5) 0 = 2`. -/
theorem multiplicity_zero_one_witness : multiplicity (1 / Real.sqrt 5) 0 = 2 := by
  obtain ⟨hlo, hhi⟩ := inv_sqrt_five_bounds
  exact multiplicity_zero_eq (by omega) hlo hhi

/-- Concrete $(k + 1)$-multiplicity witness at $t = 4$: `multiplicity (1 / Real.sqrt 5) 4 = 3`. -/
theorem multiplicity_four_witness : multiplicity (1 / Real.sqrt 5) 4 = 3 := by
  obtain ⟨hlo, _⟩ := inv_sqrt_five_bounds
  have h0 : 0 < 1 / Real.sqrt 5 := lt_trans (by norm_num) hlo
  rw [multiplicity_pos_eq_floor_sub h0 irrational_inv_sqrt_five (by norm_num)]
  have h4_eq : ((4 : ℕ) : ℝ) / (1 / Real.sqrt 5) = 4 * Real.sqrt 5 := by
    rw [div_div_eq_mul_div, div_one]
    norm_num
  have h5_eq : ((4 + 1 : ℕ) : ℝ) / (1 / Real.sqrt 5) = 5 * Real.sqrt 5 := by
    rw [div_div_eq_mul_div, div_one]
    norm_num
  have hfl4 : ⌊4 * Real.sqrt 5⌋₊ = 8 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hlo4 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have hhi4 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    constructor <;> norm_num <;> linarith
  have hfl5 : ⌊5 * Real.sqrt 5⌋₊ = 11 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hlo5 : (11 / 5 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have hhi5 : Real.sqrt 5 < 12 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    constructor <;> norm_num <;> linarith
  rw [h5_eq, h4_eq, hfl5, hfl4]

end Examples

end Beatty
