module

public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded-Period-Free Words and the Chee–Gabrys–Kiah–Yaakobi Density Bound

This module develops $(\ell, t)$-bounded-period-free words (`List.IsBoundedPeriodFree`) and the
associated block set $R_\alpha(n, \ell, t)$ (`Set.boundedPeriodFreeSet`), proving basic structural
properties (minimal-period characterization, monotonicity, factor closure, and short-word inclusion)
together with the Chee–Gabrys–Kiah–Yaakobi upper bound on the complement cardinality and lower
bound $|R_\alpha(n, \ell, t)| \ge 2^{n - 1}$ for binary alphabets when
$t \ge \lceil \log_2 n \rceil + \ell + 1$.

## Main declarations

* `List.IsBoundedPeriodFree`, `List.isBoundedPeriodFree_def`, `List.isBoundedPeriodFree_iff`,
  `List.isBoundedPeriodFree_iff_minimalPeriod`, `List.IsBoundedPeriodFree.mono`,
  `List.IsBoundedPeriodFree.infix`, `List.isBoundedPeriodFree_of_length_le`,
  `List.isBoundedPeriodFree_zero`: bounded-period-free words and structural closure.
* `Set.boundedPeriodFreeSet`, `Set.boundedPeriodFreeSet_def`, `Set.mem_boundedPeriodFreeSet_iff`,
  `Set.boundedPeriodFreeSet_subset_of_le`: length-$n$ bounded-period-free block sets.
* `Set.ncard_boundedPeriodFreeSetCompl_le`, `Set.ncard_boundedPeriodFreeSet_ge`:
  the Chee–Gabrys–Kiah–Yaakobi complement bound and density bound
  $|R_\alpha(n, \ell, t)| \ge 2^{n - 1}$.
* `List.isBoundedPeriodFree_bool_witness`, `Set.ncard_boundedPeriodFreeSet_ge_sharpness`:
  positive, negative, and threshold-sharpness `Bool` witnesses.

## References

* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace List

variable {α : Type*}

/-- A word $w \in \alpha^*$ is *$(\ell, t)$-bounded-period-free* if every contiguous factor
$u \le_{\mathrm{inf}} w$ admitting a bounded period $1 \le p \le \ell$ has length $|u| \le t$. -/
def IsBoundedPeriodFree (l t : ℕ) (w : List α) : Prop :=
  ∀ u, u <:+: w → ∀ p : ℕ, 1 ≤ p → p ≤ l → u.HasBoundedPeriod p → u.length ≤ t

/-- Definitional expansion of `List.IsBoundedPeriodFree`. -/
theorem isBoundedPeriodFree_def (l t : ℕ) (w : List α) :
    IsBoundedPeriodFree l t w ↔
      ∀ u, u <:+: w → ∀ p : ℕ, 1 ≤ p → p ≤ l → u.HasBoundedPeriod p → u.length ≤ t := by rfl

/-- Equivalence characterization for `List.IsBoundedPeriodFree`. -/
@[grind =]
theorem isBoundedPeriodFree_iff (l t : ℕ) (w : List α) :
    IsBoundedPeriodFree l t w ↔
      ∀ u, u <:+: w → ∀ p : ℕ, 1 ≤ p → p ≤ l → u.HasBoundedPeriod p → u.length ≤ t := by rfl

/-- Characterization of `List.IsBoundedPeriodFree` via `List.minimalPeriod`. -/
theorem isBoundedPeriodFree_iff_minimalPeriod (l t : ℕ) (w : List α) :
    IsBoundedPeriodFree l t w ↔
      ∀ u, u <:+: w → 1 ≤ u.minimalPeriod → u.minimalPeriod ≤ l → u.length ≤ t := by
  refine ⟨fun h u huw h1 hl ↦ ?_, fun h u huw p _ hpl hup ↦ ?_⟩
  · have hne : u ≠ [] := by rintro rfl; simp at h1
    exact h u huw u.minimalPeriod h1 hl (hasBoundedPeriod_minimalPeriod
      ⟨u.length, hasBoundedPeriod_length (length_pos_of_ne_nil hne)⟩)
  · have hne : u ≠ [] := by rintro rfl; exact not_hasBoundedPeriod_nil p hup
    exact h u huw (minimalPeriod_pos hne) ((minimalPeriod_le hup).trans hpl)

/-- Monotonicity of `List.IsBoundedPeriodFree`: decreasing `l` and increasing `t` preserves the
property. -/
theorem IsBoundedPeriodFree.mono {l₁ l₂ t₁ t₂ : ℕ} (hl : l₂ ≤ l₁) (ht : t₁ ≤ t₂)
    {w : List α} (h : IsBoundedPeriodFree l₁ t₁ w) : IsBoundedPeriodFree l₂ t₂ w :=
  fun u huw p hp1 hpl hup ↦ (h u huw p hp1 (hpl.trans hl) hup).trans ht

/-- Any contiguous factor of an `(l, t)`-bounded-period-free word is
`(l, t)`-bounded-period-free. -/
theorem IsBoundedPeriodFree.infix {l t : ℕ} {v w : List α} (hvw : v <:+: w)
    (hw : IsBoundedPeriodFree l t w) : IsBoundedPeriodFree l t v :=
  fun u huv p hp1 hpl hup ↦ hw u (List.IsInfix.trans huv hvw) p hp1 hpl hup

/-- Every word of length at most `t` is `(l, t)`-bounded-period-free. -/
theorem isBoundedPeriodFree_of_length_le (l : ℕ) {t : ℕ} {w : List α} (hw : w.length ≤ t) :
    IsBoundedPeriodFree l t w :=
  fun _ huw _ _ _ _ ↦ huw.length_le.trans hw

/-- Every word is `(0, t)`-bounded-period-free. -/
@[simp]
theorem isBoundedPeriodFree_zero (t : ℕ) (w : List α) : IsBoundedPeriodFree 0 t w :=
  fun _ _ _ hp1 hpl _ ↦ absurd (hp1.trans hpl) (by omega)

end List

namespace Set

/-- The set $R_\alpha(n, \ell, t) \subseteq \alpha^n$ of all length-$n$ words whose contiguous
factors with bounded period at most $\ell$ have length at most $t$. -/
def boundedPeriodFreeSet (α : Type*) (n l t : ℕ) : Set (Fin n → α) :=
  {x | (List.ofFn x).IsBoundedPeriodFree l t}

/-- Definitional expansion of `Set.boundedPeriodFreeSet`. -/
theorem boundedPeriodFreeSet_def (α : Type*) (n l t : ℕ) :
    boundedPeriodFreeSet α n l t = {x | (List.ofFn x).IsBoundedPeriodFree l t} := by rfl

/-- Membership characterization for `Set.boundedPeriodFreeSet`. -/
@[simp, grind =]
theorem mem_boundedPeriodFreeSet_iff {α : Type*} {n l t : ℕ} {x : Fin n → α} :
    x ∈ boundedPeriodFreeSet α n l t ↔ (List.ofFn x).IsBoundedPeriodFree l t := by rfl

/-- Subset monotonicity of `Set.boundedPeriodFreeSet` in `l` and `t`. -/
theorem boundedPeriodFreeSet_subset_of_le (α : Type*) (n : ℕ) {l₁ l₂ t₁ t₂ : ℕ}
    (hl : l₂ ≤ l₁) (ht : t₁ ≤ t₂) :
    boundedPeriodFreeSet α n l₁ t₁ ⊆ boundedPeriodFreeSet α n l₂ t₂ :=
  fun _ hx ↦ hx.mono hl ht

private lemma sum_Icc_two_pow_sub_one (l : ℕ) :
    (∑ p ∈ Finset.Icc 1 l, 2 ^ (p - 1)) = 2 ^ l - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | _
    · simp
    · have heq : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel, pow_succ']
      have := Nat.one_le_pow l 2 (by decide)
      omega

private lemma badWindow_card_le {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α = 2)
    {n t i p : ℕ} (hi : i < n - t) (hp1 : 1 ≤ p) (hpt : p ≤ t + 1) :
    ((Finset.univ : Finset (Fin n → α)).filter fun x ↦
      (((List.ofFn x).drop i).take (t + 1)).HasBoundedPeriod p).card ≤
      2 ^ (p - 1) * 2 ^ (n - t) := by
  let emb : (Fin n → α) → (Fin p → α) × (Fin (n - (t + 1)) → α) := fun x ↦
    (fun k ↦ x ⟨i + k.val, by omega⟩,
     fun j ↦ if j.val < i then x ⟨j.val, by omega⟩ else x ⟨j.val + (t + 1), by omega⟩)
  have hinj : Set.InjOn emb ((Finset.univ : Finset (Fin n → α)).filter fun x ↦
      (((List.ofFn x).drop i).take (t + 1)).HasBoundedPeriod p) := fun x hx y hy hxy ↦ by
    have hpx := (Finset.mem_filter.mp hx).2; have hpy := (Finset.mem_filter.mp hy).2
    have ha := congrArg Prod.fst hxy; have hb := congrArg Prod.snd hxy; ext m
    by_cases hm1 : m.val < i
    · have h1 := congrFun hb ⟨m.val, by omega⟩
      dsimp only [emb] at h1; simp only [hm1, ↓reduceIte] at h1; exact h1
    · by_cases hm2 : i + (t + 1) ≤ m.val
      · have hmeq : (⟨m.val - (t + 1) + (t + 1), by omega⟩ : Fin n) = m :=
          Fin.ext (by dsimp; omega)
        have h1 := congrFun hb ⟨m.val - (t + 1), by omega⟩
        dsimp only [emb] at h1
        have hneg : ¬ (m.val - (t + 1) < i) := by omega
        simp only [hneg, ↓reduceIte, hmeq] at h1; exact h1
      · let r := m.val - i; have hr : r < t + 1 := by omega
        have hlen (z : Fin n → α) : (((List.ofFn z).drop i).take (t + 1)).length = t + 1 := by
          simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
        have hget (z : Fin n → α) {k : ℕ} (hk : k < t + 1)
            (hkl : k < (((List.ofFn z).drop i).take (t + 1)).length) :
            (((List.ofFn z).drop i).take (t + 1))[k]'hkl = z ⟨i + k, by omega⟩ := by
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        have hmod : r % p < p := Nat.mod_lt r hp1
        have hmod_lt : r % p < t + 1 := hmod.trans_le hpt
        have hma : x ⟨i + r % p, by omega⟩ = y ⟨i + r % p, by omega⟩ := by
          have h1 := congrFun ha ⟨r % p, hmod⟩; dsimp only [emb] at h1; exact h1
        have hmx : (⟨i + r, by omega⟩ : Fin n) = m := Fin.ext (by dsimp [r]; omega)
        have hrx : x ⟨i + r, by omega⟩ = x ⟨i + r % p, by omega⟩ := by
          rw [← hget x hr (by rw [hlen x]; exact hr),
            hpx.getElem_eq_mod r (by rw [hlen x]; exact hr)]
          exact hget x hmod_lt (by rw [hlen x]; exact hmod_lt)
        have hry : y ⟨i + r, by omega⟩ = y ⟨i + r % p, by omega⟩ := by
          rw [← hget y hr (by rw [hlen y]; exact hr),
            hpy.getElem_eq_mod r (by rw [hlen y]; exact hr)]
          exact hget y hmod_lt (by rw [hlen y]; exact hmod_lt)
        rw [← hmx, hrx, hma, ← hry]
  have hcard := Finset.card_le_card_of_injOn emb (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hα] at hcard
  exact hcard.trans_eq (by
    rw [show 2 ^ p = 2 ^ (p - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hp1], mul_assoc,
      ← pow_succ', show n - (t + 1) + 1 = n - t by omega])

/-- **Chee–Gabrys–Kiah–Yaakobi complement bound**: for any binary alphabet (`|α| = 2`) and
parameters `l ≤ t + 1`, the complement of `boundedPeriodFreeSet α n l t` has cardinality at
most `(n - t) * (2 ^ l - 1) * 2 ^ (n - t)`. -/
theorem ncard_boundedPeriodFreeSetCompl_le {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {n l t : ℕ} (hlt : l ≤ t + 1) :
    (boundedPeriodFreeSet α n l t)ᶜ.ncard ≤ (n - t) * (2 ^ l - 1) * 2 ^ (n - t) := by
  classical
  let S (i p : ℕ) : Finset (Fin n → α) :=
    Finset.univ.filter fun x ↦ (((List.ofFn x).drop i).take (t + 1)).HasBoundedPeriod p
  let Cfin : Finset (Fin n → α) := Finset.univ.filter fun x ↦ x ∉ boundedPeriodFreeSet α n l t
  have hcoe : (Cfin : Set (Fin n → α)) = (boundedPeriodFreeSet α n l t)ᶜ := by
    ext x; simp [Cfin]
  have hcov : Cfin ⊆ (Finset.range (n - t)).biUnion fun i ↦ (Finset.Icc 1 l).biUnion fun p ↦
      S i p := by
    intro x hx
    have hnot : ¬ (List.ofFn x).IsBoundedPeriodFree l t := by
      simpa [Cfin, mem_boundedPeriodFreeSet_iff] using (Finset.mem_filter.mp hx).2
    rw [List.isBoundedPeriodFree_iff] at hnot; push Not at hnot
    rcases hnot with ⟨u, ⟨s, r, hsr⟩, p, hp1, hpl, hup, _⟩
    have hv : (((List.ofFn x).drop s.length).take (t + 1)).HasBoundedPeriod p := by
      rw [show (List.ofFn x).drop s.length = u ++ r by
          rw [← hsr, List.append_assoc, List.drop_left],
        List.take_append_of_le_length (by omega)]; exact hup.take (hpl.trans hlt)
    have := congrArg List.length hsr; simp only [List.length_append, List.length_ofFn] at this
    exact Finset.mem_biUnion.mpr ⟨s.length, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp1, hpl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
  rw [← hcoe, Set.ncard_coe_finset]
  calc Cfin.card
      ≤ ((Finset.range (n - t)).biUnion fun i ↦ (Finset.Icc 1 l).biUnion fun p ↦ S i p).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i ∈ Finset.range (n - t), ∑ p ∈ Finset.Icc 1 l, (S i p).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)
    _ ≤ ∑ _i ∈ Finset.range (n - t), ∑ p ∈ Finset.Icc 1 l, 2 ^ (p - 1) * 2 ^ (n - t) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun p hp ↦ badWindow_card_le hα
          (Finset.mem_range.mp hi) (Finset.mem_Icc.mp hp).1 ((Finset.mem_Icc.mp hp).2.trans hlt)
    _ = (n - t) * (2 ^ l - 1) * 2 ^ (n - t) := by
        rw [← Finset.sum_mul, sum_Icc_two_pow_sub_one, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_assoc]

/-- **Chee–Gabrys–Kiah–Yaakobi density bound**: over any binary alphabet (`|α| = 2`), whenever
`Nat.clog 2 n + l + 1 ≤ t`, at least `2 ^ (n - 1)` words of length `n` belong to
`boundedPeriodFreeSet α n l t`. -/
theorem ncard_boundedPeriodFreeSet_ge {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {n l t : ℕ} (ht : Nat.clog 2 n + l + 1 ≤ t) :
    2 ^ (n - 1) ≤ (boundedPeriodFreeSet α n l t).ncard := by
  have hsum : (boundedPeriodFreeSet α n l t).ncard + (boundedPeriodFreeSet α n l t)ᶜ.ncard =
      2 ^ n := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hα]
  rcases le_or_gt n t with hnt | htn
  · have hcompl : (boundedPeriodFreeSet α n l t)ᶜ = ∅ := by
      ext x; simp only [Set.mem_compl_iff, mem_boundedPeriodFreeSet_iff, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact List.isBoundedPeriodFree_of_length_le l (by simpa using hnt)
    rw [hcompl, Set.ncard_empty, add_zero] at hsum
    exact hsum ▸ Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  · have hcompl_le : (boundedPeriodFreeSet α n l t)ᶜ.ncard ≤ 2 ^ (n - 1) := calc
      _ ≤ (n - t) * (2 ^ l - 1) * 2 ^ (n - t) :=
        ncard_boundedPeriodFreeSetCompl_le hα (by omega : l ≤ t + 1)
      _ ≤ 2 ^ Nat.clog 2 n * 2 ^ l * 2 ^ (n - t) := by
        gcongr; exacts [(Nat.sub_le n t).trans (Nat.le_pow_clog (by decide) n), Nat.sub_le _ 1]
      _ = 2 ^ (Nat.clog 2 n + l + (n - t)) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      rw [← Nat.two_mul, ← pow_succ', show n - 1 + 1 = n by omega]
    omega

end Set

namespace List

/-- Concrete positive and negative `Bool` witnesses for `List.IsBoundedPeriodFree`:
`[false, true, true, false]` is `(2, 2)`-bounded-period-free, whereas `[false, true, false, true]`
is not. -/
theorem isBoundedPeriodFree_bool_witness :
    IsBoundedPeriodFree 2 2 [false, true, true, false] ∧
      ¬ IsBoundedPeriodFree 2 2 [false, true, false, true] := by
  rw [isBoundedPeriodFree_iff, isBoundedPeriodFree_iff]
  refine ⟨fun u hu p hp1 hp2 hup ↦ ?_, fun h ↦ ?_⟩
  · rcases hu with ⟨s, t, hst⟩; by_contra! hgt
    have := congrArg length hst; simp only [length_append, length_cons, length_nil] at this
    have htake : u = ([false, true, true, false].drop s.length).take u.length := by
      rw [← hst, append_assoc, drop_left, take_left]
    rcases (show s.length = 0 ∧ u.length = 3 ∨ s.length = 0 ∧ u.length = 4 ∨
        s.length = 1 ∧ u.length = 3 by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [h1, h2] at htake; rw [htake] at hup
        rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl <;> exact absurd hup (by decide)
  · have := h [false, true, false, true] (infix_refl _) 2 (by decide) (by decide) (by decide)
    simp at this

end List

namespace Set

/-- Sharpness witness for `Set.ncard_boundedPeriodFreeSet_ge`: at `n = 2`, `l = 1`, and `t = 0`
(violating `Nat.clog 2 n + l + 1 ≤ t`), `boundedPeriodFreeSet Bool 2 1 0` is empty, so its
cardinality is strictly below `2 ^ (n - 1)`. -/
theorem ncard_boundedPeriodFreeSet_ge_sharpness :
    (boundedPeriodFreeSet Bool 2 1 0).ncard = 0 ∧
      (boundedPeriodFreeSet Bool 2 1 0).ncard < 2 ^ (2 - 1) := by
  have hemp : boundedPeriodFreeSet Bool 2 1 0 = ∅ := by
    ext x; simp only [mem_boundedPeriodFreeSet_iff, List.isBoundedPeriodFree_iff,
      Set.mem_empty_iff_false, iff_false]
    intro hx
    have hsub : [x 0] <:+: List.ofFn x := ⟨[], [x 1], by simp [List.ofFn_succ]⟩
    have hper : ([x 0] : List Bool).HasBoundedPeriod 1 :=
      List.hasBoundedPeriod_length (by simp)
    have := hx [x 0] hsub 1 le_rfl le_rfl hper
    simp at this
  simp [hemp]

end Set
