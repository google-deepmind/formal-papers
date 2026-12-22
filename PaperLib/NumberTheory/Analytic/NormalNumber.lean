module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal Numbers in Base $g$ and Concatenated Digit Expansions

This module develops positional digit expansions of natural numbers in base $g \ge 2$,
concatenations of integer digit expansions into fractional real numbers $0.a(1)a(2)\ldots$,
overlapping subword counting $A_E(\alpha, n)$, and base-$g$ normality of order $k$, simple
normality, and full normality in base $g$.

## Main declarations

- `Nat.baseDigits`, `Nat.baseDigits_def`: canonical big-endian base-$g$ digit list of a natural
  number (`[0]` for `0`, and `(Nat.digits g m).reverse` mapped to `Fin g` for `m ≠ 0`).
- `Nat.baseDigits_zero`, `Nat.baseDigits_ne_nil`, `Nat.one_le_length_baseDigits`,
  `Nat.length_baseDigits_of_ne_zero`, `Nat.length_baseDigits_eq_of_pow_le_lt`,
  `Nat.baseDigits_head_ne_zero`, `Nat.ofDigits_baseDigits`, `Nat.baseDigits_injective`:
  structural, length, leading-digit, evaluation, and injectivity properties of `Nat.baseDigits`.
- `Nat.concatBlockStart`, `Nat.concatBlockIndex`, `Nat.concatSeqDigits`, `Real.concatSeq`:
  block starting offsets, block lookup, concatenated digit stream, and real number
  $0.a(1)a(2)\ldots$ formed by concatenating base-$g$ expansions of $a(1), a(2), \dots$.
- `Real.digits_concatSeq`: identification of `Real.digits (Real.concatSeq g a) g` with
  `Nat.concatSeqDigits g a` whenever `concatSeqDigits g a` is not eventually `⟨g - 1, _⟩`.
- `List.overlapCount`, `Real.blockCount`: overlapping occurrences of a block $E$ inside a finite
  list and within the first $n$ base-$g$ fractional digits of $\alpha \in \mathbb{R}$.
- `Real.IsNormalOfOrder`, `Real.IsSimplyNormalBase`, `Real.IsNormalBase`: asymptotic digit-block
  frequency definitions for normality of order $k$, simple normality, and normality in base $g$.

## References

* John M. Campbell, *The prime-counting Copeland-Erdős constant*, arXiv:2309.13520 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Nat

/-! ### 1. Big-Endian Base-$g$ Digit Lists -/

/-- Canonical big-endian base-`g` digit list of a natural number `m`: `[0]` when `m = 0`, and
`(Nat.digits g m).reverse` coerced into `Fin g` when `m ≠ 0`. -/
def baseDigits (g m : ℕ) [NeZero g] : List (Fin g) :=
  if m = 0 then [0]
  else (Nat.digits g m).reverse.map (fun d ↦ ⟨d % g, Nat.mod_lt d (NeZero.pos g)⟩)

/-- Definitional equation for `Nat.baseDigits`. -/
lemma baseDigits_def (g m : ℕ) [NeZero g] :
    baseDigits g m =
      if m = 0 then [0]
      else (Nat.digits g m).reverse.map (fun d ↦ ⟨d % g, Nat.mod_lt d (NeZero.pos g)⟩) :=
  rfl

/-- The base-`g` digit expansion of `0` is `[0]`. -/
@[simp]
theorem baseDigits_zero (g : ℕ) [NeZero g] : baseDigits g 0 = [0] := by
  simp [baseDigits_def]

/-- The base-`g` digit expansion of any natural number is nonempty. -/
@[simp]
theorem baseDigits_ne_nil (g m : ℕ) [NeZero g] : baseDigits g m ≠ [] := by
  rw [baseDigits_def]
  split_ifs with hm
  · simp
  · simp [Nat.digits_ne_nil_iff_ne_zero.mpr hm]

/-- Every natural number has at least one base-`g` digit. -/
theorem one_le_length_baseDigits (g m : ℕ) [NeZero g] : 1 ≤ (baseDigits g m).length :=
  List.length_pos_of_ne_nil (baseDigits_ne_nil g m)

/-- For nonzero `m`, `baseDigits g m` has the same length as `Nat.digits g m`. -/
theorem length_baseDigits_of_ne_zero {g m : ℕ} [NeZero g] (hm : m ≠ 0) :
    (baseDigits g m).length = (Nat.digits g m).length := by
  simp [baseDigits_def, hm]

/-- Any integer `m` with `g ^ (L - 1) ≤ m < g ^ L` (`L ≥ 1`, `g ≥ 2`) has exact digit length `L`. -/
theorem length_baseDigits_eq_of_pow_le_lt {g L m : ℕ} [NeZero g] (hg : 2 ≤ g) (hL : 1 ≤ L)
    (hlo : g ^ (L - 1) ≤ m) (hhi : m < g ^ L) :
    (baseDigits g m).length = L := by
  have hm : m ≠ 0 := by
    have hpow : 0 < g ^ (L - 1) := pow_pos (by omega) _
    omega
  rw [length_baseDigits_of_ne_zero hm]
  have hle : (Nat.digits g m).length ≤ L :=
    (Nat.digits_length_le_iff (by omega) m).mpr hhi
  have hge : L ≤ (Nat.digits g m).length := by
    by_contra hlt
    push Not at hlt
    have hlt' : (Nat.digits g m).length ≤ L - 1 := by omega
    have hbound : m < g ^ (L - 1) := (Nat.digits_length_le_iff (by omega) m).mp hlt'
    omega
  exact le_antisymm hle hge

/-- For `g ≥ 2` and `m ≠ 0`, the leading digit of `baseDigits g m` is nonzero. -/
theorem baseDigits_head_ne_zero {g m : ℕ} [NeZero g] (hg : 2 ≤ g) (hm : m ≠ 0)
    (h : baseDigits g m ≠ []) :
    (baseDigits g m).head h ≠ 0 := by
  have hdigits_ne : Nat.digits g m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hgetLast_ne : (Nat.digits g m).getLast hdigits_ne ≠ 0 :=
    Nat.getLast_digit_ne_zero g hm
  have hgetLast_lt : (Nat.digits g m).getLast hdigits_ne < g :=
    Nat.digits_lt_base (by omega) (List.getLast_mem hdigits_ne)
  intro heq
  have hhead : (baseDigits g m).head h =
      ⟨(Nat.digits g m).getLast hdigits_ne % g, Nat.mod_lt _ (NeZero.pos g)⟩ := by
    simp [baseDigits_def, hm, List.head_reverse]
  have hval : ((Nat.digits g m).getLast hdigits_ne) % g = 0 := by
    have h1 := congrArg Fin.val (hhead.symm.trans heq)
    simpa using h1
  rw [Nat.mod_eq_of_lt hgetLast_lt] at hval
  exact hgetLast_ne hval

/-- Reversing `baseDigits g m` and evaluating with `Nat.ofDigits` recovers `m`. -/
theorem ofDigits_baseDigits {g m : ℕ} [NeZero g] (hg : 2 ≤ g) :
    Nat.ofDigits g ((baseDigits g m).reverse.map Fin.val) = m := by
  by_cases hm : m = 0
  · subst hm
    simp [baseDigits_def]
  · have hmap : (baseDigits g m).reverse.map Fin.val = Nat.digits g m := by
      simp only [baseDigits_def, hm, ↓reduceIte, List.map_reverse, List.reverse_reverse,
        List.map_map]
      rw [List.ext_getElem_iff]
      simp only [List.length_map, true_and]
      intro i hi1 hi2
      simp only [List.getElem_map, Function.comp_apply]
      exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by omega) (List.getElem_mem hi2))
    rw [hmap]
    exact Nat.ofDigits_digits g m

/-- `Nat.baseDigits g` is injective for every base `g ≥ 2`. -/
theorem baseDigits_injective {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    Function.Injective (baseDigits g) := by
  intro m₁ m₂ h
  have h1 := ofDigits_baseDigits (m := m₁) hg
  have h2 := ofDigits_baseDigits (m := m₂) hg
  rw [h] at h1
  exact h1.symm.trans h2

/-! ### 2. Concatenation of Integer Digit Expansions -/

/-- Starting digit offset of the `n`-th block `baseDigits g (a n)` in the concatenation
`0.a(1)a(2)...` (indexed from `n = 1`). -/
def concatBlockStart (g : ℕ) [NeZero g] (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 n, (baseDigits g (a i)).length

/-- Definitional equation for `Nat.concatBlockStart`. -/
lemma concatBlockStart_def (g : ℕ) [NeZero g] (a : ℕ → ℕ) (n : ℕ) :
    concatBlockStart g a n = ∑ i ∈ Finset.Ico 1 n, (baseDigits g (a i)).length :=
  rfl

@[simp]
theorem concatBlockStart_zero (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    concatBlockStart g a 0 = 0 := by
  simp [concatBlockStart_def]

@[simp]
theorem concatBlockStart_one (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    concatBlockStart g a 1 = 0 := by
  simp [concatBlockStart_def]

/-- Recurrence advancing `concatBlockStart` from `n` to `n + 1` for `n ≥ 1`. -/
theorem concatBlockStart_succ (g : ℕ) [NeZero g] (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    concatBlockStart g a (n + 1) = concatBlockStart g a n + (baseDigits g (a n)).length := by
  simp [concatBlockStart_def, Finset.sum_Ico_succ_top hn]

/-- For `n ≥ 1`, `concatBlockStart g a n < concatBlockStart g a (n + 1)`. -/
theorem concatBlockStart_lt_succ (g : ℕ) [NeZero g] (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    concatBlockStart g a n < concatBlockStart g a (n + 1) := by
  rw [concatBlockStart_succ g a hn]
  have hpos := one_le_length_baseDigits g (a n)
  omega

/-- The shifted block-start sequence `n ↦ concatBlockStart g a (n + 1)` is strictly increasing. -/
theorem concatBlockStart_strictMono (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    StrictMono (fun n ↦ concatBlockStart g a (n + 1)) :=
  strictMono_nat_of_lt_succ fun n ↦ concatBlockStart_lt_succ g a (by omega)

/-- Every index `n ≥ 1` satisfies `n - 1 ≤ concatBlockStart g a n`. -/
theorem sub_one_le_concatBlockStart (g : ℕ) [NeZero g] (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ concatBlockStart g a n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [concatBlockStart_succ g a hk]
    have hpos := one_le_length_baseDigits g (a k)
    omega

/-- `concatBlockStart g a` tends to infinity as `n → ∞`. -/
theorem tendsto_concatBlockStart (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    Tendsto (concatBlockStart g a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b + 1, fun n hn ↦ ?_⟩
  have h := sub_one_le_concatBlockStart g a (by omega : 1 ≤ n)
  omega

/-- Every digit position `k : ℕ` falls into a unique block
`[concatBlockStart n, concatBlockStart (n + 1))` with `1 ≤ n`. -/
theorem exists_mem_Ico_concatBlockStart (g : ℕ) [NeZero g] (a : ℕ → ℕ) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ concatBlockStart g a n ≤ k ∧ k < concatBlockStart g a (n + 1) := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ k < concatBlockStart g a (n + 1) := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_concatBlockStart g a) (k + 1)
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have h1 := hN (max 1 N) (le_max_right _ _)
    have h2 := concatBlockStart_lt_succ g a (le_max_left 1 N)
    omega
  classical
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ k < concatBlockStart g a (m + 1) := Nat.find_spec hex
  refine ⟨m, hm.1, ?_, hm.2⟩
  by_cases hm1 : m = 1
  · rw [hm1]
    simp
  · have hm_gt : 1 < m := by omega
    have hmin : ¬ (1 ≤ m - 1 ∧ k < concatBlockStart g a (m - 1 + 1)) :=
      Nat.find_min hex (by omega)
    rw [Nat.sub_add_cancel hm.1] at hmin
    omega

/-- Unique block index `n ≥ 1` whose base-`g` digit block contains digit position `k`. -/
noncomputable def concatBlockIndex (g : ℕ) [NeZero g] (a : ℕ → ℕ) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_mem_Ico_concatBlockStart g a k)

/-- Specification of `Nat.concatBlockIndex`. -/
theorem concatBlockIndex_spec (g : ℕ) [NeZero g] (a : ℕ → ℕ) (k : ℕ) :
    1 ≤ concatBlockIndex g a k ∧
      concatBlockStart g a (concatBlockIndex g a k) ≤ k ∧
      k < concatBlockStart g a (concatBlockIndex g a k + 1) := by
  classical
  exact Nat.find_spec (exists_mem_Ico_concatBlockStart g a k)

/-- Uniqueness of the block index containing digit position `k`. -/
theorem concatBlockIndex_eq_of_mem_Ico (g : ℕ) [NeZero g] (a : ℕ → ℕ) {n k : ℕ}
    (hn : 1 ≤ n) (hlo : concatBlockStart g a n ≤ k) (hhi : k < concatBlockStart g a (n + 1)) :
    concatBlockIndex g a k = n := by
  obtain ⟨hm1, hmlo, hmhi⟩ := concatBlockIndex_spec g a k
  have hmono := (concatBlockStart_strictMono g a).monotone
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : concatBlockStart g a (concatBlockIndex g a k + 1) ≤
        concatBlockStart g a (n - 1 + 1) :=
      hmono (by omega)
    rw [Nat.sub_add_cancel hn] at hle
    omega
  · have hle : concatBlockStart g a (n + 1) ≤
        concatBlockStart g a (concatBlockIndex g a k - 1 + 1) :=
      hmono (by omega)
    rw [Nat.sub_add_cancel hm1] at hle
    omega

/-- Infinite base-`g` digit stream formed by concatenating `baseDigits g (a n)` for `n ≥ 1`. -/
noncomputable def concatSeqDigits (g : ℕ) [NeZero g] (a : ℕ → ℕ) (k : ℕ) : Fin g :=
  let n := concatBlockIndex g a k
  (baseDigits g (a n)).getD (k - concatBlockStart g a n) 0

/-- Evaluating `concatSeqDigits` at offset `j` inside block `n ≥ 1` returns
`(baseDigits g (a n))[j]`. -/
theorem concatSeqDigits_concatBlockStart_add (g : ℕ) [NeZero g] (a : ℕ → ℕ) {n j : ℕ}
    (hn : 1 ≤ n) (hj : j < (baseDigits g (a n)).length) :
    concatSeqDigits g a (concatBlockStart g a n + j) = (baseDigits g (a n))[j] := by
  have hhi : concatBlockStart g a n + j < concatBlockStart g a (n + 1) := by
    rw [concatBlockStart_succ g a hn]
    omega
  have hidx : concatBlockIndex g a (concatBlockStart g a n + j) = n :=
    concatBlockIndex_eq_of_mem_Ico g a hn (Nat.le_add_right _ _) hhi
  simp only [concatSeqDigits, hidx, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- If infinitely many blocks `baseDigits g (a n)` contain a digit with `.val < g - 1`, then
`concatSeqDigits g a` is not eventually constant equal to the maximal digit `g - 1`. -/
theorem not_eventually_last_concatSeqDigits {g : ℕ} [NeZero g] {a : ℕ → ℕ}
    (hfreq : ∃ᶠ n in atTop, ∃ d ∈ baseDigits g (a n), d.val < g - 1) :
    ¬ (∀ᶠ k in atTop, (concatSeqDigits g a k).val = g - 1) := by
  intro hev
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  rw [frequently_atTop] at hfreq
  obtain ⟨n, hnK, d, hd_mem, hd_lt⟩ := hfreq (max 1 (K + 1))
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnK
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd_mem
  have hpos : K ≤ concatBlockStart g a n + j := by
    have h1 := sub_one_le_concatBlockStart g a hn1
    have h2 : K + 1 ≤ n := le_trans (le_max_right _ _) hnK
    omega
  have heq := hK (concatBlockStart g a n + j) hpos
  rw [concatSeqDigits_concatBlockStart_add g a hn1 hj] at heq
  omega

/-- Any sequence `a : ℕ → ℕ` tending to infinity with unit-step growth `a (n + 1) ≤ a n + 1`
eventually hits multiples of `g`, so infinitely many blocks have a digit `< g - 1`. -/
theorem frequently_exists_digit_lt_sub_one_of_tendsto_of_succ_le {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hstep : ∀ᶠ n in atTop, a (n + 1) ≤ a n + 1) :
    ∃ᶠ n in atTop, ∃ d ∈ baseDigits g (a n), d.val < g - 1 := by
  rw [frequently_atTop]
  intro N
  rw [eventually_atTop] at hstep
  obtain ⟨N₁, hN₁⟩ := hstep
  let M := max N (max 1 N₁)
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atTop.mp ha (g * (a M + 1))
  let m := max M n₀
  have hmM : M ≤ m := le_max_left _ _
  have htarget_ge : a M ≤ g * (a M + 1) := by nlinarith
  have htarget_le : g * (a M + 1) ≤ a m := hn₀ m (le_max_right _ _)
  have hex : ∃ r : ℕ, M ≤ r ∧ r ≤ m ∧ a r = g * (a M + 1) := by
    have hreach : ∀ d : ℕ, ∀ s : ℕ, M ≤ s → s ≤ m → a M ≤ g * (a M + 1) →
        g * (a M + 1) ≤ a s → s - M ≤ d → ∃ r : ℕ, M ≤ r ∧ r ≤ s ∧ a r = g * (a M + 1) := by
      intro d
      induction d with
      | zero =>
        intro s hsM hsm hlo hhi hdiff
        have hseq : s = M := by omega
        subst hseq
        exact ⟨M, hsM, le_rfl, le_antisymm hlo hhi⟩
      | succ d ih =>
        intro s hsM hsm hlo hhi hdiff
        by_cases hseq : s = M
        · subst hseq
          exact ⟨M, hsM, le_rfl, le_antisymm hlo hhi⟩
        · have hs_gt : M < s := by omega
          have hs1 : N₁ ≤ s - 1 := by
            have : N₁ ≤ M := le_trans (le_max_right 1 N₁) (le_max_right N _)
            omega
          have hst := hN₁ (s - 1) hs1
          rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hst
          by_cases hle' : g * (a M + 1) ≤ a (s - 1)
          · obtain ⟨r, hrM, hrs, hra⟩ := ih (s - 1) (by omega) (by omega) hlo hle' (by omega)
            exact ⟨r, hrM, by omega, hra⟩
          · push Not at hle'
            exact ⟨s, hsM, le_rfl, by omega⟩
    exact hreach (m - M) m hmM le_rfl htarget_ge htarget_le le_rfl
  obtain ⟨r, hrM, _, hra⟩ := hex
  have hrN : N ≤ r := le_trans (le_max_left _ _) hrM
  refine ⟨r, hrN, 0, ?_, ?_⟩
  · have hpos : a r ≠ 0 := by
      rw [hra]
      positivity
    have h0mem : 0 ∈ Nat.digits g (a r) := by
      rw [hra, Nat.digits_base_mul (by omega) (by positivity)]
      simp
    simp only [baseDigits_def, hpos, ↓reduceIte, List.mem_map, List.mem_reverse]
    refine ⟨0, h0mem, ?_⟩
    ext
    simp
  · simp only [Fin.val_zero]
    omega

end Nat

namespace Real

/-- The real number `0.a(1)a(2)...` obtained by concatenating the base-`g` digit expansions of
`a 1, a 2, ...`. -/
noncomputable def concatSeq (g : ℕ) [NeZero g] (a : ℕ → ℕ) : ℝ :=
  Real.ofDigits (Nat.concatSeqDigits g a)

/-- Definitional equation for `Real.concatSeq`. -/
lemma concatSeq_def (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    concatSeq g a = Real.ofDigits (Nat.concatSeqDigits g a) :=
  rfl

/-- `Real.concatSeq g a` lies in `[0, 1]`. -/
theorem concatSeq_mem_Icc (g : ℕ) [NeZero g] (a : ℕ → ℕ) :
    concatSeq g a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

/-- If `d : ℕ → Fin b` (`1 < b`) is not eventually equal to the maximal digit `b - 1`, then
`Real.digits (Real.ofDigits d) b = d`. -/
theorem digits_ofDigits_of_not_eventually_last {b : ℕ} [NeZero b] (hb : 1 < b)
    {d : ℕ → Fin b} (hd : ¬ (∀ᶠ k in atTop, (d k).val = b - 1)) :
    Real.digits (Real.ofDigits d) b = d := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hex_lt : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ (d m).val < b - 1 := by
    intro n
    by_contra hall
    push Not at hall
    apply hd
    rw [eventually_atTop]
    refine ⟨n, fun m hm ↦ ?_⟩
    have hge := hall m hm
    have hlt := (d m).isLt
    omega
  have hlt_one : Real.ofDigits d < 1 := by
    obtain ⟨m, hm⟩ := hex_lt 0
    have hsplit := Real.ofDigits_eq_sum_add_ofDigits d (m + 1)
    have hsum_le : ∑ i ∈ Finset.range m, Real.ofDigitsTerm d i ≤ 1 - ((b : ℝ) ^ m)⁻¹ := by
      clear hm hsplit
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hterm : Real.ofDigitsTerm d k ≤
            ((b : ℝ) ^ k)⁻¹ - ((b : ℝ) ^ (k + 1))⁻¹ := by
          calc
            Real.ofDigitsTerm d k ≤ (b - 1) * ((b : ℝ) ^ (k + 1))⁻¹ := Real.ofDigitsTerm_le
            _ = ((b : ℝ) ^ k)⁻¹ - ((b : ℝ) ^ (k + 1))⁻¹ := by
              rw [pow_succ']
              have hb0 : (b : ℝ) ≠ 0 := by positivity
              have hbk : (b : ℝ) ^ k ≠ 0 := by positivity
              field_simp
        linarith
    have hterm_lt : Real.ofDigitsTerm d m < ((b : ℝ) ^ m)⁻¹ - ((b : ℝ) ^ (m + 1))⁻¹ := by
      simp only [Real.ofDigitsTerm]
      have hdm : ((d m).val : ℝ) ≤ (b : ℝ) - 2 := by
        have h1 : ((d m).val : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show (d m).val ≤ b - 2 by omega)
        have h2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := Nat.cast_sub (by omega)
        linarith
      have hinv_pos : 0 < ((b : ℝ) ^ (m + 1))⁻¹ := by positivity
      calc
        ((d m).val : ℝ) * ((b : ℝ) ^ (m + 1))⁻¹
            ≤ ((b : ℝ) - 2) * ((b : ℝ) ^ (m + 1))⁻¹ := by gcongr
        _ < ((b : ℝ) - 1) * ((b : ℝ) ^ (m + 1))⁻¹ := by nlinarith
        _ = ((b : ℝ) ^ m)⁻¹ - ((b : ℝ) ^ (m + 1))⁻¹ := by
          rw [pow_succ']
          have hb0 : (b : ℝ) ≠ 0 := by positivity
          have hbm : (b : ℝ) ^ m ≠ 0 := by positivity
          field_simp
    have htail_le : ((b : ℝ) ^ (m + 1))⁻¹ * Real.ofDigits (fun i ↦ d (i + (m + 1))) ≤
        ((b : ℝ) ^ (m + 1))⁻¹ :=
      mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
    rw [Finset.sum_range_succ] at hsplit
    linarith
  have hmem : Real.ofDigits d ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.ofDigits_nonneg d, hlt_one⟩
  have hsum_eq : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Real.digits (Real.ofDigits d) b) i =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
    intro n
    obtain ⟨m, hnm, hm⟩ := hex_lt n
    have hlo : ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i ≤ Real.ofDigits d := by
      rw [Real.ofDigits_eq_sum_add_ofDigits d n]
      have : 0 ≤ ((b : ℝ) ^ n)⁻¹ * Real.ofDigits (fun i ↦ d (i + n)) :=
        mul_nonneg (by positivity) (Real.ofDigits_nonneg _)
      linarith
    have hhi : Real.ofDigits d <
        (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) + ((b : ℝ) ^ n)⁻¹ := by
      have hsplit := Real.ofDigits_eq_sum_add_ofDigits d (m + 1)
      have hprefix : ∑ i ∈ Finset.range (m + 1), Real.ofDigitsTerm d i =
          (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) +
            (∑ i ∈ Finset.Ico n m, Real.ofDigitsTerm d i) +
            Real.ofDigitsTerm d m := by
        rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hnm]
      have hico_le : ∑ i ∈ Finset.Ico n m, Real.ofDigitsTerm d i ≤
          ((b : ℝ) ^ n)⁻¹ - ((b : ℝ) ^ m)⁻¹ := by
        have hstep : ∀ r : ℕ, ∑ i ∈ Finset.Ico n (n + r), Real.ofDigitsTerm d i ≤
            ((b : ℝ) ^ n)⁻¹ - ((b : ℝ) ^ (n + r))⁻¹ := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
            have hterm : Real.ofDigitsTerm d (n + r) ≤
                ((b : ℝ) ^ (n + r))⁻¹ - ((b : ℝ) ^ (n + r + 1))⁻¹ := by
              calc
                Real.ofDigitsTerm d (n + r)
                    ≤ (b - 1) * ((b : ℝ) ^ (n + r + 1))⁻¹ := Real.ofDigitsTerm_le
                _ = ((b : ℝ) ^ (n + r))⁻¹ - ((b : ℝ) ^ (n + r + 1))⁻¹ := by
                  rw [pow_succ']
                  have hb0 : (b : ℝ) ≠ 0 := by positivity
                  have hbnr : (b : ℝ) ^ (n + r) ≠ 0 := by positivity
                  field_simp
            linarith
        have hsub := hstep (m - n)
        rwa [Nat.add_sub_cancel' hnm] at hsub
      have hterm_lt : Real.ofDigitsTerm d m < ((b : ℝ) ^ m)⁻¹ - ((b : ℝ) ^ (m + 1))⁻¹ := by
        simp only [Real.ofDigitsTerm]
        have hdm : ((d m).val : ℝ) ≤ (b : ℝ) - 2 := by
          have h1 : ((d m).val : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show (d m).val ≤ b - 2 by omega)
          have h2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := Nat.cast_sub (by omega)
          linarith
        have hinv_pos : 0 < ((b : ℝ) ^ (m + 1))⁻¹ := by positivity
        calc
          ((d m).val : ℝ) * ((b : ℝ) ^ (m + 1))⁻¹
              ≤ ((b : ℝ) - 2) * ((b : ℝ) ^ (m + 1))⁻¹ := by gcongr
          _ < ((b : ℝ) - 1) * ((b : ℝ) ^ (m + 1))⁻¹ := by nlinarith
          _ = ((b : ℝ) ^ m)⁻¹ - ((b : ℝ) ^ (m + 1))⁻¹ := by
            rw [pow_succ']
            have hb0 : (b : ℝ) ≠ 0 := by positivity
            have hbm : (b : ℝ) ^ m ≠ 0 := by positivity
            field_simp
      have htail_le : ((b : ℝ) ^ (m + 1))⁻¹ * Real.ofDigits (fun i ↦ d (i + (m + 1))) ≤
          ((b : ℝ) ^ (m + 1))⁻¹ :=
        mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
      linarith
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    have hdig_sum := Real.ofDigits_digits_sum_eq (b := b) hmem n
    have hpow_mul :
        (b : ℝ) ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i =
          ((∑ i ∈ Finset.range n, (d i).val * b ^ (n - 1 - i) : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i < n := Finset.mem_range.mp hi
      simp only [Real.ofDigitsTerm, Nat.cast_mul, Nat.cast_pow]
      have hn_eq : n = (n - 1 - i) + (i + 1) := by omega
      conv_lhs => rw [hn_eq, pow_add, mul_assoc, mul_left_comm ((b : ℝ) ^ (i + 1)),
        mul_inv_cancel₀ (by positivity), mul_one]
      ring
    have hnat_eq :
        b ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Real.digits (Real.ofDigits d) b) i =
          ∑ i ∈ Finset.range n, (d i).val * b ^ (n - 1 - i) := by
      have hreal_lo :
          ((∑ i ∈ Finset.range n, (d i).val * b ^ (n - 1 - i) : ℕ) : ℝ) ≤
            (b : ℝ) ^ n * Real.ofDigits d := by
        rw [← hpow_mul]
        exact mul_le_mul_of_nonneg_left hlo hbn_pos.le
      have hreal_hi :
          (b : ℝ) ^ n * Real.ofDigits d <
            ((∑ i ∈ Finset.range n, (d i).val * b ^ (n - 1 - i) : ℕ) : ℝ) + 1 := by
        rw [← hpow_mul]
        calc
          (b : ℝ) ^ n * Real.ofDigits d
              < (b : ℝ) ^ n * ((∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) + ((b : ℝ) ^ n)⁻¹) :=
            mul_lt_mul_of_pos_left hhi hbn_pos
          _ = (b : ℝ) ^ n * (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) + 1 := by
            rw [mul_add, mul_inv_cancel₀ hbn_pos.ne']
      rw [hdig_sum]
      exact_mod_cast (Nat.floor_eq_iff (mul_nonneg hbn_pos.le (Real.ofDigits_nonneg d))).mpr
        ⟨hreal_lo, hreal_hi⟩
    have hcast :
        (b : ℝ) ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Real.digits (Real.ofDigits d) b) i =
          (b : ℝ) ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
      rw [hpow_mul]
      exact_mod_cast hnat_eq
    exact mul_left_cancel₀ hbn_pos.ne' hcast
  ext k
  have h1 := hsum_eq (k + 1)
  have h2 := hsum_eq k
  rw [Finset.sum_range_succ, h2] at h1
  rw [Finset.sum_range_succ] at h1
  have hterm_eq :
      Real.ofDigitsTerm (Real.digits (Real.ofDigits d) b) k = Real.ofDigitsTerm d k := by
    linarith
  simp only [Real.ofDigitsTerm] at hterm_eq
  have hinv_ne : ((b : ℝ) ^ (k + 1))⁻¹ ≠ 0 := by positivity
  have hval_eq : ((Real.digits (Real.ofDigits d) b k).val : ℝ) = ((d k).val : ℝ) :=
    mul_right_cancel₀ hinv_ne hterm_eq
  exact_mod_cast hval_eq

/-- Under the non-terminating digit condition, the base-`g` fractional digits of
`Real.concatSeq g a` agree identically with `Nat.concatSeqDigits g a`. -/
theorem digits_concatSeq {g : ℕ} [NeZero g] (hg : 2 ≤ g) {a : ℕ → ℕ}
    (hfreq : ∃ᶠ n in atTop, ∃ d ∈ Nat.baseDigits g (a n), d.val < g - 1) :
    Real.digits (concatSeq g a) g = Nat.concatSeqDigits g a :=
  digits_ofDigits_of_not_eventually_last (by omega)
    (Nat.not_eventually_last_concatSeqDigits hfreq)

end Real

namespace List

/-! ### 3. Overlapping Subword Counts -/

/-- Number of occurrences (with overlaps allowed) of pattern `E` as a contiguous sublist of `w`. -/
def overlapCount {α : Type*} [DecidableEq α] (E w : List α) : ℕ :=
  if E.length ≤ w.length then
    ((Finset.range (w.length + 1 - E.length)).filter fun i ↦
      (w.drop i).take E.length = E).card
  else 0

/-- Definitional equation for `List.overlapCount`. -/
lemma overlapCount_def {α : Type*} [DecidableEq α] (E w : List α) :
    overlapCount E w =
      if E.length ≤ w.length then
        ((Finset.range (w.length + 1 - E.length)).filter fun i ↦
          (w.drop i).take E.length = E).card
      else 0 :=
  rfl

/-- If `w.length < E.length`, `overlapCount E w = 0`. -/
theorem overlapCount_eq_zero_of_lt {α : Type*} [DecidableEq α] {E w : List α}
    (h : w.length < E.length) :
    overlapCount E w = 0 := by
  simp [overlapCount_def, Nat.not_le.mpr h]

/-- Trivial upper bound `overlapCount E w ≤ w.length + 1 - E.length`. -/
theorem overlapCount_le_sub {α : Type*} [DecidableEq α] (E w : List α) :
    overlapCount E w ≤ w.length + 1 - E.length := by
  rw [overlapCount_def]
  split_ifs with h
  · exact le_trans (Finset.card_filter_le _ _) (by simp)
  · omega

/-- Trivial upper bound `overlapCount E w ≤ w.length` whenever `1 ≤ E.length`. -/
theorem overlapCount_le_length {α : Type*} [DecidableEq α] {E w : List α} (hE : 1 ≤ E.length) :
    overlapCount E w ≤ w.length := by
  have h := overlapCount_le_sub E w
  omega

/-- Lower bound for `overlapCount` under list concatenation: every occurrence strictly inside `w₁`
and every occurrence strictly inside `w₂` persists in `w₁ ++ w₂`. -/
theorem le_overlapCount_append {α : Type*} [DecidableEq α] {E : List α} (hE : 1 ≤ E.length)
    (w₁ w₂ : List α) :
    overlapCount E w₁ + overlapCount E w₂ ≤ overlapCount E (w₁ ++ w₂) := by
  rw [overlapCount_def E w₁, overlapCount_def E w₂, overlapCount_def E (w₁ ++ w₂)]
  by_cases h1 : E.length ≤ w₁.length <;> by_cases h2 : E.length ≤ w₂.length
  · have h12 : E.length ≤ (w₁ ++ w₂).length := by simp; omega
    simp only [h1, h2, h12, ↓reduceIte]
    let S₁ : Finset ℕ := (Finset.range (w₁.length + 1 - E.length)).filter fun i ↦
      (w₁.drop i).take E.length = E
    let S₂ : Finset ℕ := ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
      (w₂.drop i).take E.length = E).map ⟨(w₁.length + ·), add_right_injective _⟩
    let S : Finset ℕ := (Finset.range ((w₁ ++ w₂).length + 1 - E.length)).filter fun i ↦
      ((w₁ ++ w₂).drop i).take E.length = E
    have hdisj : _root_.Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hx1' : x < w₁.length + 1 - E.length := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
      simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
        Function.Embedding.coeFn_mk] at hx2
      obtain ⟨y, _, rfl⟩ := hx2
      omega
    have hsub1 : S₁ ⊆ S := by
      intro i hi
      simp only [S₁, Finset.mem_filter, Finset.mem_range] at hi
      simp only [S, List.length_append, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hlen : E.length ≤ (w₁.drop i).length := by
        simp only [List.length_drop]
        omega
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length hlen, hi.2]
    have hsub2 : S₂ ⊆ S := by
      intro x hx
      simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
        Function.Embedding.coeFn_mk] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [S, List.length_append, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
      exact hj.2
    have hunion : S₁ ∪ S₂ ⊆ S := Finset.union_subset hsub1 hsub2
    calc
      S₁.card + ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
          (w₂.drop i).take E.length = E).card
          = S₁.card + S₂.card := by simp [S₂]
      _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S.card := Finset.card_le_card hunion
  · have h12 : E.length ≤ (w₁ ++ w₂).length := by simp; omega
    simp only [h1, h2, h12, ↓reduceIte, add_zero]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [List.length_append, Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    have hlen : E.length ≤ (w₁.drop i).length := by
      simp only [List.length_drop]
      omega
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length hlen, hi.2]
  · have h12 : E.length ≤ (w₁ ++ w₂).length := by simp; omega
    simp only [h1, h2, h12, ↓reduceIte, zero_add]
    let S₂ := ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
      (w₂.drop i).take E.length = E).map ⟨(w₁.length + ·), add_right_injective _⟩
    have hcard : S₂.card = ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
        (w₂.drop i).take E.length = E).card := Finset.card_map _
    rw [← hcard]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
      Function.Embedding.coeFn_mk] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [List.length_append, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]
    exact hj.2
  · simp [h1, h2]

/-- Upper bound for `overlapCount` under list concatenation: at most `E.length - 1` boundary
occurrences can straddle the seam between `w₁` and `w₂`. -/
theorem overlapCount_append_le {α : Type*} [DecidableEq α] (E w₁ w₂ : List α) :
    overlapCount E (w₁ ++ w₂) ≤ overlapCount E w₁ + overlapCount E w₂ + (E.length - 1) := by
  by_cases hE0 : E.length = 0
  · obtain rfl : E = [] := List.length_eq_zero_iff.mp hE0
    simp [overlapCount_def]
    omega
  · rw [overlapCount_def E w₁, overlapCount_def E w₂, overlapCount_def E (w₁ ++ w₂)]
    by_cases h12 : E.length ≤ (w₁ ++ w₂).length
    · simp only [List.length_append] at h12 ⊢
      simp only [h12, ↓reduceIte]
      let S := (Finset.range (w₁.length + w₂.length + 1 - E.length)).filter fun i ↦
        ((w₁ ++ w₂).drop i).take E.length = E
      let S₁ := if E.length ≤ w₁.length then
        (Finset.range (w₁.length + 1 - E.length)).filter fun i ↦ (w₁.drop i).take E.length = E
      else ∅
      let S₂ := if E.length ≤ w₂.length then
        ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
          (w₂.drop i).take E.length = E).image (w₁.length + ·)
      else ∅
      let B := Finset.Ico (w₁.length + 1 - E.length) w₁.length
      have hB_card : B.card ≤ E.length - 1 := by
        simp only [B, Nat.card_Ico]
        omega
      have hsub : S ⊆ S₁ ∪ S₂ ∪ B := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_range] at hi
        simp only [Finset.mem_union]
        by_cases hi1 : i + E.length ≤ w₁.length
        · left; left
          have h1 : E.length ≤ w₁.length := by omega
          simp only [S₁, h1, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have h := hi.2
          have hlen : E.length ≤ (w₁.drop i).length := by
            simp only [List.length_drop]
            omega
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length hlen] at h
          exact h
        · by_cases hi2 : w₁.length ≤ i
          · left; right
            have h2 : E.length ≤ w₂.length := by omega
            simp only [S₂, h2, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            refine ⟨i - w₁.length, ⟨by omega, ?_⟩, Nat.add_sub_of_le hi2⟩
            have h := hi.2
            rw [List.drop_append] at h
            have hdrop : w₁.drop i = [] := List.drop_eq_nil_of_le hi2
            rw [hdrop, List.nil_append] at h
            exact h
          · right
            simp only [B, Finset.mem_Ico]
            omega
      have h1' : S₁.card =
          if E.length ≤ w₁.length then
            ((Finset.range (w₁.length + 1 - E.length)).filter fun i ↦
              (w₁.drop i).take E.length = E).card
          else 0 := by
        simp only [S₁]
        split_ifs <;> simp
      have h2' : S₂.card ≤
          if E.length ≤ w₂.length then
            ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
              (w₂.drop i).take E.length = E).card
          else 0 := by
        simp only [S₂]
        split_ifs
        · exact Finset.card_image_le
        · simp
      have hS_le : S.card ≤ S₁.card + S₂.card + B.card :=
        le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hgoal : S.card ≤
          (if E.length ≤ w₁.length then
              ((Finset.range (w₁.length + 1 - E.length)).filter fun i ↦
                (w₁.drop i).take E.length = E).card
            else 0) +
            (if E.length ≤ w₂.length then
              ((Finset.range (w₂.length + 1 - E.length)).filter fun i ↦
                (w₂.drop i).take E.length = E).card
            else 0) + (E.length - 1) := by
        omega
      exact hgoal
    · rw [List.length_append] at h12
      simp [h12]

end List

namespace Real

/-! ### 4. Base-$g$ Normality of Order $k$, Simple Normality, and Normality -/

/-- Number of overlapping occurrences `A_E(α, n)` of a digit block `E : Fin k → Fin g` within the
first `n` base-`g` fractional digits of `α`. -/
noncomputable def blockCount (g : ℕ) [NeZero g] {k : ℕ} (E : Fin k → Fin g) (α : ℝ) (n : ℕ) : ℕ :=
  if k ≤ n then
    ((Finset.range (n + 1 - k)).filter fun i ↦
      ∀ j : Fin k, Real.digits (Int.fract α) g (i + j.val) = E j).card
  else 0

/-- Definitional equation for `Real.blockCount`. -/
lemma blockCount_def (g : ℕ) [NeZero g] {k : ℕ} (E : Fin k → Fin g) (α : ℝ) (n : ℕ) :
    blockCount g E α n =
      if k ≤ n then
        ((Finset.range (n + 1 - k)).filter fun i ↦
          ∀ j : Fin k, Real.digits (Int.fract α) g (i + j.val) = E j).card
      else 0 :=
  rfl

/-- `Real.blockCount` equals `List.overlapCount` applied to `List.ofFn E` and the length-`n`
prefix list `List.ofFn (fun i : Fin n ↦ Real.digits (Int.fract α) g i.val)`. -/
theorem blockCount_eq_overlapCount_ofFn (g : ℕ) [NeZero g] {k : ℕ} (E : Fin k → Fin g)
    (α : ℝ) (n : ℕ) :
    blockCount g E α n =
      List.overlapCount (List.ofFn E)
        (List.ofFn fun i : Fin n ↦ Real.digits (Int.fract α) g i.val) := by
  rw [blockCount_def, List.overlapCount_def]
  simp only [List.length_ofFn]
  split_ifs with hkn
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hi
    rw [List.ext_getElem_iff]
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    refine ⟨fun h ↦ ⟨by omega, fun m hm1 hm2 ↦ ?_⟩, fun ⟨_, h⟩ j ↦ ?_⟩
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      exact h ⟨m, hm2⟩
    · have hj1 : j.val < min k (n - i) := by omega
      have h1 := h j.val hj1 j.isLt
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn] at h1
      exact h1
  · rfl

/-- `blockCount g E α n` is bounded above by `n + 1 - k`. -/
theorem blockCount_le_sub (g : ℕ) [NeZero g] {k : ℕ} (E : Fin k → Fin g) (α : ℝ) (n : ℕ) :
    blockCount g E α n ≤ n + 1 - k := by
  rw [blockCount_def]
  split_ifs with h
  · exact le_trans (Finset.card_filter_le _ _) (by simp)
  · omega

/-- `blockCount g E α n` is bounded above by `n` whenever `1 ≤ k`. -/
theorem blockCount_le (g : ℕ) [NeZero g] {k : ℕ} (hk : 1 ≤ k) (E : Fin k → Fin g)
    (α : ℝ) (n : ℕ) :
    blockCount g E α n ≤ n := by
  have h := blockCount_le_sub g E α n
  omega

/-- A real number `α` is **normal of order `k` in base `g`** if `2 ≤ g` and every block `E` of
length `k` appears in the base-`g` fractional digits of `α` with asymptotic frequency
`1 / g ^ k`. -/
def IsNormalOfOrder (g k : ℕ) [NeZero g] (α : ℝ) : Prop :=
  2 ≤ g ∧ ∀ E : Fin k → Fin g,
    Tendsto (fun n : ℕ ↦ (blockCount g E α n : ℝ) / (n : ℝ)) atTop (𝓝 (((g : ℝ) ^ k)⁻¹))

/-- Definitional equation for `Real.IsNormalOfOrder`. -/
lemma isNormalOfOrder_def (g k : ℕ) [NeZero g] (α : ℝ) :
    IsNormalOfOrder g k α =
      (2 ≤ g ∧ ∀ E : Fin k → Fin g,
        Tendsto (fun n : ℕ ↦ (blockCount g E α n : ℝ) / (n : ℝ)) atTop (𝓝 (((g : ℝ) ^ k)⁻¹))) :=
  rfl

/-- Unfolding characterization of `Real.IsNormalOfOrder`. -/
@[simp, grind =]
theorem isNormalOfOrder_iff {g k : ℕ} [NeZero g] {α : ℝ} :
    IsNormalOfOrder g k α ↔
      2 ≤ g ∧ ∀ E : Fin k → Fin g,
        Tendsto (fun n : ℕ ↦ (blockCount g E α n : ℝ) / (n : ℝ)) atTop (𝓝 (((g : ℝ) ^ k)⁻¹)) :=
  Iff.rfl

/-- Normality of order `k` in base `g` entails `2 ≤ g`. -/
theorem IsNormalOfOrder.two_le {g k : ℕ} [NeZero g] {α : ℝ} (h : IsNormalOfOrder g k α) :
    2 ≤ g :=
  h.1

/-- Every real number is vacuously normal of order `0` in any base `g ≥ 2`. -/
theorem isNormalOfOrder_zero (g : ℕ) [NeZero g] (hg : 2 ≤ g) (α : ℝ) :
    IsNormalOfOrder g 0 α := by
  refine ⟨hg, fun E ↦ ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      (blockCount g E α n : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hcnt : blockCount g E α n = n + 1 := by
      simp [blockCount_def]
    rw [hcnt]
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (((g : ℝ) ^ 0)⁻¹)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  exact tendsto_congr' hev |>.mpr hlim

/-- A real number `α` is **simply normal in base `g`** if it is normal of order `1` in base `g`. -/
def IsSimplyNormalBase (g : ℕ) [NeZero g] (α : ℝ) : Prop :=
  IsNormalOfOrder g 1 α

/-- Definitional equation for `Real.IsSimplyNormalBase`. -/
lemma isSimplyNormalBase_def (g : ℕ) [NeZero g] (α : ℝ) :
    IsSimplyNormalBase g α = IsNormalOfOrder g 1 α :=
  rfl

/-- Unfolding characterization of `Real.IsSimplyNormalBase`. -/
@[simp, grind =]
theorem isSimplyNormalBase_iff {g : ℕ} [NeZero g] {α : ℝ} :
    IsSimplyNormalBase g α ↔ IsNormalOfOrder g 1 α :=
  Iff.rfl

/-- A real number `α` is **normal in base `g`** if `2 ≤ g` and it is normal of order `k` in
base `g` for every positive integer `k ≥ 1`. -/
def IsNormalBase (g : ℕ) [NeZero g] (α : ℝ) : Prop :=
  2 ≤ g ∧ ∀ k : ℕ, 1 ≤ k → IsNormalOfOrder g k α

/-- Definitional equation for `Real.IsNormalBase`. -/
lemma isNormalBase_def (g : ℕ) [NeZero g] (α : ℝ) :
    IsNormalBase g α = (2 ≤ g ∧ ∀ k : ℕ, 1 ≤ k → IsNormalOfOrder g k α) :=
  rfl

/-- Unfolding characterization of `Real.IsNormalBase`. -/
@[simp, grind =]
theorem isNormalBase_iff {g : ℕ} [NeZero g] {α : ℝ} :
    IsNormalBase g α ↔ 2 ≤ g ∧ ∀ k : ℕ, 1 ≤ k → IsNormalOfOrder g k α :=
  Iff.rfl

/-- Normality in base `g` entails `2 ≤ g`. -/
theorem IsNormalBase.two_le {g : ℕ} [NeZero g] {α : ℝ} (h : IsNormalBase g α) :
    2 ≤ g :=
  h.1

/-- No real number is normal in unary base `g = 1`. -/
theorem not_isNormalBase_one (α : ℝ) : ¬ IsNormalBase 1 α :=
  fun h ↦ by have := h.1; omega

/-- Normality in base `g` is equivalent to normality of order `k` for all `k : ℕ`. -/
theorem isNormalBase_iff_forall_nat {g : ℕ} [NeZero g] {α : ℝ} :
    IsNormalBase g α ↔ ∀ k : ℕ, IsNormalOfOrder g k α := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ⟨(h 1).1, fun k _ ↦ h k⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isNormalOfOrder_zero g h.1 α
  · exact h.2 k hk

/-- A normal number in base `g` is simply normal in base `g`. -/
theorem IsNormalBase.isSimplyNormalBase {g : ℕ} [NeZero g] {α : ℝ} (h : IsNormalBase g α) :
    IsSimplyNormalBase g α :=
  h.2 1 le_rfl

/-- Adding an integer does not change `blockCount g E α n`. -/
theorem blockCount_add_intCast (g : ℕ) [NeZero g] {k : ℕ} (E : Fin k → Fin g)
    (α : ℝ) (z : ℤ) (n : ℕ) :
    blockCount g E (α + z) n = blockCount g E α n := by
  simp [blockCount_def, Int.fract_add_intCast]

/-- Normality in base `g` is invariant under integer shifts `α ↦ α + z`. -/
theorem isNormalBase_add_intCast_iff (g : ℕ) [NeZero g] (α : ℝ) (z : ℤ) :
    IsNormalBase g (α + z) ↔ IsNormalBase g α := by
  simp [IsNormalBase, IsNormalOfOrder, blockCount_add_intCast]

end Real
