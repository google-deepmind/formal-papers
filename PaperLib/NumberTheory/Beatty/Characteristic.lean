module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Characteristic Functions of Beatty Sequences and Sturmian Equivalence

This module develops the Allouche--Shallit characteristic indicator function
$\chi_\alpha(n) := \lfloor (n + 1)\alpha \rfloor_+ - \lfloor n\alpha \rfloor_+$ of a Beatty
sequence on $\mathbb{N}$ (and its integer analogue $\chi_\alpha^{\mathbb{Z}}$ on $\mathbb{Z}$),
its equivalence with lower mechanical Sturmian words, telescoping interval summation formulas,
the Allouche--Shallit indicator theorem linking $\chi_{1/\beta}$ to membership in
$\{\lfloor k\beta \rfloor_+ : k > 0\}$, and exact interval counting. All results are proved
under standard Lean axioms.

## Main declarations

* `Beatty.charFun`: the natural-number Beatty characteristic function
  $\chi_\alpha(n) = \lfloor (n + 1)\alpha \rfloor_+ - \lfloor n\alpha \rfloor_+$.
* `Beatty.charFun_def`, `Beatty.charFun_zero`, `Beatty.charFun_zero_of_lt_one`,
  `Beatty.charFun_eq_natSeq_sub`, `Beatty.charFun_eq_zero_or_one`,
  `Beatty.charFun_eq_one_iff_lt`, `Beatty.charFun_eq_one_iff_lowerSturmian`: basic values,
  $\{0, 1\}$-valuedness for $0 \le \alpha < 1$, and equivalence with `List.lowerSturmian`.
* `Beatty.sum_charFun_Icc`, `Beatty.sum_charFun_range`, `Beatty.sum_charFun_Ico`: telescoping sum
  identities recovering `Beatty.natSeq` on `Finset.Icc 1 m`, `Finset.range m`, and
  `Finset.Ico a b`.
* `Beatty.charFun_inv_eq_one_iff`, `Beatty.charFun_inv_eq_zero_iff`, `Beatty.card_natSeq_Ico_eq`,
  `Beatty.card_natSeq_Icc_eq`: Allouche--Shallit indicator theorem for irrational $\beta > 1$ and
  exact count of Beatty terms in $[a, b)$ and $[1, m]$.
* `Beatty.charFunInt`, `Beatty.charFunInt_def`, `Beatty.charFunInt_zero`,
  `Beatty.charFunInt_natCast`, `Beatty.charFunInt_inv_eq_one_iff`: integer characteristic function
  and its agreement with `Beatty.charFun` and Beatty membership on positive integers.
* `Beatty.charFunInt_goldenRatio_zero_counterexample`, `Beatty.charFun_inv_goldenRatio_values`:
  sharpness counterexample at $n = 0$ for $\beta = \varphi$ and concrete values for
  $n = 0, \dots, 5$.

## References

* Geremias Polanco, *Decomposition of Beatty and Complementary Sequences*, arXiv:2305.15361
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Beatty

section CharFun

/-- The characteristic indicator function of a Beatty sequence of slope $\alpha \in \mathbb{R}$,
defined on $\mathbb{N}$ by $\chi_\alpha(n) = \lfloor (n + 1)\alpha \rfloor_+ -
\lfloor n\alpha \rfloor_+$. -/
noncomputable def charFun (α : ℝ) (n : ℕ) : ℕ :=
  ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ - ⌊(n : ℝ) * α⌋₊

/-- Definitional unfolding of `Beatty.charFun`. -/
theorem charFun_def (α : ℝ) (n : ℕ) :
    charFun α n = ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ - ⌊(n : ℝ) * α⌋₊ :=
  rfl

/-- At $n = 0$, the Beatty characteristic function evaluates to $\lfloor \alpha \rfloor_+$. -/
@[simp, grind =]
theorem charFun_zero (α : ℝ) : charFun α 0 = ⌊α⌋₊ := by
  simp [charFun]

/-- For $\alpha < 1$, the Beatty characteristic function vanishes at $n = 0$. -/
theorem charFun_zero_of_lt_one {α : ℝ} (h1 : α < 1) : charFun α 0 = 0 := by
  rw [charFun_zero, Nat.floor_eq_zero.mpr h1]

/-- Difference expression for `Beatty.charFun` in terms of `Beatty.natSeq`. -/
theorem charFun_eq_natSeq_sub (α : ℝ) (n : ℕ) :
    charFun α n = natSeq α (n + 1) - natSeq α n := by
  rw [charFun, natSeq_def, natSeq_def]

/-- For $0 \le \alpha < 1$, `Beatty.charFun α n` takes values only in $\{0, 1\}$. -/
theorem charFun_eq_zero_or_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    charFun α n = 0 ∨ charFun α n = 1 := by
  rw [charFun]
  have hstep : ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) * α + α := by
    push_cast
    ring
  have hle : ⌊(n : ℝ) * α⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ := by
    refine Nat.floor_mono ?_
    linarith
  have hlt : ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ < ⌊(n : ℝ) * α⌋₊ + 2 := by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) h0)]
    have hfl := Nat.lt_floor_add_one ((n : ℝ) * α)
    push_cast
    linarith
  omega

/-- For $0 \le \alpha < 1$, `charFun α n = 1` if and only if
$\lfloor n\alpha \rfloor_+ < \lfloor (n + 1)\alpha \rfloor_+$. -/
theorem charFun_eq_one_iff_lt {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    charFun α n = 1 ↔ ⌊(n : ℝ) * α⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ := by
  have h01 := charFun_eq_zero_or_one h0 h1 n
  rw [charFun_def] at h01 ⊢
  have hle : ⌊(n : ℝ) * α⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ := by
    refine Nat.floor_mono ?_
    have : ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) * α + α := by
      push_cast
      ring
    linarith
  omega

/-- For $0 \le \alpha < 1$, `Beatty.charFun α n = 1` holds if and only if the $n$-th letter of
the lower mechanical Sturmian word `List.lowerSturmian α` is `true`. -/
theorem charFun_eq_one_iff_lowerSturmian {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    charFun α n = 1 ↔ List.lowerSturmian α n = true := by
  rw [charFun_eq_one_iff_lt h0 h1, List.lowerSturmian_def, decide_eq_true_eq, gt_iff_lt]
  have hx : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) h0
  have hy : 0 ≤ ((n + 1 : ℕ) : ℝ) * α := mul_nonneg (Nat.cast_nonneg (n + 1)) h0
  rw [← Int.natCast_floor_eq_floor hx, ← Int.natCast_floor_eq_floor hy, Int.ofNat_lt]

end CharFun

section Telescoping

/-- Telescoping sum of `Beatty.charFun` over `[1, m]` for $0 \le \alpha < 1$. -/
theorem sum_charFun_Icc {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, charFun α n = natSeq α (m + 1) := by
  induction m with
  | zero =>
    simp [natSeq_def, Nat.floor_eq_zero.mpr h1]
  | succ m ih =>
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsub, Finset.sum_insert hnot, ih, add_comm, charFun_eq_natSeq_sub]
    have hle : natSeq α (m + 1) ≤ natSeq α (m + 2) := by
      rw [natSeq_def, natSeq_def]
      refine Nat.floor_mono ?_
      have : ((m + 2 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + α := by
        push_cast
        ring
      linarith
    rw [show m + 1 + 1 = m + 2 by omega]
    omega

/-- Telescoping sum of `Beatty.charFun` over `Finset.range m` for $0 \le \alpha < 1$. -/
theorem sum_charFun_range {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (m : ℕ) :
    ∑ n ∈ Finset.range m, charFun α n = natSeq α m := by
  cases m with
  | zero => simp
  | succ k =>
    have hsub : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    rw [hsub, Finset.sum_insert hnot, charFun_zero_of_lt_one h1, zero_add,
      sum_charFun_Icc h0 h1 k]

/-- Telescoping sum of `Beatty.charFun` over `Finset.Ico a b` for $0 \le \alpha < 1$ and
$0 < a \le b$. -/
theorem sum_charFun_Ico {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, charFun α n = natSeq α b - natSeq α a := by
  have hunion : Finset.Icc 1 (b - 1) = Finset.Icc 1 (a - 1) ∪ Finset.Ico a b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2
    omega
  have hsum := congrArg (Finset.sum · (charFun α)) hunion
  rw [Finset.sum_union hdisj, sum_charFun_Icc h0 h1 (b - 1),
    sum_charFun_Icc h0 h1 (a - 1)] at hsum
  have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hb' : b - 1 + 1 = b := Nat.sub_add_cancel (ha.trans_le hab)
  rw [ha', hb'] at hsum
  omega

end Telescoping

section AlloucheShallit

/-- **Allouche--Shallit indicator theorem (indicator $1$)**: for an irrational $\beta > 1$ and
$n > 0$, $\chi_{1/\beta}(n) = 1$ if and only if $n = \lfloor k\beta \rfloor_+$ for some
$k > 0$. -/
theorem charFun_inv_eq_one_iff {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) {n : ℕ}
    (hn : 0 < n) :
    charFun (1 / β) n = 1 ↔ ∃ k : ℕ, 0 < k ∧ natSeq β k = n := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have h0 : 0 ≤ 1 / β := by positivity
  have h1 : 1 / β < 1 := (div_lt_one hβpos).2 hβ
  rw [charFun_eq_one_iff_lt h0 h1]
  have hdiv_n : (n : ℝ) * (1 / β) = (n : ℝ) / β := mul_one_div (n : ℝ) β
  have hdiv_n1 : ((n + 1 : ℕ) : ℝ) * (1 / β) = ((n + 1 : ℕ) : ℝ) / β :=
    mul_one_div ((n + 1 : ℕ) : ℝ) β
  rw [hdiv_n, hdiv_n1]
  have hdiv_irr : Irrational ((n : ℝ) / β) := by
    rw [div_eq_mul_inv]
    exact hβi.inv.natCast_mul hn.ne'
  have hceil : ⌈(n : ℝ) / β⌉₊ = ⌊(n : ℝ) / β⌋₊ + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
    have hne : (⌊(n : ℝ) / β⌋₊ : ℝ) ≠ (n : ℝ) / β :=
      (hdiv_irr.ne_nat ⌊(n : ℝ) / β⌋₊).symm
    have hlt_fl : (⌊(n : ℝ) / β⌋₊ : ℝ) < (n : ℝ) / β :=
      lt_of_le_of_ne (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hβpos.le)) hne
    have hfl_lt : (n : ℝ) / β < ((⌊(n : ℝ) / β⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one ((n : ℝ) / β)
    simpa only [Nat.add_sub_cancel] using ⟨hlt_fl, hfl_lt.le⟩
  constructor
  · intro hlt
    refine ⟨⌈(n : ℝ) / β⌉₊, Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hn) hβpos), ?_⟩
    set k := ⌈(n : ℝ) / β⌉₊
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hn) hβpos)
    have hle_fl : k ≤ ⌊((n + 1 : ℕ) : ℝ) / β⌋₊ := by omega
    have hk_le : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / β :=
      (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hβpos.le)).1 hle_fl
    have hne_mul : (k : ℝ) * β ≠ ((n + 1 : ℕ) : ℝ) :=
      (hβi.natCast_mul hk_pos.ne').ne_nat (n + 1)
    have hk_lt : (k : ℝ) < ((n + 1 : ℕ) : ℝ) / β := by
      refine lt_of_le_of_ne hk_le ?_
      intro heq
      exact hne_mul ((eq_div_iff hβpos.ne').1 heq)
    have hupper : (k : ℝ) * β < (n : ℝ) + 1 := by
      have := (lt_div_iff₀ hβpos).1 hk_lt
      push_cast at this
      exact this
    have hlower : (n : ℝ) < (k : ℝ) * β := by
      rw [← div_lt_iff₀ hβpos]
      have : (n : ℝ) / β < (⌊(n : ℝ) / β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_eq : (k : ℝ) = (⌊(n : ℝ) / β⌋₊ : ℝ) + 1 := by exact_mod_cast hceil
      linarith
    rw [natSeq_def, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg k) hβpos.le)]
    exact ⟨hlower.le, hupper⟩
  · rintro ⟨k, hk, hkn⟩
    have hck : ⌈(n : ℝ) / β⌉₊ = k := ceil_div_eq_of_natSeq_eq hβ hβi hn hkn
    rw [natSeq_def] at hkn
    have hmul_lt : (k : ℝ) * β < ((n + 1 : ℕ) : ℝ) := by
      have h := Nat.lt_floor_add_one ((k : ℝ) * β)
      rw [hkn] at h
      push_cast
      exact h
    have hk_lt_div : (k : ℝ) < ((n + 1 : ℕ) : ℝ) / β := (lt_div_iff₀ hβpos).2 hmul_lt
    have hk_le_fl : k ≤ ⌊((n + 1 : ℕ) : ℝ) / β⌋₊ := Nat.le_floor hk_lt_div.le
    omega

/-- **Allouche--Shallit indicator theorem (indicator $0$)**: for an irrational $\beta > 1$ and
$n > 0$, $\chi_{1/\beta}(n) = 0$ if and only if $n$ does not belong to
$\{\lfloor k\beta \rfloor_+ : k > 0\}$. -/
theorem charFun_inv_eq_zero_iff {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) {n : ℕ}
    (hn : 0 < n) :
    charFun (1 / β) n = 0 ↔ ∀ k : ℕ, 0 < k → natSeq β k ≠ n := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have h01 := charFun_eq_zero_or_one (by positivity : 0 ≤ 1 / β) ((div_lt_one hβpos).2 hβ) n
  have hone := charFun_inv_eq_one_iff hβ hβi hn
  constructor
  · intro hzero k hk hkn
    have : charFun (1 / β) n = 1 := hone.2 ⟨k, hk, hkn⟩
    omega
  · intro hforall
    rcases h01 with hzero | hone_val
    · exact hzero
    · obtain ⟨k, hk, hkn⟩ := hone.1 hone_val
      exact (hforall k hk hkn).elim

/-- Exact counting formula for Beatty terms in $[a, b)$: for irrational $\beta > 1$ and
$0 < a \le b$, the number of positive indices $k$ with $a \le \lfloor k\beta \rfloor_+ < b$
equals $\lfloor b/\beta \rfloor_+ - \lfloor a/\beta \rfloor_+$. -/
theorem card_natSeq_Ico_eq {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) :
    ({k ∈ Finset.range b | 0 < k ∧ a ≤ natSeq β k ∧ natSeq β k < b} : Finset ℕ).card =
      natSeq (1 / β) b - natSeq (1 / β) a := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have h0 : 0 ≤ 1 / β := by positivity
  have h1 : 1 / β < 1 := (div_lt_one hβpos).2 hβ
  set S : Finset ℕ :=
    {k ∈ Finset.range b | 0 < k ∧ a ≤ natSeq β k ∧ natSeq β k < b}
  have hsub : S.image (natSeq β) ⊆ Finset.Ico a b := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_Ico.2 ⟨hk.2.2.1, hk.2.2.2⟩
  have hsum_eq :
      ∑ n ∈ Finset.Ico a b, charFun (1 / β) n =
        ∑ n ∈ Finset.Ico a b, if n ∈ S.image (natSeq β) then 1 else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ico := Finset.mem_Ico.1 hn
    have hn_pos : 0 < n := ha.trans_le hn_ico.1
    split_ifs with hmem
    · rcases Finset.mem_image.1 hmem with ⟨k, hk, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk
      exact (charFun_inv_eq_one_iff hβ hβi hn_pos).2 ⟨k, hk.2.1, rfl⟩
    · refine (charFun_inv_eq_zero_iff hβ hβi hn_pos).2 fun k hk hkn => ?_
      apply hmem
      refine Finset.mem_image.2 ⟨k, ?_, hkn⟩
      have hk_le_natSeq : k ≤ natSeq β k := by
        rw [natSeq_def, Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg k) hβpos.le)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg k) hβ.le
      have hk_lt_b : k < b := hk_le_natSeq.trans_lt (hkn.symm ▸ hn_ico.2)
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hk_lt_b, hk, hkn.symm ▸ hn_ico.1, hkn.symm ▸ hn_ico.2⟩
  have hcard :
      ∑ n ∈ Finset.Ico a b, (if n ∈ S.image (natSeq β) then 1 else 0) =
        (S.image (natSeq β)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [← Finset.card_image_of_injective S (natSeq_injective hβ), ← hcard, ← hsum_eq,
    sum_charFun_Ico h0 h1 ha hab]

/-- Exact prefix counting formula for Beatty terms: for irrational $\beta > 1$ and
$m \in \mathbb{N}$, the number of positive indices $k$ with $\lfloor k\beta \rfloor_+ \le m$ equals
$\lfloor (m + 1)/\beta \rfloor_+$. -/
theorem card_natSeq_Icc_eq {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) (m : ℕ) :
    ({k ∈ Finset.range (m + 1) | 0 < k ∧ natSeq β k ≤ m} : Finset ℕ).card =
      natSeq (1 / β) (m + 1) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have h1 : 1 / β < 1 := (div_lt_one hβpos).2 hβ
  have hset :
      {k ∈ Finset.range (m + 1) | 0 < k ∧ natSeq β k ≤ m} =
        {k ∈ Finset.range (m + 1) | 0 < k ∧ 1 ≤ natSeq β k ∧ natSeq β k < m + 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk_lt, hk0, hkle⟩
      exact ⟨hk_lt, hk0, natSeq_pos hβ.le hk0, Nat.lt_succ_of_le hkle⟩
    · rintro ⟨hk_lt, hk0, _, hklt⟩
      exact ⟨hk_lt, hk0, Nat.lt_succ_iff.mp hklt⟩
  have hIco := card_natSeq_Ico_eq hβ hβi (a := 1) (b := m + 1) Nat.one_pos (Nat.le_add_left 1 m)
  have hnat1 : natSeq (1 / β) 1 = 0 := by
    rw [natSeq_def, Nat.cast_one, one_mul, Nat.floor_eq_zero.mpr h1]
  rw [hset, hIco, hnat1, Nat.sub_zero]

end AlloucheShallit

section IntegerVariant

/-- Integer-indexed Beatty characteristic function $\chi_\alpha^{\mathbb{Z}}(n) :=
\lfloor (n + 1)\alpha \rfloor - \lfloor n\alpha \rfloor$ for $\alpha \in \mathbb{R}$ and
$n \in \mathbb{Z}$. -/
noncomputable def charFunInt (α : ℝ) (n : ℤ) : ℤ :=
  ⌊((n + 1 : ℤ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋

/-- Definitional unfolding of `Beatty.charFunInt`. -/
theorem charFunInt_def (α : ℝ) (n : ℤ) :
    charFunInt α n = ⌊((n + 1 : ℤ) : ℝ) * α⌋ - ⌊(n : ℝ) * α⌋ :=
  rfl

/-- At $n = 0$, `Beatty.charFunInt α 0` equals $\lfloor \alpha \rfloor$. -/
@[simp, grind =]
theorem charFunInt_zero (α : ℝ) : charFunInt α 0 = ⌊α⌋ := by
  simp [charFunInt]

/-- For $\alpha \ge 0$ and $n \in \mathbb{N}$, `Beatty.charFunInt` agrees with `Beatty.charFun`
under coercion $\mathbb{N} \hookrightarrow \mathbb{Z}$. -/
theorem charFunInt_natCast {α : ℝ} (h0 : 0 ≤ α) (n : ℕ) :
    charFunInt α n = (charFun α n : ℤ) := by
  rw [charFunInt, charFun]
  have hx : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) h0
  have hy : 0 ≤ ((n + 1 : ℕ) : ℝ) * α := mul_nonneg (Nat.cast_nonneg (n + 1)) h0
  have hle : ⌊(n : ℝ) * α⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * α⌋₊ := by
    refine Nat.floor_mono ?_
    have : ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) * α + α := by
      push_cast
      ring
    linarith
  rw [Int.ofNat_sub hle, Int.natCast_floor_eq_floor hx, Int.natCast_floor_eq_floor hy]
  push_cast
  rfl

/-- **Allouche--Shallit indicator theorem (integer variant on $n > 0$)**: for irrational
$\beta > 1$ and $n > 0$ in $\mathbb{Z}$, $\chi_{1/\beta}^{\mathbb{Z}}(n) = 1$ if and only if
$n = \lfloor k\beta \rfloor$ for some $k \in \mathbb{Z}$. -/
theorem charFunInt_inv_eq_one_iff {β : ℝ} (hβ : 1 < β) (hβi : Irrational β) {n : ℤ}
    (hn : 0 < n) :
    charFunInt (1 / β) n = 1 ↔ ∃ k : ℤ, ⌊(k : ℝ) * β⌋ = n := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hm : 0 < m := by omega
  rw [charFunInt_natCast (by positivity : 0 ≤ 1 / β) m]
  have hnat : ((charFun (1 / β) m : ℤ) = 1) ↔ charFun (1 / β) m = 1 := by omega
  rw [hnat, charFun_inv_eq_one_iff hβ hβi hm]
  constructor
  · rintro ⟨k, _, hkm⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [Int.cast_natCast, ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) hβpos.le)]
    rw [← natSeq_def, hkm]
  · rintro ⟨k, hk⟩
    have hk_pos_real : 0 < (k : ℝ) * β := by
      by_contra hle
      push Not at hle
      have hfl_le : ⌊(k : ℝ) * β⌋ ≤ 0 := Int.floor_nonpos hle
      omega
    have hk_nn : 0 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left hk_pos_real hβpos.le
      exact_mod_cast this.le
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
    have hk'_pos : 0 < k' := by
      by_contra hk0
      have hk0' : k' = 0 := by omega
      subst hk0'
      simp at hk
      omega
    refine ⟨k', hk'_pos, ?_⟩
    rw [natSeq_def]
    have hk_cast : (⌊(k' : ℝ) * β⌋₊ : ℤ) = (m : ℤ) := by
      rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k') hβpos.le)]
      simpa using hk
    exact Int.ofNat.inj hk_cast

end IntegerVariant

section Witnesses

private lemma goldenRatio_bounds_aux :
    (1.618 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1.619 := by
  rw [Real.goldenRatio]
  have hlo : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

private lemma inv_goldenRatio_eq_sub : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
  have hne : Real.goldenRatio ≠ 0 := (zero_lt_one.trans Real.one_lt_goldenRatio).ne'
  rw [div_eq_iff hne]
  have hsq := Real.goldenRatio_sq
  nlinarith

/-- Sharpness counterexample for `charFunInt_inv_eq_one_iff` at $n = 0$: for $\beta = \varphi$,
$\chi_{1/\varphi}^{\mathbb{Z}}(0) = 0$ whereas $k = 0$ satisfies $\lfloor k\varphi \rfloor = 0$, so
the unrestricted integer equivalence fails at $n = 0$. -/
theorem charFunInt_goldenRatio_zero_counterexample :
    charFunInt (1 / Real.goldenRatio) 0 = 0 ∧
      (∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = 0) ∧
      ¬ (charFunInt (1 / Real.goldenRatio) 0 = 1 ↔
        ∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = 0) := by
  have h1 : 1 / Real.goldenRatio < 1 :=
    (div_lt_one (zero_lt_one.trans Real.one_lt_goldenRatio)).2 Real.one_lt_goldenRatio
  have h0 : 0 ≤ 1 / Real.goldenRatio :=
    div_nonneg zero_le_one (zero_le_one.trans Real.one_lt_goldenRatio.le)
  have hval : charFunInt (1 / Real.goldenRatio) 0 = 0 := by
    rw [charFunInt_zero, Int.floor_eq_zero_iff]
    exact ⟨h0, h1⟩
  have hex : ∃ k : ℤ, ⌊(k : ℝ) * Real.goldenRatio⌋ = 0 := ⟨0, by simp⟩
  refine ⟨hval, hex, ?_⟩
  intro hiff
  have := hiff.2 hex
  omega

/-- Concrete positive witness for slope $1 / \varphi$: values of `Beatty.charFun (1 / φ) n` for
$n = 0, \dots, 5$ and the corresponding Beatty interval count on $[1, 6)$. -/
theorem charFun_inv_goldenRatio_values :
    charFun (1 / Real.goldenRatio) 0 = 0 ∧
      charFun (1 / Real.goldenRatio) 1 = 1 ∧
      charFun (1 / Real.goldenRatio) 2 = 0 ∧
      charFun (1 / Real.goldenRatio) 3 = 1 ∧
      charFun (1 / Real.goldenRatio) 4 = 1 ∧
      charFun (1 / Real.goldenRatio) 5 = 0 ∧
      ({k ∈ Finset.range 6 | 0 < k ∧ 1 ≤ natSeq Real.goldenRatio k ∧
        natSeq Real.goldenRatio k < 6} : Finset ℕ).card = 3 := by
  obtain ⟨hlo, hhi⟩ := goldenRatio_bounds_aux
  have hinv_lo : (0.618 : ℝ) < 1 / Real.goldenRatio := by
    rw [inv_goldenRatio_eq_sub]
    linarith
  have hinv_hi : 1 / Real.goldenRatio < (0.619 : ℝ) := by
    rw [inv_goldenRatio_eq_sub]
    linarith
  have hfl : ∀ (m v : ℕ), (v : ℝ) ≤ (m : ℝ) * (1 / Real.goldenRatio) →
      (m : ℝ) * (1 / Real.goldenRatio) < (v : ℝ) + 1 →
      natSeq (1 / Real.goldenRatio) m = v := by
    intro m v hv1 hv2
    rw [natSeq_def]
    exact (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) (by linarith))).2 ⟨hv1, hv2⟩
  have hf0 : natSeq (1 / Real.goldenRatio) 0 = 0 := natSeq_zero _
  have hf1 : natSeq (1 / Real.goldenRatio) 1 = 0 :=
    hfl 1 0 (by norm_num; linarith) (by norm_num; linarith)
  have hf2 : natSeq (1 / Real.goldenRatio) 2 = 1 :=
    hfl 2 1 (by norm_num; linarith) (by norm_num; linarith)
  have hf3 : natSeq (1 / Real.goldenRatio) 3 = 1 :=
    hfl 3 1 (by norm_num; linarith) (by norm_num; linarith)
  have hf4 : natSeq (1 / Real.goldenRatio) 4 = 2 :=
    hfl 4 2 (by norm_num; linarith) (by norm_num; linarith)
  have hf5 : natSeq (1 / Real.goldenRatio) 5 = 3 :=
    hfl 5 3 (by norm_num; linarith) (by norm_num; linarith)
  have hf6 : natSeq (1 / Real.goldenRatio) 6 = 3 :=
    hfl 6 3 (by norm_num; linarith) (by norm_num; linarith)
  have hirr_φ : Irrational Real.goldenRatio := by
    rw [← fraenkelAlpha_one]
    exact irrational_fraenkelAlpha (le_refl 1)
  have hcnt :=
    card_natSeq_Ico_eq Real.one_lt_goldenRatio hirr_φ (a := 1) (b := 6) (by omega) (by omega)
  rw [hf6, hf1] at hcnt
  exact ⟨by rw [charFun_eq_natSeq_sub, hf1, hf0],
    by rw [charFun_eq_natSeq_sub, hf2, hf1],
    by rw [charFun_eq_natSeq_sub, hf3, hf2],
    by rw [charFun_eq_natSeq_sub, hf4, hf3],
    by rw [charFun_eq_natSeq_sub, hf5, hf4],
    by rw [charFun_eq_natSeq_sub, hf6, hf5],
    hcnt⟩

end Witnesses

end Beatty
