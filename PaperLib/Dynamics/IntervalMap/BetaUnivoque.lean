module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Data.Stream.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Binary $\beta$-Expansions, Univoque Sets, and the Komornik–Loreti Constant

This module develops the theory of binary $\beta$-expansions for $\beta \in (1, 2)$, the univoque
locus $U_\beta = \mathrm{univoqueSet}\,\beta$ of points admitting a unique binary
$\beta$-expansion, Lebesgue nullness of nowhere dense $T_\beta$-invariant subsets of $[0, 1)$,
the Allouche–Cosnard–Komornik–Loreti lexicographic shift inequalities for the Thue–Morse sequence,
the Komornik–Loreti constant $\beta_*$, and the uncountability of
$U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ for all $\beta \in (\beta_*, 2)$.

## Main declarations

- `Dynamics.flipDigit`, `Dynamics.betaEval`, `Dynamics.summable_betaEval_term`,
  `Dynamics.betaEval_mem_Icc`, `Dynamics.betaEval_shift`, `Dynamics.betaEval_cons`,
  `Dynamics.betaEval_flip`, `Dynamics.exists_betaEval_eq`: binary digit complementation,
  $\beta$-evaluation series, shift/prepend/complement identities, and greedy existence on
  $[0, 1 / (\beta - 1)]$.
- `Dynamics.univoqueSet`, `Dynamics.notMem_univoqueSet_of_mem_Icc_switch`,
  `Dynamics.betaEval_mul_mem_univoqueSet`, `Dynamics.betaEval_mul_sub_one_mem_univoqueSet`,
  `Dynamics.isNowhereDense_univoqueSet`, `Dynamics.mapsTo_betaMap_univoqueSet_inter_Icc`,
  `Dynamics.mapsTo_betaMap_univoqueSet_inter_Ico`: the univoque set $U_\beta$, switch-interval
  disjointness, branch invariance, nowhere density for $\beta \in (1, 2)$, and forward invariance
  of $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ and $U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$
  under `Dynamics.betaMap` for $(1 + \sqrt{5}) / 2 < \beta < 2$.
- `Dynamics.volume_eq_zero_of_isNowhereDense_of_mapsTo_betaMap`,
  `Dynamics.volume_univoqueSet_eq_zero`, `Dynamics.volume_univoqueSet_inter_Icc_eq_zero`:
  Lebesgue nullness of every nowhere dense `Dynamics.betaMap`-invariant subset of $[0, 1)$ for
  $\beta > 1$, and Lebesgue nullness of $U_\beta$ for $\beta \in (1, 2)$.
- `Dynamics.thueMorseDigit`, `Dynamics.thueMorseShiftDigits`,
  `Dynamics.exists_lt_thueMorseShiftDigits_of_pos`,
  `Dynamics.exists_flip_lt_thueMorseShiftDigits`: `Fin 2`-valued Thue–Morse digits and strict
  lexicographic shift inequalities.
- `Dynamics.komornikLoretiConst`, `Dynamics.one_lt_komornikLoretiConst`,
  `Dynamics.goldenRatio_lt_komornikLoretiConst`, `Dynamics.komornikLoretiConst_lt_two`,
  `Dynamics.betaEval_thueMorseShiftDigits_komornikLoretiConst`,
  `Dynamics.komornikLoretiConst_lt_iff`: the Komornik–Loreti constant $\beta_* \in (\varphi, 2)$
  and its threshold characterization.
- `Dynamics.seqFromBlocks`, `Dynamics.seqFromBlocks_window_le_thueMorseShiftDigits`,
  `Dynamics.seqFromBlocks_tail_betaEval_lt_one`,
  `Dynamics.shift_seqFromBlocks_mem_univoqueSet_inter_Ioo`,
  `Dynamics.uncountable_univoqueSet_inter_Ioo`, `Dynamics.uncountable_univoqueSet_inter_Icc`:
  dyadic Thue–Morse block codings and uncountability of
  $U_\beta \cap ((2 - \beta) / (\beta - 1), 1)$ for $\beta_* < \beta < 2$.

## References

* Kan Jiang, *On some fractal sets only containing irrationals*, arXiv:2103.12914 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Binary $\beta$-expansions, complementation, and greedy existence -/

section BetaEval

/-- Binary digit complementation `0 ↦ 1`, `1 ↦ 0` on `Fin 2`. -/
def flipDigit (d : Fin 2) : Fin 2 := ⟨1 - d.val, by omega⟩

theorem flipDigit_def (d : Fin 2) : flipDigit d = ⟨1 - d.val, by omega⟩ := by rfl

@[simp, grind =] theorem flipDigit_zero : flipDigit 0 = 1 := by rfl

@[simp, grind =] theorem flipDigit_one : flipDigit 1 = 0 := by rfl

@[simp, grind =] theorem flipDigit_flipDigit (d : Fin 2) : flipDigit (flipDigit d) = d := by
  rcases d with ⟨_ | _ | _, hd⟩ <;> first | rfl | omega

@[simp, grind =] theorem coe_flipDigit_real (d : Fin 2) :
    ((flipDigit d : ℕ) : ℝ) = 1 - (d : ℝ) := by
  rcases d with ⟨_ | _ | _, hd⟩
  · simp
  · simp
  · omega

private lemma flipDigit_eq_iff (d e : Fin 2) : flipDigit d = e ↔ d = flipDigit e := by
  constructor <;> rintro rfl <;> simp

private lemma fin_two_eq_zero_or_one (d : Fin 2) : d = 0 ∨ d = 1 := by
  rcases d with ⟨_ | _ | _, hd⟩
  · exact .inl rfl
  · exact .inr rfl
  · omega

/-- Binary $\beta$-evaluation $\sum_{n=0}^{\infty} a_n / \beta^{n+1}$ of a sequence
`a : ℕ → Fin 2`. -/
noncomputable def betaEval (β : ℝ) (a : ℕ → Fin 2) : ℝ :=
  ∑' n : ℕ, (a n : ℝ) / β ^ (n + 1)

theorem betaEval_def (β : ℝ) (a : ℕ → Fin 2) :
    betaEval β a = ∑' n : ℕ, (a n : ℝ) / β ^ (n + 1) := by rfl

private lemma summable_inv_pow_succ {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)).mul_left
    (1 / β)).congr fun n ↦ ?_
  rw [one_div_pow, div_mul_div_comm, one_mul, ← pow_succ']

private lemma tsum_inv_pow_succ {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, (1 : ℝ) / β ^ (n + 1)) = 1 / (β - 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
  have heq : (fun n : ℕ ↦ (1 : ℝ) / β ^ (n + 1)) = fun n : ℕ ↦ (1 / β) * (1 / β) ^ n := by
    ext n; rw [one_div_pow, div_mul_div_comm, one_mul, ← pow_succ']
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)]
  field_simp [hβ0.ne', hβ1]

/-- For $\beta > 1$, the binary $\beta$-expansion series $\sum_n a_n / \beta^{n+1}$ is summable. -/
theorem summable_betaEval_term {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    Summable (fun n : ℕ ↦ (a n : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (summable_inv_pow_succ hβ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (a n).isLt) (by positivity)

/-- For $\beta \ge 0$, `betaEval β a` is nonnegative. -/
theorem betaEval_nonneg {β : ℝ} (hβ : 0 ≤ β) (a : ℕ → Fin 2) : 0 ≤ betaEval β a :=
  tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ _)

/-- For $\beta > 1$, `betaEval β a` lies in $[0, 1 / (\beta - 1)]$. -/
theorem betaEval_mem_Icc {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    betaEval β a ∈ Icc 0 (1 / (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ⟨betaEval_nonneg hβ0.le a, ?_⟩
  rw [betaEval_def, ← tsum_inv_pow_succ hβ]
  refine (summable_betaEval_term hβ a).tsum_le_tsum (fun n ↦ ?_) (summable_inv_pow_succ hβ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (a n).isLt) (by positivity)

/-- Left-shifting a binary sequence multiplies `betaEval β` by $\beta$ and subtracts $a_0$. -/
theorem betaEval_shift {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    betaEval β (fun i ↦ a (i + 1)) = β * betaEval β a - (a 0 : ℝ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h0 := (summable_betaEval_term hβ a).tsum_eq_zero_add
  simp only [zero_add, pow_one] at h0
  have htail : (∑' i : ℕ, (a (i + 1) : ℝ) / β ^ (i + 1 + 1)) =
      betaEval β (fun i ↦ a (i + 1)) / β := by
    rw [betaEval_def, ← tsum_div_const]; congr 1; ext i; rw [pow_succ, div_div]
  rw [← betaEval_def, htail] at h0
  have hmul := congrArg (fun x ↦ β * x) h0
  field_simp [hβ0.ne'] at hmul; linarith

/-- Prepending a digit `d` via `Stream'.cons` scales and shifts `betaEval β`. -/
theorem betaEval_cons {β : ℝ} (hβ : 1 < β) (d : Fin 2) (a : ℕ → Fin 2) :
    betaEval β (Stream'.cons d a) = (d : ℝ) / β + betaEval β a / β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hs := betaEval_shift hβ (Stream'.cons d a)
  have h0 : Stream'.cons d a 0 = d := rfl
  have htl : (fun i ↦ Stream'.cons d a (i + 1)) = a := rfl
  rw [h0, htl] at hs; field_simp [hβ0.ne']; linarith

/-- Complementing every binary digit reflects `betaEval β` across the midpoint of
$[0, 1 / (\beta - 1)]$. -/
theorem betaEval_flip {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    betaEval β (fun n ↦ flipDigit (a n)) = 1 / (β - 1) - betaEval β a := by
  rw [betaEval_def, betaEval_def, ← tsum_inv_pow_succ hβ,
    ← (summable_inv_pow_succ hβ).tsum_sub (summable_betaEval_term hβ a)]
  congr 1; ext n; rw [coe_flipDigit_real, sub_div]

/-- Finite-prefix and shifted-tail decomposition of `betaEval β`. -/
theorem betaEval_eq_sum_add_tail {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) (N : ℕ) :
    betaEval β a = (∑ j ∈ Finset.range N, (a j : ℝ) / β ^ (j + 1)) +
      betaEval β (fun i ↦ a (N + i)) / β ^ N := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  induction N with
  | zero => simp
  | succ N ih =>
    have hsh := betaEval_shift hβ (fun i ↦ a (N + i))
    have hfun : (fun i ↦ a (N + (i + 1))) = fun i ↦ a (N + 1 + i) :=
      funext fun i ↦ congrArg a (by omega)
    rw [Nat.add_zero, hfun] at hsh
    have h1 : betaEval β (fun i ↦ a (N + i)) =
        ((a N : ℝ) + betaEval β (fun i ↦ a (N + 1 + i))) / β := by field_simp [hβ0.ne']; linarith
    rw [ih, h1, div_div, ← pow_succ', add_div, Finset.sum_range_succ, add_assoc]

/-- For $1 < \beta \le 2$, every $x \in [0, 1 / (\beta - 1)]$ admits at least one binary
$\beta$-expansion (constructed via the greedy algorithm). -/
theorem exists_betaEval_eq {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) {x : ℝ}
    (hx : x ∈ Icc 0 (1 / (β - 1))) : ∃ a : ℕ → Fin 2, betaEval β a = x := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
  have hone_le : 1 ≤ 1 / (β - 1) := (one_le_div hβm1).mpr (by linarith)
  let g : ℝ → ℝ := fun y ↦ if 1 / β ≤ y then β * y - 1 else β * y
  let d : ℝ → Fin 2 := fun y ↦ if 1 / β ≤ y then 1 else 0
  have hg_maps : MapsTo g (Icc 0 (1 / (β - 1))) (Icc 0 (1 / (β - 1))) := fun y hy ↦ by
    dsimp only [g]; split_ifs with hge
    · have h1 : 1 ≤ β * y := (div_le_iff₀' hβ0).mp hge
      have h2 : β * y ≤ β / (β - 1) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hy.2 hβ0.le
      have h3 : β / (β - 1) - 1 = 1 / (β - 1) := by field_simp [hβm1.ne']; ring
      exact ⟨by linarith, by linarith⟩
    · push Not at hge
      exact ⟨mul_nonneg hβ0.le hy.1, ((lt_div_iff₀' hβ0).mp hge).le.trans hone_le⟩
  have hstep : ∀ y, y = (d y : ℝ) / β + g y / β := fun y ↦ by
    dsimp only [g, d]; split_ifs
    · simp only [Fin.val_one, Nat.cast_one]; field_simp [hβ0.ne']; ring
    · simp only [Fin.val_zero, Nat.cast_zero, zero_div, zero_add, mul_div_cancel_left₀ _ hβ0.ne']
  let a : ℕ → Fin 2 := fun n ↦ d (g^[n] x)
  have hsum : ∀ N : ℕ,
      x = (∑ n ∈ Finset.range N, (a n : ℝ) / β ^ (n + 1)) + g^[N] x / β ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ, add_assoc]; congr 1
      rw [Function.iterate_succ_apply' g N x, show a N = d (g^[N] x) from rfl]
      conv_lhs => rw [hstep (g^[N] x)]
      rw [add_div, div_div, div_div, ← pow_succ']
  have hrem : Tendsto (fun N : ℕ ↦ g^[N] x / β ^ N) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ (1 / (β - 1)) * (1 / β) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hβ0).mpr hβ₁)).const_mul (1 / (β - 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun N ↦ div_nonneg ((hg_maps.iterate N) hx).1 (by positivity)) fun N ↦ ?_
    rw [one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_right ((hg_maps.iterate N) hx).2 (pow_nonneg hβ0.le N)
  have htot := ((summable_betaEval_term hβ₁ a).hasSum.tendsto_sum_nat).add hrem
  simp only [← hsum, add_zero] at htot
  exact ⟨a, by rw [betaEval_def]; exact tendsto_nhds_unique htot tendsto_const_nhds⟩

end BetaEval

/-! ### Univoque set, switch interval, nowhere density, and invariance -/

section UnivoqueSet

/-- The univoque set $U_\beta$ of real numbers admitting a unique binary $\beta$-expansion. -/
def univoqueSet (β : ℝ) : Set ℝ := {x : ℝ | ∃! a : ℕ → Fin 2, betaEval β a = x}

theorem univoqueSet_def (β : ℝ) :
    univoqueSet β = {x : ℝ | ∃! a : ℕ → Fin 2, betaEval β a = x} := by rfl

theorem mem_univoqueSet_iff {β x : ℝ} :
    x ∈ univoqueSet β ↔ ∃! a : ℕ → Fin 2, betaEval β a = x := .rfl

private lemma inv_lt_switch_upper {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    1 / β < 1 / (β * (β - 1)) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
  rw [← one_div_mul_one_div]
  exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div hβm1).mpr (by linarith))

/-- For $\beta > 1$, every point of `univoqueSet β` belongs to $[0, 1 / (\beta - 1)]$. -/
theorem univoqueSet_subset_Icc {β : ℝ} (hβ : 1 < β) :
    univoqueSet β ⊆ Icc 0 (1 / (β - 1)) := by
  rintro x ⟨a, rfl, _⟩; exact betaEval_mem_Icc hβ a

/-- Reflection invariance of `univoqueSet β` across the midpoint of $[0, 1 / (\beta - 1)]$. -/
theorem sub_mem_univoqueSet_iff {β x : ℝ} (hβ : 1 < β) :
    1 / (β - 1) - x ∈ univoqueSet β ↔ x ∈ univoqueSet β := by
  have invol : ∀ y : ℝ, y ∈ univoqueSet β → 1 / (β - 1) - y ∈ univoqueSet β := by
    rintro y ⟨a, rfl, ha⟩
    refine ⟨fun n ↦ flipDigit (a n), betaEval_flip hβ a, fun b hb ↦ ?_⟩
    have heq := ha (fun n ↦ flipDigit (b n))
      (by dsimp only at hb ⊢; rw [betaEval_flip hβ, hb]; ring)
    exact funext fun n ↦ by simpa using congrArg flipDigit (congrFun heq n)
  exact ⟨fun h ↦ by simpa using invol _ h, invol x⟩

/-- For $1 < \beta \le 2$, no point of the switch interval
$[1 / \beta, 1 / (\beta (\beta - 1))]$ belongs to `univoqueSet β`. -/
theorem notMem_univoqueSet_of_mem_Icc_switch {β x : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hx : x ∈ Icc (1 / β) (1 / (β * (β - 1)))) : x ∉ univoqueSet β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
  have h1le : 1 ≤ β * x := (div_le_iff₀' hβ0).mp hx.1
  have hle_ub : β * x ≤ 1 / (β - 1) := by
    have := mul_le_mul_of_nonneg_left hx.2 hβ0.le
    rwa [show β * (1 / (β * (β - 1))) = 1 / (β - 1) by field_simp [hβ0.ne', hβm1.ne']] at this
  obtain ⟨b₀, hb₀⟩ := exists_betaEval_eq hβ₁ hβ₂ (x := β * x) ⟨by linarith, hle_ub⟩
  obtain ⟨b₁, hb₁⟩ := exists_betaEval_eq hβ₁ hβ₂ (x := β * x - 1) ⟨by linarith, by linarith⟩
  rintro ⟨a, _, ha⟩
  have h0 : betaEval β (Stream'.cons 0 b₀) = x := by
    rw [betaEval_cons hβ₁, hb₀]; simp [mul_div_cancel_left₀ x hβ0.ne']
  have h1 : betaEval β (Stream'.cons 1 b₁) = x := by
    rw [betaEval_cons hβ₁, hb₁]; simp only [Fin.val_one, Nat.cast_one]; field_simp [hβ0.ne']; ring
  have heq : Stream'.cons 0 b₀ = Stream'.cons 1 b₁ := (ha _ h0).trans (ha _ h1).symm
  have h01 : (0 : Fin 2) = 1 := congrFun heq 0
  exact absurd h01 (by decide)

/-- For $1 < \beta \le 2$, the switch interval $[1 / \beta, 1 / (\beta (\beta - 1))]$ is disjoint
from `univoqueSet β`. -/
theorem Icc_switch_inter_univoqueSet_eq_empty {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β ≤ 2) :
    Icc (1 / β) (1 / (β * (β - 1))) ∩ univoqueSet β = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ ⟨hxI, hxU⟩ ↦
    notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂ hxI hxU

/-- Left-branch preservation: if $\beta > 1$, $x < 1 / \beta$, and $x \in U_\beta$, then
$\beta x \in U_\beta$. -/
theorem betaEval_mul_mem_univoqueSet {β x : ℝ} (hβ : 1 < β) (hx : x < 1 / β)
    (hu : x ∈ univoqueSet β) : β * x ∈ univoqueSet β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨a, rfl, ha⟩ := hu
  have ha0 : a 0 = 0 := by
    rcases fin_two_eq_zero_or_one (a 0) with h0 | h1
    · exact h0
    · exfalso
      have hsh := betaEval_shift hβ a
      rw [h1] at hsh; simp only [Fin.val_one, Nat.cast_one] at hsh
      linarith [betaEval_nonneg hβ0.le (fun i ↦ a (i + 1)), (lt_div_iff₀' hβ0).mp hx]
  refine ⟨fun i ↦ a (i + 1), by simpa [ha0] using betaEval_shift hβ a, fun b hb ↦ ?_⟩
  have hc : betaEval β (Stream'.cons 0 b) = betaEval β a := by
    dsimp only at hb; rw [betaEval_cons hβ, hb]; simp [mul_div_cancel_left₀ _ hβ0.ne']
  exact funext fun i ↦ congrFun (ha _ hc) (i + 1)

/-- Right-branch preservation: if $\beta > 1$, $1 / (\beta (\beta - 1)) < x$, and $x \in U_\beta$,
then $\beta x - 1 \in U_\beta$. -/
theorem betaEval_mul_sub_one_mem_univoqueSet {β x : ℝ} (hβ : 1 < β)
    (hx : 1 / (β * (β - 1)) < x) (hu : x ∈ univoqueSet β) : β * x - 1 ∈ univoqueSet β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨a, rfl, ha⟩ := hu
  have ha0 : a 0 = 1 := by
    rcases fin_two_eq_zero_or_one (a 0) with h0 | h1
    · exfalso
      have hsh := betaEval_shift hβ a
      rw [h0] at hsh; simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hsh
      have hle : β * betaEval β a ≤ 1 / (β - 1) := by
        linarith [(betaEval_mem_Icc hβ (fun i ↦ a (i + 1))).2]
      have hle' : betaEval β a ≤ 1 / (β * (β - 1)) := by
        have := (le_div_iff₀' hβ0).mpr hle
        rwa [div_div, mul_comm (β - 1) β] at this
      linarith
    · exact h1
  refine ⟨fun i ↦ a (i + 1), by simpa [ha0, Fin.val_one] using betaEval_shift hβ a, fun b hb ↦ ?_⟩
  have hc : betaEval β (Stream'.cons 1 b) = betaEval β a := by
    dsimp only at hb; rw [betaEval_cons hβ, hb]
    simp only [Fin.val_one, Nat.cast_one]; field_simp [hβ0.ne']; ring
  exact funext fun i ↦ congrFun (ha _ hc) (i + 1)

/-- For $1 < \beta < 2$, the univoque set `univoqueSet β` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_univoqueSet {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    IsNowhereDense (univoqueSet β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
  have hone_lt : 1 < 1 / (β - 1) := (one_lt_div hβm1).mpr (by linarith)
  have hsw_lt : 1 / β < 1 / (β * (β - 1)) := inv_lt_switch_upper hβ₁ hβ₂
  have hcl_sub : closure (univoqueSet β) ⊆ Icc 0 (1 / (β - 1)) :=
    isClosed_Icc.closure_subset_iff.mpr (univoqueSet_subset_Icc hβ₁)
  have hexpand : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 / (β - 1) →
      Ioo u v ⊆ closure (univoqueSet β) →
      ∃ u' v' : ℝ, 0 ≤ u' ∧ u' < v' ∧ v' ≤ 1 / (β - 1) ∧
        v' - u' = β * (v - u) ∧ Ioo u' v' ⊆ closure (univoqueSet β) := by
    intro u v hu huv hv hsub
    have hdisj : v ≤ 1 / β ∨ 1 / (β * (β - 1)) ≤ u := by
      by_contra hnd; push Not at hnd
      let a' : ℝ := max u (1 / β)
      let b' : ℝ := min v (1 / (β * (β - 1)))
      have hab' : a' < b' := max_lt (lt_min huv hnd.2) (lt_min hnd.1 hsw_lt)
      let m : ℝ := (a' + b') / 2
      have hm_uv : m ∈ Ioo u v :=
        ⟨(le_max_left u (1 / β)).trans_lt (by dsimp [m]; linarith),
          (by dsimp [m]; linarith : m < b').trans_le (min_le_left v _)⟩
      have hm_sw : m ∈ Ioo (1 / β) (1 / (β * (β - 1))) :=
        ⟨(le_max_right u (1 / β)).trans_lt (by dsimp [m]; linarith),
          (by dsimp [m]; linarith : m < b').trans_le (min_le_right v _)⟩
      obtain ⟨y, ⟨_, hy_sw⟩, hyU⟩ := mem_closure_iff.mp (hsub hm_uv)
        (Ioo u v ∩ Ioo (1 / β) (1 / (β * (β - 1)))) (isOpen_Ioo.inter isOpen_Ioo) ⟨hm_uv, hm_sw⟩
      exact notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂.le ⟨hy_sw.1.le, hy_sw.2.le⟩ hyU
    rcases hdisj with hv_le | hu_ge
    · refine ⟨β * u, β * v, mul_nonneg hβ0.le hu, mul_lt_mul_of_pos_left huv hβ0,
        ((le_div_iff₀' hβ0).mp hv_le).trans hone_lt.le, by ring,
        fun z hz ↦ mem_closure_iff.mpr fun W hW hzW ↦ ?_⟩
      have hzx : z / β ∈ Ioo u v := ⟨(lt_div_iff₀' hβ0).mpr hz.1, (div_lt_iff₀' hβ0).mpr hz.2⟩
      obtain ⟨x, ⟨hx_uv, hxW⟩, hxU⟩ := mem_closure_iff.mp (hsub hzx)
        (Ioo u v ∩ (fun t ↦ β * t) ⁻¹' W) (isOpen_Ioo.inter (hW.preimage (by fun_prop)))
        ⟨hzx, by simpa [mul_div_cancel₀ z hβ0.ne'] using hzW⟩
      exact ⟨β * x, hxW, betaEval_mul_mem_univoqueSet hβ₁ (hx_uv.2.trans_le hv_le) hxU⟩
    · refine ⟨β * u - 1, β * v - 1, ?_, by linarith [mul_lt_mul_of_pos_left huv hβ0], ?_,
        by ring, fun z hz ↦ mem_closure_iff.mpr fun W hW hzW ↦ ?_⟩
      · linarith [(div_le_iff₀' hβ0).mp (hsw_lt.le.trans hu_ge)]
      · have h2 : β * v ≤ β / (β - 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hv hβ0.le
        have h3 : β / (β - 1) - 1 = 1 / (β - 1) := by field_simp [hβm1.ne']; ring
        linarith
      · have hzx : (z + 1) / β ∈ Ioo u v :=
          ⟨(lt_div_iff₀' hβ0).mpr (by linarith [hz.1]),
            (div_lt_iff₀' hβ0).mpr (by linarith [hz.2])⟩
        obtain ⟨x, ⟨hx_uv, hxW⟩, hxU⟩ := mem_closure_iff.mp (hsub hzx)
          (Ioo u v ∩ (fun t ↦ β * t - 1) ⁻¹' W) (isOpen_Ioo.inter (hW.preimage (by fun_prop)))
          ⟨hzx, by simpa [mul_div_cancel₀ (z + 1) hβ0.ne'] using hzW⟩
        exact ⟨β * x - 1, hxW,
          betaEval_mul_sub_one_mem_univoqueSet hβ₁ (hu_ge.trans_lt hx_uv.1) hxU⟩
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem_cl : ∀ y, |y - z| < ε → y ∈ closure (univoqueSet β) := fun y hy ↦
    interior_subset (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
  have hu₀ := hcl_sub (hmem_cl (z - ε / 2) (by
    rw [show z - ε / 2 - z = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  have hv₀ := hcl_sub (hmem_cl (z + ε / 2) (by
    rw [show z + ε / 2 - z = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  have hiter : ∀ n : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 / (β - 1) ∧
      v - u = β ^ n * ε ∧ Ioo u v ⊆ closure (univoqueSet β) := fun n ↦ by
    induction n with
    | zero =>
      exact ⟨z - ε / 2, z + ε / 2, hu₀.1, by linarith, hv₀.2, by ring,
        fun y hy ↦ hmem_cl y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩
    | succ n ih =>
      obtain ⟨u, v, hu, huv, hv, hlen, hsub⟩ := ih
      obtain ⟨u', v', hu', huv', hv', hlen', hsub'⟩ := hexpand u v hu huv hv hsub
      exact ⟨u', v', hu', huv', hv', by rw [hlen', hlen, pow_succ']; ring, hsub'⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ₁)
    ((1 / (β - 1) + 1) / ε)).exists
  obtain ⟨u, v, hu, _, hv, hlen, _⟩ := hiter n
  linarith [(div_le_iff₀ hε).mp hn]

private lemma one_lt_mul_sub_one_of_goldenRatio_lt {β : ℝ} (hβ : (1 + Real.sqrt 5) / 2 < β) :
    1 < β * (β - 1) := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma two_sub_div_lt_inv_of_goldenRatio_lt {β : ℝ} (hβ : (1 + Real.sqrt 5) / 2 < β) :
    (2 - β) / (β - 1) < 1 / β := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hquad := one_lt_mul_sub_one_of_goldenRatio_lt hβ
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma mapsTo_betaMap_univoqueSet_Icc_to_Ico {β : ℝ}
    (hβ₁ : (1 + Real.sqrt 5) / 2 < β) (hβ₂ : β < 2) :
    MapsTo (betaMap β) (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1)
      (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1) := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1lt : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hβm1 : 0 < β - 1 := by linarith
  have hlo_pos : 0 < (2 - β) / (β - 1) := div_pos (by linarith) hβm1
  rintro x ⟨hxU, hx_lo, hx_hi⟩
  have hor : x < 1 / β ∨ 1 / (β * (β - 1)) < x := by
    by_contra h; push Not at h
    exact notMem_univoqueSet_of_mem_Icc_switch h1lt hβ₂.le ⟨h.1, h.2⟩ hxU
  rcases hor with hlt | hgt
  · have hbx_lt : β * x < 1 := (lt_div_iff₀' hβ0).mp hlt
    have hx0 : 0 ≤ x := hlo_pos.le.trans hx_lo
    rw [betaMap_apply, Int.fract_eq_self.mpr ⟨mul_nonneg hβ0.le hx0, hbx_lt⟩]
    exact ⟨betaEval_mul_mem_univoqueSet h1lt hlt hxU,
      hx_lo.trans (le_mul_of_one_le_left hx0 h1lt.le), hbx_lt⟩
  · have h1_lt_bx : 1 < β * x := (div_lt_iff₀' hβ0).mp ((inv_lt_switch_upper h1lt hβ₂).trans hgt)
    have hbx_lt_2 : β * x < 2 := (mul_le_mul_of_nonneg_left hx_hi hβ0.le).trans_lt (by linarith)
    have hf : Int.fract (β * x) = β * x - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
    rw [betaMap_apply, hf]
    have hmul : 1 / (β - 1) < β * x := by
      have := mul_lt_mul_of_pos_left hgt hβ0
      rwa [show β * (1 / (β * (β - 1))) = 1 / (β - 1) by field_simp [hβ0.ne', hβm1.ne']] at this
    have hid : (2 - β) / (β - 1) = 1 / (β - 1) - 1 := by field_simp [hβm1.ne']; ring
    exact ⟨betaEval_mul_sub_one_mem_univoqueSet h1lt hgt hxU, by linarith, by linarith⟩

/-- For $(1 + \sqrt{5}) / 2 < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ is forward
invariant under `betaMap β`. -/
theorem mapsTo_betaMap_univoqueSet_inter_Icc {β : ℝ} (hβ₁ : (1 + Real.sqrt 5) / 2 < β)
    (hβ₂ : β < 2) :
    MapsTo (betaMap β) (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1)
      (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1) :=
  (mapsTo_betaMap_univoqueSet_Icc_to_Ico hβ₁ hβ₂).mono_right
    (inter_subset_inter_right _ Ico_subset_Icc_self)

/-- For $(1 + \sqrt{5}) / 2 < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$ is forward
invariant under `betaMap β`. -/
theorem mapsTo_betaMap_univoqueSet_inter_Ico {β : ℝ} (hβ₁ : (1 + Real.sqrt 5) / 2 < β)
    (hβ₂ : β < 2) :
    MapsTo (betaMap β) (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1)
      (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1) :=
  (mapsTo_betaMap_univoqueSet_Icc_to_Ico hβ₁ hβ₂).mono_left
    (inter_subset_inter_right _ Ico_subset_Icc_self)

end UnivoqueSet

/-! ### Lebesgue nullness of nowhere dense `betaMap`-invariant sets -/

section NullNowhereDenseInvariant

private lemma measurableSet_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ) :
    MeasurableSet (betaCylinder β n w) := by
  rcases (betaCylinder β n w).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact MeasurableSet.empty
  · obtain ⟨a, _, m, _, hC, _, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ n w hne
    rw [hC]; exact measurableSet_Ico

private lemma volume_betaCylinder_inter_le_of_disjoint_Ioo {β u v : ℝ} (hβ : 1 < β)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) {A : Set ℝ} (hA_inv : MapsTo (betaMap β) A A)
    (hdisj : Disjoint (Ioo u v) A) (n : ℕ) (w : Fin n → ℕ) :
    volume (betaCylinder β n w ∩ A) ≤
      ENNReal.ofReal (1 - (v - u) / β) * volume (betaCylinder β n w) := by
  classical
  rcases (betaCylinder β n w).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨a, _, m, _, hC, haff, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ0 n w hne
  let y : ℝ := upperBetaOrbit β m
  have hy : y ∈ Ioc 0 1 := upperBetaOrbit_mem_Ioc hβ0 m
  have hex : ∃ j : ℕ, 1 / β < β ^ j * y := by
    obtain ⟨j, hj⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ)
      ((1 / β + 1) / y)).exists
    exact ⟨j, by linarith [(div_le_iff₀ hy.1).mp hj]⟩
  let j : ℕ := Nat.find hex
  have hj_gt : 1 / β < β ^ j * y := Nat.find_spec hex
  have hj_le : ∀ i ≤ j, β ^ i * y ≤ 1 := fun i hi ↦ by
    rcases i with _ | k
    · simpa using hy.2
    · have hmin : β ^ k * y ≤ 1 / β := not_lt.mp (Nat.find_min hex (by omega))
      calc
        β ^ (k + 1) * y = β * (β ^ k * y) := by rw [pow_succ']; ring
        _ ≤ β * (1 / β) := mul_le_mul_of_nonneg_left hmin hβ0.le
        _ = 1 := mul_one_div_cancel hβ0.ne'
  have hj_iter : ∀ i ≤ j, ∀ z ∈ Ico 0 y, (betaMap β)^[i] z = β ^ i * z := fun i hi ↦ by
    induction i with
    | zero => intro z _; simp
    | succ i ih =>
      intro z hz
      rw [Function.iterate_succ_apply', ih (by omega) z hz, betaMap_apply, ← mul_assoc, ← pow_succ']
      exact Int.fract_eq_self.mpr ⟨mul_nonneg (pow_nonneg hβ0.le (i + 1)) hz.1,
        (mul_lt_mul_of_pos_left hz.2 (pow_pos hβ0 (i + 1))).trans_le (hj_le (i + 1) hi)⟩
  let N : ℕ := 1 + j + n
  have hN_pos : 0 < β ^ N := pow_pos hβ0 N
  let H : Set ℝ := Ioo (a + u / β ^ N) (a + v / β ^ N)
  have h1lt : 1 < β ^ (1 + j) * y := by
    have := (div_lt_iff₀' hβ0).mp hj_gt
    rwa [← mul_assoc, ← pow_succ', Nat.add_comm] at this
  have hv_lt_y : v / β ^ N < y / β ^ n := by
    rw [show N = (1 + j) + n from rfl, pow_add, ← div_div]
    exact div_lt_div_of_pos_right ((div_lt_iff₀' (pow_pos hβ0 (1 + j))).mpr (hv.trans h1lt))
      (pow_pos hβ0 n)
  have hH_sub : H ⊆ betaCylinder β n w := by
    rw [hC]
    exact fun x hx ↦ ⟨le_of_lt (by linarith [hx.1, div_pos hu hN_pos]),
      by linarith [hx.2, hv_lt_y]⟩
  have hH_disj : Disjoint H A := disjoint_left.mpr fun x hxH hxA ↦ by
    have hxC : x ∈ betaCylinder β n w := hH_sub hxH
    let z : ℝ := β ^ n * (x - a)
    have hz_mem : z ∈ Ico 0 y := by
      rw [hC] at hxC
      exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hxC.1),
        (lt_div_iff₀' (pow_pos hβ0 n)).mp (by linarith [hxC.2])⟩
    have hscale : β * (β ^ j * z) = β ^ N * (x - a) := by
      dsimp [z, N]; rw [pow_add, pow_add, pow_one]; ring
    have hscale_mem : β ^ N * (x - a) ∈ Ioo u v :=
      ⟨(div_lt_iff₀' hN_pos).mp (by linarith [hxH.1]),
        (lt_div_iff₀' hN_pos).mp (by linarith [hxH.2])⟩
    have hitN : (betaMap β)^[N] x = β ^ N * (x - a) := by
      conv_lhs => rw [show N = 1 + (j + n) by omega]
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
        haff x hxC, hj_iter j le_rfl z hz_mem, betaMap_apply, hscale]
      exact Int.fract_eq_self.mpr ⟨hu.le.trans hscale_mem.1.le, hscale_mem.2.trans hv⟩
    exact disjoint_left.mp hdisj (hitN ▸ hscale_mem) ((hA_inv.iterate N) hxA)
  have hCA_sub : betaCylinder β n w ∩ A ⊆ betaCylinder β n w \ H :=
    fun x ⟨hxC, hxA⟩ ↦ ⟨hxC, fun hxH ↦ disjoint_left.mp hH_disj hxH hxA⟩
  have hvolC : volume (betaCylinder β n w) = ENNReal.ofReal (y / β ^ n) := by
    rw [hC, Real.volume_Ico, add_sub_cancel_left]
  have hvolH : volume H = ENNReal.ofReal ((v - u) / β ^ N) := by
    dsimp [H]; rw [Real.volume_Ioo]; congr 1; ring
  have hdiff : volume (betaCylinder β n w \ H) =
      ENNReal.ofReal (y / β ^ n - (v - u) / β ^ N) := by
    rw [measure_sdiff hH_sub measurableSet_Ioo.nullMeasurableSet
      (by rw [hvolH]; exact ENNReal.ofReal_ne_top), hvolC, hvolH,
      ← ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.mpr huv.le) hN_pos.le)]
  refine (measure_mono hCA_sub).trans ?_
  rw [hdiff, hvolC, ← ENNReal.ofReal_mul
    (by linarith [(div_lt_one hβ0).mpr (by linarith : v - u < β)])]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy_le : y / β ^ n ≤ 1 / β ^ (j + n) := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀' (pow_pos hβ0 j)).mpr (hj_le j le_rfl))
      (by positivity)
  have hhole : ((v - u) / β) * (y / β ^ n) ≤ (v - u) / β ^ N := by
    calc
      ((v - u) / β) * (y / β ^ n) ≤ ((v - u) / β) * (1 / β ^ (j + n)) :=
        mul_le_mul_of_nonneg_left hy_le (div_nonneg (sub_nonneg.mpr huv.le) hβ0.le)
      _ = (v - u) / β ^ N := by
        rw [div_mul_div_comm, mul_one, ← pow_succ', show j + n + 1 = N by omega]
  linarith

/-- Every nowhere dense subset $A \subseteq [0, 1)$ forward invariant under `betaMap β`
($\beta > 1$) has Lebesgue outer measure zero. -/
theorem volume_eq_zero_of_isNowhereDense_of_mapsTo_betaMap {β : ℝ} (hβ : 1 < β) {A : Set ℝ}
    (hA_sub : A ⊆ Ico 0 1) (hA_nd : IsNowhereDense A) (hA_inv : MapsTo (betaMap β) A A) :
    volume A = 0 := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hnot_sub : ¬ Ioo (0 : ℝ) 1 ⊆ closure A := fun hsub ↦ by
    have hmem : (1 / 2 : ℝ) ∈ interior (closure A) :=
      mem_interior.mpr ⟨Ioo 0 1, hsub, isOpen_Ioo, by norm_num⟩
    have hemp : interior (closure A) = ∅ := hA_nd
    rw [hemp] at hmem; exact hmem
  obtain ⟨x₀, hx₀I, hx₀cl⟩ := not_subset.mp hnot_sub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl.inter isOpen_Ioo)
    x₀ ⟨hx₀cl, hx₀I⟩
  let u : ℝ := x₀ - r / 2
  let v : ℝ := x₀ + r / 2
  have hu_mem : u ∈ (closure A)ᶜ ∩ Ioo 0 1 := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show u - x₀ = -(r / 2) by dsimp [u]; ring, abs_neg,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hv_mem : v ∈ (closure A)ᶜ ∩ Ioo 0 1 := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, show v - x₀ = r / 2 by dsimp [v]; ring,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have huv : u < v := by dsimp [u, v]; linarith
  have hdisj : Disjoint (Ioo u v) A := disjoint_left.mpr fun y hy hyA ↦
    (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact
      ⟨by dsimp [u] at hy; linarith [hy.1], by dsimp [v] at hy; linarith [hy.2]⟩)).1
      (subset_closure hyA)
  let δ : ℝ := (v - u) / β
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr huv) hβ0
  have hδ_lt : δ < 1 := (div_lt_one hβ0).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
  have hcov_le : ∀ U : Set ℝ, IsOpen U → A ⊆ U →
      volume A ≤ ENNReal.ofReal (1 - δ) * volume U := by
    intro U hU hAU
    let IsMin (p : Σ n : ℕ, Fin n → ℕ) : Prop :=
      betaCylinder β p.1 p.2 ⊆ U ∧
        ∀ m (hm : m < p.1), ¬ betaCylinder β m (fun i ↦ p.2 ⟨i.val, i.isLt.trans hm⟩) ⊆ U
    let ℐ := {p : Σ n : ℕ, Fin n → ℕ // IsMin p}
    have hdisj_min : Pairwise (Function.onFun Disjoint
        (fun p : ℐ ↦ betaCylinder β p.val.1 p.val.2)) := by
      have haux : ∀ (p q : ℐ), p.val.1 ≤ q.val.1 → p ≠ q →
          Disjoint (betaCylinder β p.val.1 p.val.2) (betaCylinder β q.val.1 q.val.2) := by
        intro p q hpq hne
        let q_pre : Fin p.val.1 → ℕ := fun i ↦ q.val.2 ⟨i.val, i.isLt.trans_le hpq⟩
        have hsub_pre : betaCylinder β q.val.1 q.val.2 ⊆ betaCylinder β p.val.1 q_pre :=
          fun x hx ↦ ⟨hx.1, fun i ↦ hx.2 ⟨i.val, i.isLt.trans_le hpq⟩⟩
        by_cases hw : p.val.2 = q_pre
        · rcases hpq.lt_or_eq with hlt | heq
          · have hsub' : betaCylinder β p.val.1
              (fun i ↦ q.val.2 ⟨i.val, i.isLt.trans hlt⟩) ⊆ U := by
              have : (fun i : Fin p.val.1 ↦ q.val.2 ⟨i.val, i.isLt.trans hlt⟩) = p.val.2 := hw.symm
              exact this ▸ p.property.1
            exact (q.property.2 p.val.1 hlt hsub').elim
          · refine (hne (Subtype.ext ?_)).elim
            rcases p with ⟨⟨np, wp⟩, _⟩; rcases q with ⟨⟨nq, wq⟩, _⟩
            dsimp at heq hw; subst heq; exact Sigma.ext rfl (heq_of_eq hw)
        · exact (pairwise_disjoint_betaCylinder β p.val.1 hw).mono_right hsub_pre
      intro p q hne
      exact (le_total p.val.1 q.val.1).elim (fun h ↦ haux p q h hne)
        fun h ↦ (haux q p h hne.symm).symm
    have hA_cov : A ⊆ ⋃ p : ℐ, betaCylinder β p.val.1 p.val.2 := fun x hxA ↦ by
      have hxI : x ∈ Ico 0 1 := hA_sub hxA
      obtain ⟨ε, hε, hballx⟩ := Metric.isOpen_iff.mp hU x (hAU hxA)
      let word (n : ℕ) : Fin n → ℕ := fun i ↦ ⌊β * (betaMap β)^[i.val] x⌋₊
      have hmem_word : ∀ n : ℕ, x ∈ betaCylinder β n (word n) := fun n ↦ ⟨hxI, fun i ↦ by
        have hm : (betaMap β)^[i.val] x ∈ Ico 0 1 := ((mapsTo_betaMap_Ico β).iterate i.val) hxI
        rw [betaBranch_of_pos hβ0]
        exact ⟨(div_le_iff₀' hβ0).mpr (Nat.floor_le (mul_nonneg hβ0.le hm.1)),
          lt_min ((lt_div_iff₀' hβ0).mpr (Nat.lt_floor_add_one _)) hm.2⟩⟩
      have hex_n : ∃ n : ℕ, betaCylinder β n (word n) ⊆ U := by
        obtain ⟨N₀, hN₀⟩ := (tendsto_atTop'.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity) ((div_lt_one hβ0).mpr hβ))) (Iio ε) (Iio_mem_nhds hε)
        refine ⟨N₀, fun z hz ↦ hballx ?_⟩
        rw [Metric.mem_ball]
        exact (Metric.dist_le_diam_of_mem
          ((Metric.isBounded_Icc (0 : ℝ) 1).subset
            ((betaCylinder_subset_Ico β N₀ _).trans Ico_subset_Icc_self))
          hz (hmem_word N₀)).trans_lt ((diam_betaCylinder_le hβ0 N₀ _).trans_lt (hN₀ N₀ le_rfl))
      exact mem_iUnion.mpr ⟨⟨⟨Nat.find hex_n, word (Nat.find hex_n)⟩, Nat.find_spec hex_n,
        fun m hm ↦ Nat.find_min hex_n hm⟩, hmem_word _⟩
    have hA_eq : A = ⋃ p : ℐ, (betaCylinder β p.val.1 p.val.2 ∩ A) :=
      Subset.antisymm (fun x hx ↦ let ⟨p, hp⟩ := mem_iUnion.mp (hA_cov hx); mem_iUnion.mpr
        ⟨p, hp, hx⟩) (iUnion_subset fun _ ↦ inter_subset_right)
    calc
      volume A = volume (⋃ p : ℐ, (betaCylinder β p.val.1 p.val.2 ∩ A)) := by rw [← hA_eq]
      _ ≤ ∑' p : ℐ, volume (betaCylinder β p.val.1 p.val.2 ∩ A) := measure_iUnion_le _
      _ ≤ ∑' p : ℐ, ENNReal.ofReal (1 - δ) * volume (betaCylinder β p.val.1 p.val.2) :=
        tsum_le_tsum fun p ↦ volume_betaCylinder_inter_le_of_disjoint_Ioo hβ
          hu_mem.2.1 huv hv_mem.2.2 hA_inv hdisj p.val.1 p.val.2
      _ = ENNReal.ofReal (1 - δ) * ∑' p : ℐ, volume (betaCylinder β p.val.1 p.val.2) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 - δ) * volume (⋃ p : ℐ, betaCylinder β p.val.1 p.val.2) := by
        rw [measure_iUnion hdisj_min fun p ↦ measurableSet_betaCylinder hβ0 p.val.1 p.val.2]
      _ ≤ ENNReal.ofReal (1 - δ) * volume U :=
        mul_le_mul_right (measure_mono (iUnion_subset fun p ↦ p.property.1)) _
  by_contra hA_ne
  have hA_le_one : volume A ≤ 1 :=
    (measure_mono hA_sub).trans_eq (by simp [Real.volume_Ico])
  have hA_lt_top : volume A < ⊤ := hA_le_one.trans_lt ENNReal.one_lt_top
  let a : ℝ := (volume A).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hA_ne hA_lt_top.ne
  have hvolA : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA_lt_top.ne).symm
  let ε : ℝ := δ * a / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hAU, hU_open, hU_vol⟩ := A.exists_isOpen_le_add volume
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hchain : ENNReal.ofReal a ≤ ENNReal.ofReal ((1 - δ) * (a + ε)) := calc
    ENNReal.ofReal a = volume A := hvolA.symm
    _ ≤ ENNReal.ofReal (1 - δ) * volume U := hcov_le U hU_open hAU
    _ ≤ ENNReal.ofReal (1 - δ) * (volume A + ENNReal.ofReal ε) := mul_le_mul_right hU_vol _
    _ = ENNReal.ofReal ((1 - δ) * (a + ε)) := by
      rw [hvolA, ← ENNReal.ofReal_add ha_pos.le hε_pos.le, ← ENNReal.ofReal_mul (by linarith)]
  have hreal : a ≤ (1 - δ) * (a + ε) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by positivity))).mp hchain
  have hδa : 0 < δ * a := mul_pos hδ_pos ha_pos
  dsimp [ε] at hreal
  nlinarith

private lemma mapsTo_betaMap_univoqueSet_inter_Ico_zero_one {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    MapsTo (betaMap β) (univoqueSet β ∩ Ico 0 1) (univoqueSet β ∩ Ico 0 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  rintro x ⟨hxU, hx0, hx1⟩
  have hor : x < 1 / β ∨ 1 / (β * (β - 1)) < x := by
    by_contra h; push Not at h
    exact notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂.le ⟨h.1, h.2⟩ hxU
  rcases hor with hlt | hgt
  · have hbx_lt : β * x < 1 := (lt_div_iff₀' hβ0).mp hlt
    rw [betaMap_apply, Int.fract_eq_self.mpr ⟨mul_nonneg hβ0.le hx0, hbx_lt⟩]
    exact ⟨betaEval_mul_mem_univoqueSet hβ₁ hlt hxU, mul_nonneg hβ0.le hx0, hbx_lt⟩
  · have h1_lt : 1 < β * x := (div_lt_iff₀' hβ0).mp ((inv_lt_switch_upper hβ₁ hβ₂).trans hgt)
    have hlt_2 : β * x < 2 := (mul_lt_mul_of_pos_left hx1 hβ0).trans (by linarith)
    have hf : Int.fract (β * x) = β * x - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
    rw [betaMap_apply, hf]
    exact ⟨betaEval_mul_sub_one_mem_univoqueSet hβ₁ hgt hxU, by linarith, by linarith⟩

/-- For $1 < \beta < 2$, the entire univoque set $U_\beta$ has Lebesgue measure zero. -/
theorem volume_univoqueSet_eq_zero {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    volume (univoqueSet β) = 0 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ₁
  let A₀ : Set ℝ := univoqueSet β ∩ Ico 0 1
  have hA₀_null : volume A₀ = 0 := volume_eq_zero_of_isNowhereDense_of_mapsTo_betaMap hβ₁
    inter_subset_right ((isNowhereDense_univoqueSet hβ₁ hβ₂).mono inter_subset_left)
    (mapsTo_betaMap_univoqueSet_inter_Ico_zero_one hβ₁ hβ₂)
  let affPre (p : Σ k : ℕ, Fin k → Fin 2) : Set ℝ :=
    (fun x ↦ -(∑ j : Fin p.1, (p.2 j : ℝ) / β ^ (j.val + 1)) + x) ⁻¹'
      ((fun z ↦ β ^ p.1 * z) ⁻¹' A₀)
  have hsub : univoqueSet β ⊆ {1 / (β - 1)} ∪ ⋃ p : Σ k : ℕ, Fin k → Fin 2, affPre p := by
    rintro x ⟨a, rfl, ha⟩
    by_cases hall1 : ∀ k : ℕ, a k = 1
    · refine .inl (mem_singleton_iff.mpr ?_)
      have heq : a = fun _ ↦ 1 := funext hall1
      rw [heq, betaEval_def, ← tsum_inv_pow_succ hβ₁]; simp
    · push Not at hall1
      obtain ⟨k, hk⟩ := hall1
      have hak0 : a k = 0 := by
        rcases fin_two_eq_zero_or_one (a k) with h0 | h1
        · exact h0
        · exact (hk h1).elim
      let tl : ℕ → Fin 2 := fun i ↦ a (k + i)
      have htlU : betaEval β tl ∈ univoqueSet β := by
        refine ⟨tl, rfl, fun b hb ↦ ?_⟩
        dsimp only at hb
        let c : ℕ → Fin 2 := fun j ↦ if j < k then a j else b (j - k)
        have hc_eq : betaEval β c = betaEval β a := by
          rw [betaEval_eq_sum_add_tail hβ₁ c k, betaEval_eq_sum_add_tail hβ₁ a k]
          have hs : (∑ j ∈ Finset.range k, (c j : ℝ) / β ^ (j + 1)) =
              ∑ j ∈ Finset.range k, (a j : ℝ) / β ^ (j + 1) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [c, Finset.mem_range.mp hj]
          have hct : (fun i ↦ c (k + i)) = b := funext fun i ↦ by simp [c]
          rw [hs, hct, hb]
        have hca := ha c hc_eq
        exact funext fun i ↦ by have hi := congrFun hca (k + i); simpa [c, tl] using hi
      have htl_lt : betaEval β tl < 1 := by
        have hsh := betaEval_shift hβ₁ tl
        have ht0 : tl 0 = 0 := by simpa [tl] using hak0
        rw [ht0] at hsh; simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hsh
        have hle : betaEval β tl ≤ 1 / (β * (β - 1)) := by
          have := (le_div_iff₀' hβ0).mpr
            (by linarith [(betaEval_mem_Icc hβ₁ (fun i ↦ tl (i + 1))).2] :
              β * betaEval β tl ≤ 1 / (β - 1))
          rwa [div_div, mul_comm (β - 1) β] at this
        have hlt_inv : betaEval β tl < 1 / β := by
          by_contra hge; push Not at hge
          exact notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂.le ⟨hge, hle⟩ htlU
        exact hlt_inv.trans ((div_lt_one hβ0).mpr hβ₁)
      refine .inr (mem_iUnion.mpr ⟨⟨k, fun j ↦ a j.val⟩, ?_⟩)
      dsimp only [affPre]
      rw [mem_preimage, mem_preimage, betaEval_eq_sum_add_tail hβ₁ a k,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ (a j : ℝ) / β ^ (j + 1)) k, neg_add_cancel_left,
        mul_div_cancel₀ _ (pow_ne_zero k hβ0.ne')]
      exact ⟨htlU, betaEval_nonneg hβ0.le tl, htl_lt⟩
  refine measure_mono_null hsub (measure_union_null Real.volume_singleton ?_)
  refine measure_iUnion_null fun p ↦ ?_
  dsimp [affPre]
  rw [measure_preimage_add, Real.volume_preimage_mul_left (pow_ne_zero p.1 hβ0.ne'),
    hA₀_null, mul_zero]

/-- For $1 < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$ has Lebesgue measure zero. -/
theorem volume_univoqueSet_inter_Ico_eq_zero {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    volume (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1) = 0 :=
  measure_mono_null inter_subset_left (volume_univoqueSet_eq_zero hβ₁ hβ₂)

/-- For $1 < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ has Lebesgue measure zero. -/
theorem volume_univoqueSet_inter_Icc_eq_zero {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    volume (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1) = 0 :=
  measure_mono_null inter_subset_left (volume_univoqueSet_eq_zero hβ₁ hβ₂)

end NullNowhereDenseInvariant

/-! ### Thue–Morse shift inequalities and the Komornik–Loreti constant $\beta_*$ -/

section ThueMorseAndKomornikLoreti

/-- `Fin 2`-valued Thue–Morse digit sequence `n ↦ if TauCeti.thueMorse n then 1 else 0`. -/
def thueMorseDigit (n : ℕ) : Fin 2 := if TauCeti.thueMorse n then 1 else 0

theorem thueMorseDigit_def (n : ℕ) :
    thueMorseDigit n = if TauCeti.thueMorse n then 1 else 0 := by rfl

@[simp, grind =] theorem thueMorseDigit_zero : thueMorseDigit 0 = 0 := by simp [thueMorseDigit_def]

@[simp, grind =] theorem thueMorseDigit_one : thueMorseDigit 1 = 1 := by simp [thueMorseDigit_def]

@[simp, grind =] theorem thueMorseDigit_two_mul (n : ℕ) :
    thueMorseDigit (2 * n) = thueMorseDigit n := by simp [thueMorseDigit_def]

@[simp, grind =] theorem thueMorseDigit_two_mul_add_one (n : ℕ) :
    thueMorseDigit (2 * n + 1) = flipDigit (thueMorseDigit n) := by
  rw [thueMorseDigit_def, thueMorseDigit_def, TauCeti.thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse n <;> rfl

/-- Multiplying the index by $2^m$ preserves `thueMorseDigit`. -/
theorem thueMorseDigit_two_pow_mul (m n : ℕ) :
    thueMorseDigit (2 ^ m * n) = thueMorseDigit n := by
  rw [thueMorseDigit_def, thueMorseDigit_def, TauCeti.thueMorse_two_pow_mul]

/-- Adding a leading $2^m$ bit above $r < 2^m$ complements `thueMorseDigit r`. -/
theorem thueMorseDigit_two_pow_add {m r : ℕ} (hr : r < 2 ^ m) :
    thueMorseDigit (2 ^ m + r) = flipDigit (thueMorseDigit r) := by
  rw [thueMorseDigit_def, thueMorseDigit_def, TauCeti.thueMorse_two_pow_add hr]
  cases TauCeti.thueMorse r <;> rfl

@[simp, grind =] theorem thueMorseDigit_two_pow (m : ℕ) : thueMorseDigit (2 ^ m) = 1 := by
  simp [thueMorseDigit_def]

private lemma thueMorseDigit_two_eq_one : thueMorseDigit 2 = 1 := by
  simpa using thueMorseDigit_two_pow 1

private lemma thueMorseDigit_three_eq_zero : thueMorseDigit 3 = 0 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, thueMorseDigit_two_mul_add_one, thueMorseDigit_one,
    flipDigit_one]

/-- The shifted Thue–Morse digit sequence `n ↦ thueMorseDigit (n + 1)` (starting at index $1$). -/
def thueMorseShiftDigits (n : ℕ) : Fin 2 := thueMorseDigit (n + 1)

theorem thueMorseShiftDigits_def (n : ℕ) :
    thueMorseShiftDigits n = thueMorseDigit (n + 1) := by rfl

@[simp, grind =] theorem thueMorseShiftDigits_apply (n : ℕ) :
    thueMorseShiftDigits n = thueMorseDigit (n + 1) := by rfl

/-- Strict lexicographic shift inequality for `thueMorseDigit`: every positive shift $k \ge 1$ of
`thueMorseShiftDigits` is strictly lexicographically smaller than `thueMorseShiftDigits`. -/
theorem exists_lt_thueMorseShiftDigits_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ j : ℕ, (∀ i < j, thueMorseDigit (k + 1 + i) = thueMorseDigit (i + 1)) ∧
      thueMorseDigit (k + 1 + j) < thueMorseDigit (j + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases fin_two_eq_zero_or_one (thueMorseDigit m) with hm0 | hm_one
      · obtain ⟨s₀, hs_eq, hs_lt⟩ := ih m (by omega) (by omega)
        refine ⟨2 * s₀ + 1, fun i hi ↦ ?_, ?_⟩
        · rcases i with _ | r
          · simp [hm0]
          · rcases Nat.even_or_odd' r with ⟨u, rfl | rfl⟩
            · rw [show 2 * m + 1 + (2 * u + 1) = 2 * (m + 1 + u) by omega,
                show 2 * u + 1 + 1 = 2 * (u + 1) by omega,
                thueMorseDigit_two_mul, thueMorseDigit_two_mul, hs_eq u (by omega)]
            · rw [show 2 * m + 1 + (2 * u + 1 + 1) = 2 * (m + 1 + u) + 1 by omega,
                show 2 * u + 1 + 1 + 1 = 2 * (u + 1) + 1 by omega,
                thueMorseDigit_two_mul_add_one, thueMorseDigit_two_mul_add_one, hs_eq u (by omega)]
        · rw [show 2 * m + 1 + (2 * s₀ + 1) = 2 * (m + 1 + s₀) by omega,
            show 2 * s₀ + 1 + 1 = 2 * (s₀ + 1) by omega,
            thueMorseDigit_two_mul, thueMorseDigit_two_mul]
          exact hs_lt
      · refine ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [Nat.add_zero, thueMorseDigit_two_mul_add_one, hm_one, flipDigit_one,
          thueMorseDigit_one]; decide
    · rcases fin_two_eq_zero_or_one (thueMorseDigit (m + 1)) with hd0 | hd1
      · refine ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, thueMorseDigit_two_mul, hd0,
          thueMorseDigit_one]; decide
      · refine ⟨1, fun i hi ↦ ?_, ?_⟩
        · obtain rfl : i = 0 := by omega
          rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, thueMorseDigit_two_mul, hd1,
            thueMorseDigit_one]
        · rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
            thueMorseDigit_two_mul_add_one, hd1, flipDigit_one, thueMorseDigit_two_eq_one]; decide

/-- Strict lexicographic complement-shift inequality: every shift $k \ge 0$ of the complemented
sequence `n ↦ flipDigit (thueMorseDigit (n + 1))` is strictly lexicographically smaller than
`thueMorseShiftDigits`. -/
theorem exists_flip_lt_thueMorseShiftDigits (k : ℕ) :
    ∃ j : ℕ, (∀ i < j, flipDigit (thueMorseDigit (k + 1 + i)) = thueMorseDigit (i + 1)) ∧
      flipDigit (thueMorseDigit (k + 1 + j)) < thueMorseDigit (j + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, by simp⟩
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases fin_two_eq_zero_or_one (thueMorseDigit m) with hm0 | hm1
      · refine ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [Nat.add_zero, thueMorseDigit_two_mul_add_one, flipDigit_flipDigit, hm0,
          thueMorseDigit_one]; decide
      · obtain ⟨s₀, hs_eq, hs_lt⟩ := ih m (by omega)
        refine ⟨2 * s₀ + 1, fun i hi ↦ ?_, ?_⟩
        · rcases i with _ | r
          · simp [hm1]
          · rcases Nat.even_or_odd' r with ⟨u, rfl | rfl⟩
            · rw [show 2 * m + 1 + (2 * u + 1) = 2 * (m + 1 + u) by omega,
                show 2 * u + 1 + 1 = 2 * (u + 1) by omega,
                thueMorseDigit_two_mul, thueMorseDigit_two_mul, hs_eq u (by omega)]
            · rw [show 2 * m + 1 + (2 * u + 1 + 1) = 2 * (m + 1 + u) + 1 by omega,
                show 2 * u + 1 + 1 + 1 = 2 * (u + 1) + 1 by omega,
                thueMorseDigit_two_mul_add_one, flipDigit_flipDigit,
                thueMorseDigit_two_mul_add_one, ← flipDigit_eq_iff, hs_eq u (by omega)]
        · rw [show 2 * m + 1 + (2 * s₀ + 1) = 2 * (m + 1 + s₀) by omega,
            show 2 * s₀ + 1 + 1 = 2 * (s₀ + 1) by omega,
            thueMorseDigit_two_mul, thueMorseDigit_two_mul]
          exact hs_lt
    · rcases fin_two_eq_zero_or_one (thueMorseDigit (m + 1)) with hd0 | hd1
      · refine ⟨1, fun i hi ↦ ?_, ?_⟩
        · obtain rfl : i = 0 := by omega
          rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, thueMorseDigit_two_mul, hd0,
            flipDigit_zero, thueMorseDigit_one]
        · rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
            thueMorseDigit_two_mul_add_one, flipDigit_flipDigit, hd0,
            thueMorseDigit_two_eq_one]; decide
      · refine ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, thueMorseDigit_two_mul, hd1,
          flipDigit_one, thueMorseDigit_one]; decide

private lemma betaEval_antitoneOn (a : ℕ → Fin 2) :
    AntitoneOn (fun β ↦ betaEval β a) (Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have h1 : 1 < β₁ := hβ₁
  have hβ₁0 : 0 < β₁ := zero_lt_one.trans h1
  refine (summable_betaEval_term hβ₂ a).tsum_le_tsum (fun n ↦ ?_) (summable_betaEval_term h1 a)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hβ₁0 (n + 1))
    (pow_le_pow_left₀ hβ₁0.le hle (n + 1))

private lemma strictAntiOn_betaEval_thueMorseShiftDigits :
    StrictAntiOn (fun β ↦ betaEval β thueMorseShiftDigits) (Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : 1 < β₁ := hβ₁
  have h2 : 1 < β₂ := hβ₂
  have hβ₁0 : 0 < β₁ := zero_lt_one.trans h1
  have hβ₂0 : 0 < β₂ := zero_lt_one.trans h2
  let tl : ℕ → Fin 2 := fun i ↦ thueMorseShiftDigits (i + 1)
  have h0 : (thueMorseShiftDigits 0 : ℝ) = 1 := by simp
  have hs1 := betaEval_shift h1 thueMorseShiftDigits
  have hs2 := betaEval_shift h2 thueMorseShiftDigits
  rw [h0] at hs1 hs2
  have heq1 : betaEval β₁ thueMorseShiftDigits = (1 + betaEval β₁ tl) / β₁ := by
    change _ = (1 + betaEval β₁ (fun i ↦ thueMorseShiftDigits (i + 1))) / β₁
    field_simp [hβ₁0.ne']; linarith
  have heq2 : betaEval β₂ thueMorseShiftDigits = (1 + betaEval β₂ tl) / β₂ := by
    change _ = (1 + betaEval β₂ (fun i ↦ thueMorseShiftDigits (i + 1))) / β₂
    field_simp [hβ₂0.ne']; linarith
  dsimp only
  rw [heq1, heq2]
  have htl_le : 1 + betaEval β₂ tl ≤ 1 + betaEval β₁ tl :=
    add_le_add_right (betaEval_antitoneOn tl hβ₁ hβ₂ hlt.le) 1
  exact (div_le_div_of_nonneg_right htl_le hβ₂0.le).trans_lt
    (div_lt_div_of_pos_left (by linarith [betaEval_nonneg hβ₁0.le tl]) hβ₁0 hlt)

private lemma continuousOn_betaEval_Ici {β₀ : ℝ} (hβ₀ : 1 < β₀) (a : ℕ → Fin 2) :
    ContinuousOn (fun β ↦ betaEval β a) (Ici β₀) := by
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀
  refine continuousOn_tsum (fun n ↦ ?_) (summable_inv_pow_succ hβ₀) (fun n β hβ ↦ ?_)
  · exact continuousOn_const.div (continuousOn_id.pow (n + 1)) fun β hβ ↦
      pow_ne_zero (n + 1) (hβ₀_pos.trans_le hβ).ne'
  · have hβ_pos : 0 < β := hβ₀_pos.trans_le hβ
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_pos hβ_pos (n + 1)).le)]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (a n).isLt)
      (pow_pos hβ_pos (n + 1)).le).trans (div_le_div_of_nonneg_left zero_le_one
      (pow_pos hβ₀_pos (n + 1)) (pow_le_pow_left₀ hβ₀_pos.le hβ (n + 1)))

private lemma one_lt_betaEval_goldenRatio_thueMorseShiftDigits :
    1 < betaEval ((1 + Real.sqrt 5) / 2) thueMorseShiftDigits := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ1 : 1 < φ := by dsimp [φ]; linarith
  have hφ0 : 0 < φ := by linarith
  have hφ_eq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hdecomp := betaEval_eq_sum_add_tail hφ1 thueMorseShiftDigits 4
  have htail_nn : 0 ≤ betaEval φ (fun i ↦ thueMorseShiftDigits (4 + i)) / φ ^ 4 :=
    div_nonneg (betaEval_nonneg hφ0.le _) (pow_nonneg hφ0.le 4)
  have s0 : (thueMorseShiftDigits 0 : ℝ) = 1 := by simp
  have s1 : (thueMorseShiftDigits 1 : ℝ) = 1 := by
    rw [thueMorseShiftDigits_apply, thueMorseDigit_two_eq_one]; simp
  have s2 : (thueMorseShiftDigits 2 : ℝ) = 0 := by
    rw [thueMorseShiftDigits_apply, thueMorseDigit_three_eq_zero]; simp
  have s3 : (thueMorseShiftDigits 3 : ℝ) = 1 := by
    rw [thueMorseShiftDigits_apply, show (3 + 1 : ℕ) = 2 ^ 2 from rfl, thueMorseDigit_two_pow]
    simp
  have hsum4 : (∑ j ∈ Finset.range 4, (thueMorseShiftDigits j : ℝ) / φ ^ (j + 1)) =
      1 + 1 / φ ^ 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, s0, s1, s2, s3]
    have h12 : (1 : ℝ) / φ ^ (0 + 1) + 1 / φ ^ (1 + 1) = 1 := calc
      (1 : ℝ) / φ ^ (0 + 1) + 1 / φ ^ (1 + 1) = (φ + 1) / φ ^ 2 := by
        simp only [zero_add, pow_one, sq]; field_simp [hφ0.ne']; ring
      _ = 1 := by rw [← hφ_eq, div_self (pow_ne_zero 2 hφ0.ne')]
    rw [h12, zero_div, add_zero]
  have hpos4 : 0 < (1 : ℝ) / φ ^ 4 := by positivity
  linarith

private lemma betaEval_two_thueMorseShiftDigits_lt_one :
    betaEval 2 thueMorseShiftDigits < 1 := by
  have hflip := betaEval_flip one_lt_two thueMorseShiftDigits
  have hdecomp := betaEval_eq_sum_add_tail one_lt_two
    (fun n ↦ flipDigit (thueMorseShiftDigits n)) 3
  have htail_nn : 0 ≤ betaEval 2 (fun i ↦ flipDigit (thueMorseShiftDigits (3 + i))) / 2 ^ 3 :=
    div_nonneg (betaEval_nonneg (by norm_num) _) (by norm_num)
  have hsum_pos : 0 < ∑ j ∈ Finset.range 3,
      (flipDigit (thueMorseShiftDigits j) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : 0 ≤ (flipDigit (thueMorseShiftDigits 0) : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (flipDigit (thueMorseShiftDigits 1) : ℝ) := Nat.cast_nonneg _
    have h2 : flipDigit (thueMorseShiftDigits 2) = 1 := by
      rw [thueMorseShiftDigits_apply, thueMorseDigit_three_eq_zero, flipDigit_zero]
    rw [h2]; simp only [Fin.val_one, Nat.cast_one]; linarith
  linarith

/-- There exists a unique real $\beta > 1$ satisfying `betaEval β thueMorseShiftDigits = 1`. -/
theorem existsUnique_betaEval_thueMorseShiftDigits_eq_one :
    ∃! β : ℝ, 1 < β ∧ betaEval β thueMorseShiftDigits = 1 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs5 : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hφ1 : 1 < φ := by dsimp [φ]; linarith
  obtain ⟨q, hq_Icc, hq_eq⟩ := intermediate_value_Icc' (by dsimp [φ]; linarith : φ ≤ 2)
    ((continuousOn_betaEval_Ici hφ1 thueMorseShiftDigits).mono Icc_subset_Ici_self)
    ⟨betaEval_two_thueMorseShiftDigits_lt_one.le,
      one_lt_betaEval_goldenRatio_thueMorseShiftDigits.le⟩
  have hq1 : 1 < q := hφ1.trans_le hq_Icc.1
  exact ⟨q, ⟨hq1, hq_eq⟩, fun z ⟨hz1, hz_eq⟩ ↦
    strictAntiOn_betaEval_thueMorseShiftDigits.injOn hz1 hq1 (hz_eq.trans hq_eq.symm)⟩

/-- The Komornik–Loreti constant $\beta_* \in ((1 + \sqrt{5}) / 2, 2)$, defined as the unique
solution $\beta > 1$ of $\sum_{n=0}^{\infty} t_{n+1} / \beta^{n+1} = 1$. -/
noncomputable def komornikLoretiConst : ℝ :=
  Classical.choose existsUnique_betaEval_thueMorseShiftDigits_eq_one.exists

/-- Defining equation `betaEval komornikLoretiConst thueMorseShiftDigits = 1`. -/
theorem betaEval_thueMorseShiftDigits_komornikLoretiConst :
    betaEval komornikLoretiConst thueMorseShiftDigits = 1 :=
  (Classical.choose_spec existsUnique_betaEval_thueMorseShiftDigits_eq_one.exists).2

/-- Strict lower bound `1 < komornikLoretiConst`. -/
theorem one_lt_komornikLoretiConst : 1 < komornikLoretiConst :=
  (Classical.choose_spec existsUnique_betaEval_thueMorseShiftDigits_eq_one.exists).1

/-- For $\beta > 1$, `komornikLoretiConst < β` iff `betaEval β thueMorseShiftDigits < 1`. -/
theorem komornikLoretiConst_lt_iff {β : ℝ} (hβ : 1 < β) :
    komornikLoretiConst < β ↔ betaEval β thueMorseShiftDigits < 1 := by
  rw [← betaEval_thueMorseShiftDigits_komornikLoretiConst]
  exact (strictAntiOn_betaEval_thueMorseShiftDigits.lt_iff_gt hβ one_lt_komornikLoretiConst).symm

/-- For $\beta > 1$, `β < komornikLoretiConst` iff `1 < betaEval β thueMorseShiftDigits`. -/
theorem lt_komornikLoretiConst_iff {β : ℝ} (hβ : 1 < β) :
    β < komornikLoretiConst ↔ 1 < betaEval β thueMorseShiftDigits := by
  rw [← betaEval_thueMorseShiftDigits_komornikLoretiConst]
  exact (strictAntiOn_betaEval_thueMorseShiftDigits.lt_iff_gt one_lt_komornikLoretiConst hβ).symm

/-- Uniqueness characterization of `komornikLoretiConst` on $(1, \infty)$. -/
theorem eq_komornikLoretiConst_iff {β : ℝ} (hβ : 1 < β) :
    β = komornikLoretiConst ↔ betaEval β thueMorseShiftDigits = 1 :=
  ⟨fun h ↦ h ▸ betaEval_thueMorseShiftDigits_komornikLoretiConst,
    fun h ↦ existsUnique_betaEval_thueMorseShiftDigits_eq_one.unique ⟨hβ, h⟩
      ⟨one_lt_komornikLoretiConst, betaEval_thueMorseShiftDigits_komornikLoretiConst⟩⟩

/-- The Komornik–Loreti constant strictly exceeds the golden ratio $(1 + \sqrt{5}) / 2$. -/
theorem goldenRatio_lt_komornikLoretiConst :
    (1 + Real.sqrt 5) / 2 < komornikLoretiConst := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact (lt_komornikLoretiConst_iff (by linarith)).mpr
    one_lt_betaEval_goldenRatio_thueMorseShiftDigits

/-- Strict upper bound `komornikLoretiConst < 2`. -/
theorem komornikLoretiConst_lt_two : komornikLoretiConst < 2 :=
  (komornikLoretiConst_lt_iff one_lt_two).mpr betaEval_two_thueMorseShiftDigits_lt_one

end ThueMorseAndKomornikLoreti

/-! ### Dyadic Thue–Morse block codings and uncountability above $\beta_*$ -/

section BlockUncountability

/-- Dyadic block sequence choosing at block `q = k / 2 ^ M` either the complemented or direct
length-$2^M$ prefix of `thueMorseDigit` according to `b q : Bool`. -/
def seqFromBlocks (M : ℕ) (b : ℕ → Bool) (k : ℕ) : Fin 2 :=
  if b (k / 2 ^ M) then flipDigit (thueMorseDigit (k % 2 ^ M)) else thueMorseDigit (k % 2 ^ M)

theorem seqFromBlocks_def (M : ℕ) (b : ℕ → Bool) (k : ℕ) :
    seqFromBlocks M b k =
      if b (k / 2 ^ M) then flipDigit (thueMorseDigit (k % 2 ^ M))
      else thueMorseDigit (k % 2 ^ M) := by rfl

/-- Pointwise digit complementation of `seqFromBlocks M b` negates the block selector `b`. -/
@[simp, grind =]
theorem flipDigit_seqFromBlocks (M : ℕ) (b : ℕ → Bool) (k : ℕ) :
    flipDigit (seqFromBlocks M b k) = seqFromBlocks M (fun q ↦ !b q) k := by
  rw [seqFromBlocks_def, seqFromBlocks_def]; cases b (k / 2 ^ M) <;> simp

private lemma seqFromBlocks_succ_two_mul (M : ℕ) (b : ℕ → Bool) (n : ℕ) :
    seqFromBlocks (M + 1) b (2 * n) = seqFromBlocks M b n := by
  rw [seqFromBlocks_def, seqFromBlocks_def, pow_succ', Nat.mul_div_mul_left _ _ two_pos,
    Nat.mul_mod_mul_left, thueMorseDigit_two_mul]

private lemma seqFromBlocks_succ_two_mul_add_one (M : ℕ) (b : ℕ → Bool) (n : ℕ) :
    seqFromBlocks (M + 1) b (2 * n + 1) = flipDigit (seqFromBlocks M b n) := by
  have hlt : n % 2 ^ M < 2 ^ M := Nat.mod_lt n (by positivity)
  have hdecomp : 2 * n + 1 = 2 ^ (M + 1) * (n / 2 ^ M) + (2 * (n % 2 ^ M) + 1) := by
    calc
      2 * n + 1 = 2 * (2 ^ M * (n / 2 ^ M) + n % 2 ^ M) + 1 := by rw [Nat.div_add_mod]
      _ = 2 ^ (M + 1) * (n / 2 ^ M) + (2 * (n % 2 ^ M) + 1) := by rw [pow_succ']; ring
  have hlt' : 2 * (n % 2 ^ M) + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
  have hdiv : (2 * n + 1) / 2 ^ (M + 1) = n / 2 ^ M := by
    rw [hdecomp, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt', Nat.add_zero]
  have hmod : (2 * n + 1) % 2 ^ (M + 1) = 2 * (n % 2 ^ M) + 1 := by
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
  rw [seqFromBlocks_def, seqFromBlocks_def, hdiv, hmod, thueMorseDigit_two_mul_add_one]
  cases b (n / 2 ^ M) <;> simp

/-- Finite-window block inequality: for $M \ge 1$, every length-$2^M$ window of `seqFromBlocks M b`
starting at $k + 1$ either equals $(t_{j+1})_{j < 2^M}$ or is strictly lexicographically smaller
than $(t_{j+1})_{j < 2^M}$. -/
theorem seqFromBlocks_window_le_thueMorseShiftDigits {M : ℕ} (hM : 1 ≤ M) (b : ℕ → Bool)
    (k : ℕ) :
    (∀ j < 2 ^ M, seqFromBlocks M b (k + 1 + j) = thueMorseDigit (j + 1)) ∨
      ∃ j₀ < 2 ^ M,
        (∀ j < j₀, seqFromBlocks M b (k + 1 + j) = thueMorseDigit (j + 1)) ∧
          seqFromBlocks M b (k + 1 + j₀) < thueMorseDigit (j₀ + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
  clear hM
  induction d generalizing k with
  | zero =>
    rcases fin_two_eq_zero_or_one (seqFromBlocks 1 b (k + 1)) with h0 | h1
    · exact .inr ⟨0, by norm_num, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
        by rw [Nat.add_zero, h0, thueMorseDigit_one]; decide⟩
    · rcases fin_two_eq_zero_or_one (seqFromBlocks 1 b (k + 1 + 1)) with h10 | h11
      · refine .inr ⟨1, by norm_num, fun j hj ↦ ?_,
          by rw [h10, thueMorseDigit_two_eq_one]; decide⟩
        obtain rfl : j = 0 := by omega
        rw [Nat.add_zero, h1, thueMorseDigit_one]
      · refine .inl fun j hj ↦ ?_
        rcases j with _ | _ | j
        · rw [Nat.add_zero, h1, thueMorseDigit_one]
        · rw [h11, thueMorseDigit_two_eq_one]
        · omega
  | succ d ih =>
    have h2lt : 1 < 2 ^ (d + 1 + 1) := by
      calc (1 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d + 1 + 1) := Nat.pow_le_pow_right two_pos (by omega)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases fin_two_eq_zero_or_one (seqFromBlocks (d + 1) b m) with hm0 | hm1
      · rcases ih m with hall | ⟨u₀, hu₀_lt, hu₀_eq, hu₀_strict⟩
        · refine .inl fun j hj ↦ ?_
          rcases j with _ | r
          · rw [Nat.add_zero, seqFromBlocks_succ_two_mul_add_one, hm0, flipDigit_zero,
              thueMorseDigit_one]
          · rcases Nat.even_or_odd' r with ⟨u, rfl | rfl⟩
            · have hu : u < 2 ^ (d + 1) := by
                rw [pow_succ' 2 (d + 1)] at hj; omega
              rw [show 2 * m + 1 + (2 * u + 1) = 2 * (m + 1 + u) by omega,
                show 2 * u + 1 + 1 = 2 * (u + 1) by omega,
                seqFromBlocks_succ_two_mul, thueMorseDigit_two_mul, hall u hu]
            · have hu : u < 2 ^ (d + 1) := by
                rw [pow_succ' 2 (d + 1)] at hj; omega
              rw [show 2 * m + 1 + (2 * u + 1 + 1) = 2 * (m + 1 + u) + 1 by omega,
                show 2 * u + 1 + 1 + 1 = 2 * (u + 1) + 1 by omega,
                seqFromBlocks_succ_two_mul_add_one, thueMorseDigit_two_mul_add_one, hall u hu]
        · refine .inr ⟨2 * u₀ + 1, by rw [pow_succ' 2 (d + 1)]; omega, fun j hj ↦ ?_, ?_⟩
          · rcases j with _ | r
            · rw [Nat.add_zero, seqFromBlocks_succ_two_mul_add_one, hm0, flipDigit_zero,
                thueMorseDigit_one]
            · rcases Nat.even_or_odd' r with ⟨u, rfl | rfl⟩
              · rw [show 2 * m + 1 + (2 * u + 1) = 2 * (m + 1 + u) by omega,
                  show 2 * u + 1 + 1 = 2 * (u + 1) by omega,
                  seqFromBlocks_succ_two_mul, thueMorseDigit_two_mul, hu₀_eq u (by omega)]
              · rw [show 2 * m + 1 + (2 * u + 1 + 1) = 2 * (m + 1 + u) + 1 by omega,
                  show 2 * u + 1 + 1 + 1 = 2 * (u + 1) + 1 by omega,
                  seqFromBlocks_succ_two_mul_add_one, thueMorseDigit_two_mul_add_one,
                  hu₀_eq u (by omega)]
          · rw [show 2 * m + 1 + (2 * u₀ + 1) = 2 * (m + 1 + u₀) by omega,
              show 2 * u₀ + 1 + 1 = 2 * (u₀ + 1) by omega,
              seqFromBlocks_succ_two_mul, thueMorseDigit_two_mul]
            exact hu₀_strict
      · refine .inr ⟨0, by positivity, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [Nat.add_zero, seqFromBlocks_succ_two_mul_add_one, hm1, flipDigit_one,
          thueMorseDigit_one]; decide
    · rcases fin_two_eq_zero_or_one (seqFromBlocks (d + 1) b (m + 1)) with hd0 | hd1
      · refine .inr ⟨0, by positivity, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩
        rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, seqFromBlocks_succ_two_mul, hd0,
          thueMorseDigit_one]; decide
      · refine .inr ⟨1, h2lt, fun j hj ↦ ?_, ?_⟩
        · obtain rfl : j = 0 := by omega
          rw [show 2 * m + 1 + 1 + 0 = 2 * (m + 1) by omega, seqFromBlocks_succ_two_mul, hd1,
            thueMorseDigit_one]
        · rw [show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
            seqFromBlocks_succ_two_mul_add_one, hd1, flipDigit_one,
            thueMorseDigit_two_eq_one]; decide

/-- Finite-window block inequality for the complemented sequence
`n ↦ flipDigit (seqFromBlocks M b n)`. -/
theorem flipDigit_seqFromBlocks_window_le_thueMorseShiftDigits {M : ℕ} (hM : 1 ≤ M)
    (b : ℕ → Bool) (k : ℕ) :
    (∀ j < 2 ^ M, flipDigit (seqFromBlocks M b (k + 1 + j)) = thueMorseDigit (j + 1)) ∨
      ∃ j₀ < 2 ^ M,
        (∀ j < j₀, flipDigit (seqFromBlocks M b (k + 1 + j)) = thueMorseDigit (j + 1)) ∧
          flipDigit (seqFromBlocks M b (k + 1 + j₀)) < thueMorseDigit (j₀ + 1) := by
  simpa only [flipDigit_seqFromBlocks] using
    seqFromBlocks_window_le_thueMorseShiftDigits hM (fun q ↦ !b q) k

/-- For $\beta_* < \beta < 2$, there exists a block scale $M \ge 1$ such that every shifted tail
`j ↦ seqFromBlocks M b (m + 1 + j)` has `betaEval β` strictly below $1$, uniformly in
`b : ℕ → Bool` and $m \in \mathbb{N}$. -/
theorem seqFromBlocks_tail_betaEval_lt_one {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) :
    ∃ M ≥ 1, ∀ (b : ℕ → Bool) (m : ℕ),
      betaEval β (fun j ↦ seqFromBlocks M b (m + 1 + j)) < 1 := by
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ₁
  have hβ0 : 0 < β := zero_lt_one.trans h1lt
  have hβm1 : 0 < β - 1 := sub_pos.mpr h1lt
  have ht_lt : betaEval β thueMorseShiftDigits < 1 :=
    (komornikLoretiConst_lt_iff h1lt).mp hβ₁
  let δ : ℝ := 1 - betaEval β thueMorseShiftDigits
  have hδ_pos : 0 < δ := sub_pos.mpr ht_lt
  obtain ⟨L, hL⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt h1lt)
    ((2 / (δ * (β - 1))) + 1)).exists
  let M : ℕ := L + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 L
  have hpow_gt : 2 / (δ * (β - 1)) < β ^ (2 ^ M) := by
    have hle : β ^ L ≤ β ^ (2 ^ M) :=
      pow_le_pow_right₀ h1lt.le ((Nat.lt_succ_self L).trans Nat.lt_two_pow_self).le
    linarith
  have hrem_lt : (1 / (β - 1)) / β ^ (2 ^ M) < δ / 2 := by
    rw [div_div, div_lt_iff₀ (mul_pos hβm1 (pow_pos hβ0 (2 ^ M)))]
    have := (div_lt_iff₀ (mul_pos hδ_pos hβm1)).mp hpow_gt
    nlinarith
  let ε₀ : ℝ := betaEval β thueMorseShiftDigits + (1 / (β - 1)) / β ^ (2 ^ M)
  have hε₀_lt : ε₀ < 1 := by dsimp [ε₀, δ] at hrem_lt ⊢; linarith
  refine ⟨M, hM1, fun b m ↦ ?_⟩
  let v : ℕ → ℝ := fun k ↦ betaEval β (fun j ↦ seqFromBlocks M b (k + 1 + j))
  have hv_bdd : BddAbove (range v) :=
    ⟨1 / (β - 1), by rintro _ ⟨k, rfl⟩; exact (betaEval_mem_Icc h1lt _).2⟩
  let S : ℝ := sSup (range v)
  have hv_le_S : ∀ k : ℕ, v k ≤ S := fun k ↦ le_csSup hv_bdd ⟨k, rfl⟩
  suffices hS_lt : S < 1 from (hv_le_S m).trans_lt hS_lt
  by_contra hS_ge; push Not at hS_ge
  let B : ℝ := max ε₀ (betaEval β thueMorseShiftDigits + (S - 1) / β)
  have hB_lt_S : B < S :=
    max_lt (hε₀_lt.trans_le hS_ge)
      (by linarith [div_le_self (sub_nonneg.mpr hS_ge) h1lt.le])
  have hv_le_B : ∀ k : ℕ, v k ≤ B := fun k ↦ by
    rcases seqFromBlocks_window_le_thueMorseShiftDigits hM1 b k with hall | ⟨j₀, _, hj₀_eq, hj₀_lt⟩
    · have hvk := betaEval_eq_sum_add_tail h1lt (fun j ↦ seqFromBlocks M b (k + 1 + j)) (2 ^ M)
      have hvt := betaEval_eq_sum_add_tail h1lt thueMorseShiftDigits (2 ^ M)
      have hsum_eq : (∑ j ∈ Finset.range (2 ^ M),
          (seqFromBlocks M b (k + 1 + j) : ℝ) / β ^ (j + 1)) =
          ∑ j ∈ Finset.range (2 ^ M), (thueMorseShiftDigits j : ℝ) / β ^ (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hall j (Finset.mem_range.mp hj)]; rfl
      have hsum_le : (∑ j ∈ Finset.range (2 ^ M), (thueMorseShiftDigits j : ℝ) / β ^ (j + 1)) ≤
          betaEval β thueMorseShiftDigits := by
        rw [hvt]; linarith [div_nonneg (betaEval_nonneg hβ0.le
          (fun i ↦ thueMorseShiftDigits (2 ^ M + i))) (pow_nonneg hβ0.le (2 ^ M))]
      have htail_le : betaEval β (fun i ↦ seqFromBlocks M b (k + 1 + (2 ^ M + i))) / β ^ (2 ^ M) ≤
          (1 / (β - 1)) / β ^ (2 ^ M) :=
        div_le_div_of_nonneg_right (betaEval_mem_Icc h1lt _).2 (pow_nonneg hβ0.le (2 ^ M))
      exact (by dsimp [v, ε₀]; rw [hvk, hsum_eq]; linarith : v k ≤ ε₀).trans (le_max_left _ _)
    · have ha0_ht1 : seqFromBlocks M b (k + 1 + j₀) = 0 ∧ thueMorseShiftDigits j₀ = 1 := by
        change _ ∧ thueMorseDigit (j₀ + 1) = 1
        rcases fin_two_eq_zero_or_one (seqFromBlocks M b (k + 1 + j₀)) with h0 | h1 <;>
          rcases fin_two_eq_zero_or_one (thueMorseDigit (j₀ + 1)) with g0 | g1
        · rw [h0, g0] at hj₀_lt; exact absurd hj₀_lt (by decide)
        · exact ⟨h0, g1⟩
        · rw [h1, g0] at hj₀_lt; exact absurd hj₀_lt (by decide)
        · rw [h1, g1] at hj₀_lt; exact absurd hj₀_lt (by decide)
      have hvk := betaEval_eq_sum_add_tail h1lt (fun j ↦ seqFromBlocks M b (k + 1 + j)) (j₀ + 1)
      have hvt := betaEval_eq_sum_add_tail h1lt thueMorseShiftDigits (j₀ + 1)
      have hsum_eq : (∑ j ∈ Finset.range j₀, (seqFromBlocks M b (k + 1 + j) : ℝ) / β ^ (j + 1)) =
          ∑ j ∈ Finset.range j₀, (thueMorseShiftDigits j : ℝ) / β ^ (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hj₀_eq j (Finset.mem_range.mp hj)]; rfl
      rw [Finset.sum_range_succ, hsum_eq, ha0_ht1.1] at hvk
      rw [Finset.sum_range_succ, ha0_ht1.2] at hvt
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_div, add_zero]
        at hvk hvt
      have htail_shift : (fun i ↦ seqFromBlocks M b (k + 1 + (j₀ + 1 + i))) =
          fun i ↦ seqFromBlocks M b ((k + j₀ + 1) + 1 + i) :=
        funext fun i ↦ congrArg (seqFromBlocks M b) (by omega)
      have htail_le_S : betaEval β (fun i ↦ seqFromBlocks M b (k + 1 + (j₀ + 1 + i))) ≤ S :=
        htail_shift ▸ hv_le_S (k + j₀ + 1)
      have hvt_nn : 0 ≤ betaEval β (fun i ↦ thueMorseShiftDigits (j₀ + 1 + i)) / β ^ (j₀ + 1) :=
        div_nonneg (betaEval_nonneg hβ0.le _) (pow_nonneg hβ0.le (j₀ + 1))
      have hgap : (S - 1) / β ^ (j₀ + 1) ≤ (S - 1) / β :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hS_ge) hβ0
          (by simpa using pow_le_pow_right₀ h1lt.le (Nat.le_add_left 1 j₀))
      have hdiv_S : betaEval β (fun i ↦ seqFromBlocks M b (k + 1 + (j₀ + 1 + i))) / β ^ (j₀ + 1) ≤
          1 / β ^ (j₀ + 1) + (S - 1) / β ^ (j₀ + 1) := by
        have := div_le_div_of_nonneg_right htail_le_S (pow_nonneg hβ0.le (j₀ + 1))
        linarith [show S / β ^ (j₀ + 1) = 1 / β ^ (j₀ + 1) + (S - 1) / β ^ (j₀ + 1) by ring]
      exact (by dsimp [v]; linarith : v k ≤ betaEval β thueMorseShiftDigits + (S - 1) / β).trans
        (le_max_right _ _)
  exact hB_lt_S.not_ge (csSup_le (range_nonempty v) (by rintro _ ⟨k, rfl⟩; exact hv_le_B k))

/-- General uniqueness criterion for binary $\beta$-expansions: if every shifted tail after a `0`
digit and every complemented shifted tail after a `1` digit evaluate strictly below $1$, then
`betaEval β c ∈ univoqueSet β`. -/
theorem betaEval_mem_univoqueSet_of_tail_lt_one {β : ℝ} (hβ : 1 < β) (c : ℕ → Fin 2)
    (h0 : ∀ n : ℕ, c n = 0 → betaEval β (fun j ↦ c (n + 1 + j)) < 1)
    (h1 : ∀ n : ℕ, c n = 1 → betaEval β (fun j ↦ flipDigit (c (n + 1 + j))) < 1) :
    betaEval β c ∈ univoqueSet β := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  refine ⟨c, rfl, fun c' hc' ↦ ?_⟩
  dsimp only at hc'; by_contra hne
  have hex : ∃ n : ℕ, c' n ≠ c n := Function.ne_iff.mp hne
  let n₀ : ℕ := Nat.find hex
  have hn₀_ne : c' n₀ ≠ c n₀ := Nat.find_spec hex
  have hn₀_eq : ∀ j < n₀, c' j = c j := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hsum_eq : (∑ j ∈ Finset.range n₀, (c' j : ℝ) / β ^ (j + 1)) =
      ∑ j ∈ Finset.range n₀, (c j : ℝ) / β ^ (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hn₀_eq j (Finset.mem_range.mp hj)]
  rw [betaEval_eq_sum_add_tail hβ c' n₀, betaEval_eq_sum_add_tail hβ c n₀, hsum_eq, add_right_inj,
    div_left_inj₀ (pow_ne_zero n₀ hβ0.ne')] at hc'
  have hsh_c' := betaEval_shift hβ (fun i ↦ c' (n₀ + i))
  have hsh_c := betaEval_shift hβ (fun i ↦ c (n₀ + i))
  rw [Nat.add_zero, show (fun i ↦ c' (n₀ + (i + 1))) = fun j ↦ c' (n₀ + 1 + j) from
    funext fun j ↦ congrArg c' (by omega)] at hsh_c'
  rw [Nat.add_zero, show (fun i ↦ c (n₀ + (i + 1))) = fun j ↦ c (n₀ + 1 + j) from
    funext fun j ↦ congrArg c (by omega), ← hc'] at hsh_c
  have hbal : (c' n₀ : ℝ) + betaEval β (fun j ↦ c' (n₀ + 1 + j)) =
      (c n₀ : ℝ) + betaEval β (fun j ↦ c (n₀ + 1 + j)) := by linarith
  rcases fin_two_eq_zero_or_one (c n₀) with hc0 | hc1
  · have hc'1 : c' n₀ = 1 := by
      rcases fin_two_eq_zero_or_one (c' n₀) with h'0 | h'1
      · exact absurd (h'0.trans hc0.symm) hn₀_ne
      · exact h'1
    rw [hc0, hc'1] at hbal
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hbal
    linarith [h0 n₀ hc0, betaEval_nonneg hβ0.le (fun j ↦ c' (n₀ + 1 + j))]
  · have hc'0 : c' n₀ = 0 := by
      rcases fin_two_eq_zero_or_one (c' n₀) with h'0 | h'1
      · exact h'0
      · exact absurd (h'1.trans hc1.symm) hn₀_ne
    rw [hc1, hc'0] at hbal
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at hbal
    have hfl := betaEval_flip hβ (fun j ↦ c (n₀ + 1 + j))
    linarith [h1 n₀ hc1, (betaEval_mem_Icc hβ (fun j ↦ c' (n₀ + 1 + j))).2]

/-- For $\beta_* < \beta < 2$, there exists $M \ge 1$ such that the map sending `b : ℕ → Bool` to
`betaEval β (fun i ↦ seqFromBlocks M b' (i + 1))` (with `b' 0 = false`, `b' (k + 1) = b k`)
injects `ℕ → Bool` into `univoqueSet β ∩ ((2 - β) / (β - 1), 1)`. -/
theorem shift_seqFromBlocks_mem_univoqueSet_inter_Ioo {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) :
    ∃ M ≥ 1,
      (∀ b : ℕ → Bool,
        let b' : ℕ → Bool := fun n ↦ match n with | 0 => false | k + 1 => b k
        betaEval β (fun i ↦ seqFromBlocks M b' (i + 1)) ∈
          univoqueSet β ∩ Ioo ((2 - β) / (β - 1)) 1) ∧
      Function.Injective (fun b : ℕ → Bool ↦
        let b' : ℕ → Bool := fun n ↦ match n with | 0 => false | k + 1 => b k
        betaEval β (fun i ↦ seqFromBlocks M b' (i + 1))) := by
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ₁
  have hβ0 : 0 < β := zero_lt_one.trans h1lt
  have hlo_lt_inv : (2 - β) / (β - 1) < 1 / β :=
    two_sub_div_lt_inv_of_goldenRatio_lt (goldenRatio_lt_komornikLoretiConst.trans hβ₁)
  obtain ⟨M, hM1, htail⟩ := seqFromBlocks_tail_betaEval_lt_one hβ₁ hβ₂
  have h2M : 2 ≤ 2 ^ M := by simpa using Nat.pow_le_pow_right two_pos hM1
  let pad (b : ℕ → Bool) : ℕ → Bool := fun n ↦ match n with | 0 => false | k + 1 => b k
  let seqOf (b : ℕ → Bool) : ℕ → Fin 2 := fun i ↦ seqFromBlocks M (pad b) (i + 1)
  have huniv : ∀ b : ℕ → Bool, betaEval β (seqOf b) ∈ univoqueSet β := fun b ↦
    betaEval_mem_univoqueSet_of_tail_lt_one h1lt (seqOf b)
      (fun n _ ↦ by
        have hf : (fun j ↦ seqOf b (n + 1 + j)) =
            fun j ↦ seqFromBlocks M (pad b) ((n + 1) + 1 + j) :=
          funext fun j ↦ congrArg (seqFromBlocks M (pad b)) (by omega)
        rw [hf]; exact htail (pad b) (n + 1))
      (fun n _ ↦ by
        have hf : (fun j ↦ flipDigit (seqOf b (n + 1 + j))) =
            fun j ↦ seqFromBlocks M (fun q ↦ !(pad b q)) ((n + 1) + 1 + j) :=
          funext fun j ↦ by
            dsimp [seqOf]; rw [flipDigit_seqFromBlocks]
            exact congrArg (seqFromBlocks M (fun q ↦ !(pad b q))) (by omega)
        rw [hf]; exact htail _ (n + 1))
  refine ⟨M, hM1, fun b ↦ ⟨huniv b, ?_, ?_⟩, fun b₁ b₂ heq ↦ ?_⟩
  · have hc0 : seqOf b 0 = 1 := by
      dsimp [seqOf, pad]
      rw [seqFromBlocks_def, Nat.div_eq_of_lt h2M, Nat.mod_eq_of_lt h2M]
      simp
    have hsh := betaEval_shift h1lt (seqOf b)
    rw [hc0] at hsh; simp only [Fin.val_one, Nat.cast_one] at hsh
    exact hlo_lt_inv.trans_le ((div_le_iff₀' hβ0).mpr
      (by linarith [betaEval_nonneg hβ0.le (fun i ↦ seqOf b (i + 1))]))
  · have hf : (fun i ↦ seqFromBlocks M (pad b) (i + 1)) =
        fun j ↦ seqFromBlocks M (pad b) (0 + 1 + j) :=
      funext fun j ↦ congrArg (seqFromBlocks M (pad b)) (by omega)
    exact hf ▸ htail (pad b) 0
  · dsimp only at heq
    obtain ⟨a, _, ha_uniq⟩ := huniv b₁
    have hseq_eq : seqOf b₁ = seqOf b₂ :=
      (ha_uniq (seqOf b₁) rfl).trans (ha_uniq (seqOf b₂) heq.symm).symm
    ext k
    have hpos : 1 ≤ (k + 1) * 2 ^ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hi := congrFun hseq_eq ((k + 1) * 2 ^ M - 1)
    dsimp [seqOf] at hi
    rw [Nat.sub_add_cancel hpos, seqFromBlocks_def, seqFromBlocks_def,
      Nat.mul_div_cancel _ (by positivity), Nat.mul_mod_left, thueMorseDigit_zero, flipDigit_zero]
      at hi
    dsimp [pad] at hi
    cases hb₁ : b₁ k <;> cases hb₂ : b₂ k <;> simp [hb₁, hb₂] at hi ⊢

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := fun _ ↦ by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun k ↦ !e k k)
  have hdiag := congrFun hn n
  cases h : e n n <;> simp [h] at hdiag

/-- For $\beta_* < \beta < 2$, $U_\beta \cap ((2 - \beta) / (\beta - 1), 1)$ is uncountable. -/
theorem uncountable_univoqueSet_inter_Ioo {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) : ¬ (univoqueSet β ∩ Ioo ((2 - β) / (β - 1)) 1).Countable := by
  obtain ⟨M, _, hmem, hinj⟩ := shift_seqFromBlocks_mem_univoqueSet_inter_Ioo hβ₁ hβ₂
  intro hcnt
  let g : (ℕ → Bool) → ↥(univoqueSet β ∩ Ioo ((2 - β) / (β - 1)) 1) := fun b ↦ ⟨_, hmem b⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ hinj (Subtype.mk.inj h)
  exact not_countable_nat_to_bool (@Function.Injective.countable _ _ hcnt.to_subtype g hg_inj)

/-- For $\beta_* < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$ is uncountable. -/
theorem uncountable_univoqueSet_inter_Ico {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) : ¬ (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1).Countable :=
  fun hcnt ↦ uncountable_univoqueSet_inter_Ioo hβ₁ hβ₂
    (hcnt.mono (inter_subset_inter_right _ Ioo_subset_Ico_self))

/-- For $\beta_* < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ is uncountable. -/
theorem uncountable_univoqueSet_inter_Icc {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) : ¬ (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1).Countable :=
  fun hcnt ↦ uncountable_univoqueSet_inter_Ioo hβ₁ hβ₂
    (hcnt.mono (inter_subset_inter_right _ Ioo_subset_Icc_self))

/-- For $\beta_* < \beta < 2$, $U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$ is nonempty. -/
theorem nonempty_univoqueSet_inter_Ico {β : ℝ} (hβ₁ : komornikLoretiConst < β)
    (hβ₂ : β < 2) : (univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  exact uncountable_univoqueSet_inter_Ico hβ₁ hβ₂ (hemp ▸ countable_empty)

/-- For $\beta_* < \beta < 2$, the univoque set $U_\beta$ is uncountable. -/
theorem uncountable_univoqueSet {β : ℝ} (hβ₁ : komornikLoretiConst < β) (hβ₂ : β < 2) :
    ¬ (univoqueSet β).Countable :=
  fun hcnt ↦ uncountable_univoqueSet_inter_Ioo hβ₁ hβ₂ (hcnt.mono inter_subset_left)

end BlockUncountability

end Dynamics
