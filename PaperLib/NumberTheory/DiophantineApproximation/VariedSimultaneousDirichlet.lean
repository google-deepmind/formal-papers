/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Varied Simultaneous Dirichlet Approximation Theorem

This module proves the varied simultaneous version of Dirichlet's Diophantine approximation
theorem for finite families of real numbers $\alpha : \iota \to \mathbb{R}$ with coordinatewise
target denominators $N : \iota \to \mathbb{N}$ ($N_i \ge 1$), proved unconditionally under standard
Lean axioms in `namespace PaperLib.Real`.

Partitioning $[0, 1)^{\iota}$ into $\prod_{i \in \iota} N_i$ half-open rectangular subboxes of
side lengths $1 / N_i$ and applying the pigeonhole principle to the fractional-part vectors
$(\{m \alpha_i\})_{i \in \iota}$ for $0 \le m \le \prod_{i \in \iota} N_i$ yields a positive
integer denominator $1 \le q \le \prod_{i \in \iota} N_i$ and integers $(l_i)_{i \in \iota}$ such
that $|q \alpha_i - l_i| < 1 / N_i$ (equivalently $|\alpha_i - l_i / q| < 1 / (q N_i)$) for every
$i \in \iota$.

## Main results

- `PaperLib.Real.exists_nat_int_abs_mul_sub_lt_varied`: strict varied simultaneous Dirichlet
  approximation $|q \alpha_i - l_i| < 1 / N_i$ with $1 \le q \le \prod_i N_i$.
- `PaperLib.Real.exists_nat_int_abs_mul_sub_le_varied`: weak varied simultaneous Dirichlet
  approximation $|q \alpha_i - l_i| \le 1 / N_i$ with $1 \le q \le \prod_i N_i$.
- `PaperLib.Real.exists_nat_int_abs_div_sub_lt_varied`: rational varied simultaneous Dirichlet
  approximation $|\alpha_i - l_i / q| < 1 / (q N_i)$ with $1 \le q \le \prod_i N_i$.
- `PaperLib.Real.exists_nat_int_abs_mul_sub_lt_grouped`: grouped form over finite sets
  $S_i \subset \mathbb{R}$ with $1 \le q \le \prod_i m_i^{|S_i|}$.

## References

- P. G. L. Dirichlet, *Verallgemeinerung eines Satzes aus der Lehre von den Kettenbrüchen nebst
  einigen Anwendungen auf die Theorie der Zahlen*, Bericht über die zur Bekanntmachung geeigneten
  Verhandlungen der Königlich Preußischen Akademie der Wissenschaften zu Berlin (1842), 93–95.
- J. W. S. Cassels, *An Introduction to Diophantine Approximation*, Cambridge Tracts in
  Mathematics and Mathematical Physics **45**, Cambridge University Press, Cambridge, 1957, Ch. I.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin–Heidelberg–New York, 1980, Ch. II, §1, ISBN 3-540-09762-7.
* Tamás Keleti, Stephen Lacina, Changshuo Liu, Mengzhen Liu, José Ramón Tuirán Rangel, *Tiling
  of rectangles with squares and related problems via Diophantine approximation*,
  arXiv:2201.11545 (2022) (source licensed under CC BY 4.0).

## Tags

Diophantine approximation, Dirichlet approximation, simultaneous approximation, pigeonhole principle
-/

public section

namespace PaperLib.Real

section VariedSimultaneousDirichlet

/-! ### Subbox Pigeonhole Helpers -/

private lemma natFloor_mul_fract_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ⌊(N : ℝ) * Int.fract x⌋₊ < N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (Nat.floor_lt (mul_nonneg hNR.le (Int.fract_nonneg x))).mpr ?_
  calc
    (N : ℝ) * Int.fract x < (N : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hNR
    _ = (N : ℝ) := mul_one _

private noncomputable def variedBoxBin {ι : Type*} (α : ι → ℝ) (N : ι → ℕ)
    (hN : ∀ i, 0 < N i) (m : ℕ) (i : ι) : Fin (N i) :=
  ⟨⌊(N i : ℝ) * Int.fract ((m : ℝ) * α i)⌋₊, natFloor_mul_fract_lt (hN i) ((m : ℝ) * α i)⟩

private lemma abs_sub_mul_sub_lt_of_same_bin {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hbin : ⌊(N : ℝ) * Int.fract x⌋₊ = ⌊(N : ℝ) * Int.fract y⌋₊) :
    |(y - x) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ))| < 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set k : ℕ := ⌊(N : ℝ) * Int.fract x⌋₊
  have hkx_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg x))
  have hkx_hi : (N : ℝ) * Int.fract x < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one ((N : ℝ) * Int.fract x)
  have hky_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract y := by
    rw [hbin]
    exact Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg y))
  have hky_hi : (N : ℝ) * Int.fract y < (k : ℝ) + 1 := by
    rw [hbin]
    exact Nat.lt_floor_add_one ((N : ℝ) * Int.fract y)
  have hdiff_id : (y - x) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) = Int.fract y - Int.fract x := by
    simp only [Int.fract]
    ring
  have hmul_abs : (N : ℝ) * |Int.fract y - Int.fract x| < 1 := by
    rw [← abs_of_pos hNR, ← abs_mul, mul_sub, abs_lt]
    constructor <;> linarith
  rw [hdiff_id, lt_div_iff₀' hNR]
  exact hmul_abs

/-! ### Varied Simultaneous Dirichlet Approximation Theorems -/

/-- **Varied Simultaneous Dirichlet Approximation Theorem (Strict Form):**
For any finite family `α : ι → ℝ` and positive integers `N : ι → ℕ` (`∀ i, 0 < N i`),
there exist `1 ≤ q ≤ ∏ i, N i` and integers `l : ι → ℤ` such that
`|(q : ℝ) * α i - l i| < 1 / (N i : ℝ)` for every `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_lt_varied {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ ∏ i, N i ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| < 1 / (N i : ℝ) := by
  classical
  -- Step 1: Apply pigeonhole to `m ↦ variedBoxBin α N hN m` on `{0, ..., ∏ i, N i}`.
  set M : ℕ := ∏ i, N i
  let S : Finset ℕ := Finset.range (M + 1)
  let T : Finset (∀ i : ι, Fin (N i)) := Finset.univ
  have hcard : T.card < S.card := by
    simp only [T, S, Finset.card_univ, Finset.card_range, Fintype.card_pi, Fintype.card_fin, M]
    exact Nat.lt_succ_self (∏ i, N i)
  have hmaps : Set.MapsTo (variedBoxBin α N hN) (S : Set ℕ) (T : Set (∀ i : ι, Fin (N i))) :=
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
  obtain ⟨a, haS, b, hbS, hab_ne, hab_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have ha_le : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp haS)
  have hb_le : b ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbS)
  have hordered :
      ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ m₂ ≤ M ∧ variedBoxBin α N hN m₁ = variedBoxBin α N hN m₂ := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b, hlt, hb_le, hab_eq⟩
    · exact ⟨b, a, hgt, ha_le, hab_eq.symm⟩
  -- Step 2: Take differences `q = m₂ - m₁` and `l i = ⌊m₂ * α i⌋ - ⌊m₁ * α i⌋`.
  obtain ⟨m₁, m₂, hm_lt, hm₂_le, hbin_eq⟩ := hordered
  refine ⟨m₂ - m₁, fun i ↦ ⌊(m₂ : ℝ) * α i⌋ - ⌊(m₁ : ℝ) * α i⌋,
    Nat.sub_pos_of_lt hm_lt, (Nat.sub_le m₂ m₁).trans hm₂_le, fun i ↦ ?_⟩
  have hbin_i : ⌊(N i : ℝ) * Int.fract ((m₁ : ℝ) * α i)⌋₊ =
      ⌊(N i : ℝ) * Int.fract ((m₂ : ℝ) * α i)⌋₊ :=
    congrArg Fin.val (congrFun hbin_eq i)
  rw [Nat.cast_sub hm_lt.le, Int.cast_sub]
  convert abs_sub_mul_sub_lt_of_same_bin (hN i) hbin_i using 2
  ring

/-- **Varied Simultaneous Dirichlet Approximation Theorem (Weak Form):**
For any finite family `α : ι → ℝ` and positive integers `N : ι → ℕ` (`∀ i, 0 < N i`),
there exist `1 ≤ q ≤ ∏ i, N i` and integers `l : ι → ℤ` such that
`|(q : ℝ) * α i - l i| ≤ 1 / (N i : ℝ)` for every `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_le_varied {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ ∏ i, N i ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| ≤ 1 / (N i : ℝ) := by
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt_varied α N hN
  exact ⟨q, l, hq1, hqN, fun i ↦ (hlt i).le⟩

/-- **Varied Rational Simultaneous Dirichlet Approximation Theorem:**
For any finite family `α : ι → ℝ` and positive integers `N : ι → ℕ` (`∀ i, 0 < N i`),
there exist `1 ≤ q ≤ ∏ i, N i` and integers `l : ι → ℤ` such that
`|α i - (l i : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N i : ℝ))` for every `i : ι`. -/
theorem exists_nat_int_abs_div_sub_lt_varied {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ ∏ i, N i ∧
      ∀ i : ι, |α i - (l i : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (N i : ℝ)) := by
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt_varied α N hN
  refine ⟨q, l, hq1, hqN, fun i ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hquot : |α i - (l i : ℝ) / (q : ℝ)| = |(q : ℝ) * α i - l i| / (q : ℝ) := by
    have h1 : α i - (l i : ℝ) / (q : ℝ) = ((q : ℝ) * α i - l i) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [h1, abs_div, abs_of_pos hq_pos]
  rw [hquot, mul_comm (q : ℝ) (N i : ℝ), ← div_div]
  exact div_lt_div_of_pos_right (hlt i) hq_pos

/-- **Grouped Varied Simultaneous Dirichlet Approximation Theorem:**
Given a finite family of finite real sets `S : ι → Finset ℝ` and positive natural numbers
`m : ι → ℕ`, there exists `1 ≤ q ≤ ∏ i, m i ^ (S i).card` such that for every `i` and `a ∈ S i`,
there is an integer `l` with `|(q : ℝ) * a - l| < 1 / (m i : ℝ)`. -/
theorem exists_nat_int_abs_mul_sub_lt_grouped {ι : Type*} [Fintype ι]
    (S : ι → Finset ℝ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ ∏ i, m i ^ (S i).card ∧
      ∀ i, ∀ a ∈ S i, ∃ l : ℤ, |(q : ℝ) * a - l| < 1 / (m i : ℝ) := by
  let α : (i : ι) × S i → ℝ := fun x ↦ (x.2 : ℝ)
  let N : (i : ι) × S i → ℕ := fun x ↦ m x.1
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt_varied α N fun x ↦ hm x.1
  have hprod : ∏ x : (i : ι) × S i, N x = ∏ i, m i ^ (S i).card := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [N, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact ⟨q, hq1, hqN.trans_eq hprod, fun i a ha ↦ ⟨l ⟨i, ⟨a, ha⟩⟩, hlt ⟨i, ⟨a, ha⟩⟩⟩⟩

example :
    ∃ (q : ℕ) (l : Bool → ℤ), 1 ≤ q ∧ q ≤ 6 ∧
      ∀ b : Bool,
        |(q : ℝ) * (if b then (1 / 3 : ℝ) else 1 / 5) - l b| <
          1 / ((if b then 2 else 3 : ℕ) : ℝ) := by
  let α : Bool → ℝ := fun b ↦ if b then (1 / 3 : ℝ) else 1 / 5
  let N : Bool → ℕ := fun b ↦ if b then 2 else 3
  obtain ⟨q, l, hq1, hq6, hlt⟩ :=
    exists_nat_int_abs_mul_sub_lt_varied α N fun b ↦ by cases b <;> decide
  have hprod : ∏ b : Bool, N b = 6 := by decide
  exact ⟨q, l, hq1, hq6.trans_eq hprod, hlt⟩

end VariedSimultaneousDirichlet

end PaperLib.Real
