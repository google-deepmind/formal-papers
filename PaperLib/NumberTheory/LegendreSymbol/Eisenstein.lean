module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Tactic.FieldSimp

/-!
# Eisenstein's Sine Product Formula and Modulo-$3$ Character Identities

This module establishes Eisenstein's classical trigonometric product formula for the Legendre
symbol modulo an odd prime $p$, together with its specializations modulo $3$, cyclotomic
root-of-unity identities over arbitrary rings and fields, the complete three-cycle vanishing
identity, and sharpness counterexamples showing necessity of the odd-prime and primitive-root
hypotheses.

1. **Eisenstein's sine product formula**: for every odd prime $p$ and every integer $j \in
   \mathbb{Z}$,
   $$\left(\frac{j}{p}\right) = \prod_{n=1}^{(p-1)/2}
   \frac{\sin(2\pi n j / p)}{\sin(2\pi n / p)}$$
   established in both `Finset.Ico 1 (p / 2).succ` and `Finset.Icc 1 ((p - 1) / 2)` indexings over
   $\mathbb{R}$ and $\mathbb{C}$ without requiring $p \nmid j$.
2. **Modulo-$3$ arithmetic and trigonometric specializations**: residue-class characterizations of
   $\left(\frac{j}{3}\right)$, $3$-periodicity, oddness $\left(\frac{-j}{3}\right) =
   -\left(\frac{j}{3}\right)$, the three-cycle sum $\left(\frac{j}{3}\right) +
   \left(\frac{j+1}{3}\right) + \left(\frac{j+2}{3}\right) = 0$, the sine ratio identity, and the
   cyclotomic formulas over commutative rings ($w^2 + w + 1 = 0$), fields (`IsPrimitiveRoot w 3`),
   and $\mathbb{C}$ at $w = \exp(2\pi i / 3)$.
3. **Witnesses and sharpness**: concrete positive witnesses at $p = 3, 5$ and sharpness
   counterexamples at $p = 2$ and $w = 1 \in \mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `ZMod.legendreSym_eq_prod_sin`, `ZMod.legendreSym_eq_prod_sin_Icc`,
  `ZMod.legendreSym_eq_prod_sin_complex`, `ZMod.legendreSym_eq_prod_sin_Icc_complex`:
  Eisenstein's sine product formula for the Legendre symbol modulo an odd prime $p$.
* `ZMod.legendreSym_three_eq_ite`, `ZMod.legendreSym_three_eq_one_iff`,
  `ZMod.legendreSym_three_eq_neg_one_iff`, `ZMod.legendreSym_three_eq_zero_iff`,
  `ZMod.legendreSym_three_add_three`, `ZMod.legendreSym_three_neg`,
  `ZMod.legendreSym_three_cycle_sum`, `ZMod.legendreSym_three_eq_sin_div_sin`:
  modulo-$3$ Legendre symbol evaluations, periodicity, parity, cycle vanishing, and sine formula.
* `ZMod.legendreSym_three_mul_sub_sq_of_sq_add_add_one`,
  `ZMod.legendreSym_three_mul_sub_inv_of_sq_add_add_one`,
  `ZMod.legendreSym_three_eq_sub_inv_div_of_sq_add_add_one`,
  `IsPrimitiveRoot.legendreSym_three_eq_sub_inv`, `ZMod.legendreSym_three_eq_exp_sub_inv`,
  `ZMod.legendreSym_three_eq_exp_sub_star`: cyclotomic root-of-unity formulas for
  $\left(\frac{j}{3}\right)$ over rings, fields, and $\mathbb{C}$.
* `ZMod.legendreSym_five_two_eq_prod_sin`, `ZMod.legendreSym_three_eq_exp_sub_star_witness`,
  `ZMod.legendreSym_two_one_ne_prod_sin`, `ZMod.legendreSym_two_two_ne_prod_sin_Icc`,
  `ZMod.legendreSym_three_zmod_three_ne_sub_inv_div`: positive and sharpness witnesses.

## References

* Alexander Berkovich, *On the q-binomial identities involving the Legendre symbol modulo 3*,
  arXiv:2302.06017 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ZMod

/-! ### 1. Eisenstein's sine product formula -/

section EisensteinSineProduct

open Finset

private lemma sin_two_pi_mul_div_pos {p n : ℕ} (hp_odd : Odd p) (hn1 : 1 ≤ n)
    (hnp : n ≤ p / 2) : 0 < Real.sin (2 * Real.pi * n / p) := by
  have hp_pos : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have h2np : 2 * n < p := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · positivity
  · rw [div_lt_iff₀ hp_pos]
    have h2np_real : (2 * n : ℝ) < p := by exact_mod_cast h2np
    nlinarith [Real.pi_pos]

private lemma sin_mul_eq_sign_mul_sin_valMinAbs {p : ℕ} [hp : Fact p.Prime]
    {j : ℤ} {n : ℕ} :
    Real.sin (2 * Real.pi * n * j / p) =
      (if p / 2 < (j * n.cast : ZMod p).val then (-1 : ℝ) else 1) *
        Real.sin (2 * Real.pi * ((j * n.cast : ZMod p).valMinAbs.natAbs : ℝ) / p) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let a : ZMod p := (j : ZMod p) * (n.cast : ZMod p)
  let r : ℤ := a.valMinAbs
  have ha_cast : (r : ZMod p) = ((j * (n : ℤ) : ℤ) : ZMod p) := by
    change ((a.valMinAbs : ℤ) : ZMod p) = ((j * (n : ℤ) : ℤ) : ZMod p)
    rw [ZMod.coe_valMinAbs]
    push_cast
    rfl
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (j * n - r) p).mp (by
    rw [Int.cast_sub, ha_cast, sub_self])
  have hjn : (n : ℝ) * (j : ℝ) = (r : ℝ) + (p : ℝ) * (m : ℝ) := by
    have hzi : (j : ℤ) * n = r + p * m := by linarith
    have hr : (j : ℝ) * (n : ℝ) = (r : ℝ) + (p : ℝ) * (m : ℝ) := by exact_mod_cast hzi
    linarith
  have harg : (2 * Real.pi * n * j / p : ℝ) =
      2 * Real.pi * r / p + (m : ℤ) * (2 * Real.pi) := by
    rw [mul_assoc (2 * Real.pi), hjn]
    field_simp [hp_ne]
  have hper : Real.sin (2 * Real.pi * n * j / p) = Real.sin (2 * Real.pi * r / p) := by
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hper]
  change Real.sin (2 * Real.pi * (r : ℝ) / p) =
    (if p / 2 < a.val then (-1 : ℝ) else 1) *
      Real.sin (2 * Real.pi * (r.natAbs : ℝ) / p)
  by_cases hgt : p / 2 < a.val
  · have hnot : ¬ a.val ≤ p / 2 := not_le.mpr hgt
    have hval_lt : a.val < p := ZMod.val_lt a
    have hmin : r = (a.val : ℤ) - p := by
      change a.valMinAbs = (a.val : ℤ) - p
      rw [ZMod.valMinAbs_def_pos a, ite_eq_right hnot]
    have hr_neg : r ≤ 0 := by rw [hmin]; omega
    have hnat_int : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hr_neg
    have hnat_real : (r.natAbs : ℝ) = -(r : ℝ) := by
      rw [← Int.cast_natCast, hnat_int, Int.cast_neg]
    rw [ite_eq_left hgt, hnat_real]
    have hneg_arg : 2 * Real.pi * (-(r : ℝ)) / p = -(2 * Real.pi * (r : ℝ) / p) := by ring
    rw [hneg_arg, Real.sin_neg]
    ring
  · have hle : a.val ≤ p / 2 := not_lt.mp hgt
    have hr_nonneg : 0 ≤ r := (ZMod.valMinAbs_nonneg_iff a).mpr hle
    have hnat_int : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
    have hnat_real : (r.natAbs : ℝ) = (r : ℝ) := by
      rw [← Int.cast_natCast, hnat_int]
    rw [ite_eq_right hgt, hnat_real, one_mul]

/-- **Eisenstein's sine product formula** for the Legendre symbol over `ℝ`: for every odd prime `p`
and every integer `j`,
$$\left(\frac{j}{p}\right) =
\prod_{n \in [1, p/2]} \frac{\sin(2\pi n j / p)}{\sin(2\pi n / p)}.$$
Unlike Gauss's lemma, the formula also holds when $p \mid j$ because the $n = 1$ factor vanishes. -/
theorem legendreSym_eq_prod_sin {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℤ) :
    (legendreSym p j : ℝ) =
      ∏ n ∈ Finset.Ico 1 (p / 2).succ,
        Real.sin (2 * Real.pi * n * j / p) / Real.sin (2 * Real.pi * n / p) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  by_cases hj : (j : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p j).mpr hj, Int.cast_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le ?_⟩) ?_
    · have : 3 ≤ p := by
        have := hp.out.two_le
        omega
      omega
    · obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hj
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have harg : (2 * Real.pi * (1 : ℕ) * ((p * k : ℤ) : ℝ) / p : ℝ) =
          ((2 * k : ℤ) : ℝ) * Real.pi := by
        push_cast
        field_simp [hp_ne]
      rw [harg, Real.sin_int_mul_pi, zero_div]
  · have hden_ne : ∏ n ∈ Finset.Ico 1 (p / 2).succ, Real.sin (2 * Real.pi * n / p) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun n hn ↦ ?_
      exact (sin_two_pi_mul_div_pos hp_odd (Finset.mem_Ico.mp hn).1
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2)).ne'
    have hprod_map :
        (∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ,
            Real.sin (2 * Real.pi * ((j * n.cast : ZMod p).valMinAbs.natAbs : ℝ) / p)) =
          ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ, Real.sin (2 * Real.pi * n / p) := by
      simp only [Finset.prod_eq_multiset_prod]
      trans ((Multiset.map (fun n : ℕ ↦ (j * n.cast : ZMod p).valMinAbs.natAbs)
          (Finset.Ico (1 : ℕ) (p / 2).succ).val).map
          (fun m : ℕ ↦ Real.sin (2 * Real.pi * (m : ℝ) / p))).prod
      · simp only [Multiset.map_map]; rfl
      · rw [show (Multiset.map (fun n : ℕ ↦ (j * n.cast : ZMod p).valMinAbs.natAbs)
              (Finset.Ico (1 : ℕ) (p / 2).succ).val) =
            Multiset.map (fun a : ℕ ↦ a) (Finset.Ico (1 : ℕ) (p / 2).succ).val from
            ZMod.Ico_map_valMinAbs_natAbs_eq_Ico_map_id p (j : ZMod p) hj]
        simp only [Multiset.map_map]; rfl
    rw [Finset.prod_div_distrib, eq_div_iff hden_ne]
    calc
      (legendreSym p j : ℝ) *
          ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ, Real.sin (2 * Real.pi * n / p)
        = (-1 : ℝ) ^ #{n ∈ Finset.Ico (1 : ℕ) (p / 2).succ |
              p / 2 < (j * n.cast : ZMod p).val} *
            ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ, Real.sin (2 * Real.pi * n / p) := by
          rw [ZMod.gauss_lemma hp2 hj]
          push_cast
          rfl
      _ = (∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ,
              if p / 2 < (j * n.cast : ZMod p).val then (-1 : ℝ) else 1) *
            ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ,
              Real.sin (2 * Real.pi * ((j * n.cast : ZMod p).valMinAbs.natAbs : ℝ) / p) := by
          congr 1
          · simp [Finset.prod_ite]
          · exact hprod_map.symm
      _ = ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ,
            (if p / 2 < (j * n.cast : ZMod p).val then (-1 : ℝ) else 1) *
              Real.sin (2 * Real.pi * ((j * n.cast : ZMod p).valMinAbs.natAbs : ℝ) / p) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ n ∈ Finset.Ico (1 : ℕ) (p / 2).succ, Real.sin (2 * Real.pi * n * j / p) := by
          refine Finset.prod_congr rfl fun n _ ↦ ?_
          exact sin_mul_eq_sign_mul_sin_valMinAbs.symm

/-- **Eisenstein's sine product formula** indexed over `Finset.Icc 1 ((p - 1) / 2)`. -/
theorem legendreSym_eq_prod_sin_Icc {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℤ) :
    (legendreSym p j : ℝ) =
      ∏ n ∈ Finset.Icc 1 ((p - 1) / 2),
        Real.sin (2 * Real.pi * n * j / p) / Real.sin (2 * Real.pi * n / p) := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hdiv : (p - 1) / 2 = p / 2 := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  rw [hdiv, ← Finset.Ico_succ_right_eq_Icc]
  exact legendreSym_eq_prod_sin hp2 j

/-- Complex-valued **Eisenstein sine product formula** indexed over `Finset.Ico 1 (p / 2).succ`. -/
theorem legendreSym_eq_prod_sin_complex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ℤ) :
    (legendreSym p j : ℂ) =
      ∏ n ∈ Finset.Ico 1 (p / 2).succ,
        Complex.sin (2 * Real.pi * n * j / p) / Complex.sin (2 * Real.pi * n / p) := by
  have h := congrArg ((↑) : ℝ → ℂ) (legendreSym_eq_prod_sin (p := p) hp2 j)
  push_cast at h
  exact h

/-- Complex-valued **Eisenstein sine product formula** indexed over
`Finset.Icc 1 ((p - 1) / 2)`. -/
theorem legendreSym_eq_prod_sin_Icc_complex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ℤ) :
    (legendreSym p j : ℂ) =
      ∏ n ∈ Finset.Icc 1 ((p - 1) / 2),
        Complex.sin (2 * Real.pi * n * j / p) / Complex.sin (2 * Real.pi * n / p) := by
  have h := congrArg ((↑) : ℝ → ℂ) (legendreSym_eq_prod_sin_Icc (p := p) hp2 j)
  push_cast at h
  exact h

end EisensteinSineProduct

/-! ### 2. Modulo-3 Legendre symbol characterizations and root-of-unity formulas -/

section LegendreThree

private lemma legendreSym_three_emod (j : ℤ) :
    legendreSym 3 j = legendreSym 3 (j % 3 : ℤ) := by
  simpa only [Nat.cast_ofNat] using legendreSym.mod 3 j

/-- Explicit residue-class evaluation of $\left(\frac{j}{3}\right)$ in terms of `j % 3`. -/
theorem legendreSym_three_eq_ite (j : ℤ) :
    legendreSym 3 j = if j % 3 = 1 then 1 else if j % 3 = 2 then -1 else 0 := by
  rw [legendreSym_three_emod]
  have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hrem with h | h | h <;> rw [h] <;> decide

/-- $\left(\frac{j}{3}\right) = 1 \iff j \equiv 1 \pmod{3}$. -/
theorem legendreSym_three_eq_one_iff (j : ℤ) :
    legendreSym 3 j = 1 ↔ j ≡ 1 [ZMOD 3] := by
  rw [legendreSym_three_eq_ite, Int.ModEq]
  omega

/-- $\left(\frac{j}{3}\right) = -1 \iff j \equiv -1 \pmod{3}$. -/
theorem legendreSym_three_eq_neg_one_iff (j : ℤ) :
    legendreSym 3 j = -1 ↔ j ≡ -1 [ZMOD 3] := by
  rw [legendreSym_three_eq_ite, Int.ModEq]
  omega

/-- $\left(\frac{j}{3}\right) = 0 \iff j \equiv 0 \pmod{3}$. -/
theorem legendreSym_three_eq_zero_iff (j : ℤ) :
    legendreSym 3 j = 0 ↔ j ≡ 0 [ZMOD 3] := by
  rw [legendreSym_three_eq_ite, Int.ModEq]
  omega

/-- Periodicity $\left(\frac{j + 3}{3}\right) = \left(\frac{j}{3}\right)$. -/
theorem legendreSym_three_add_three (j : ℤ) :
    legendreSym 3 (j + 3) = legendreSym 3 j := by
  simp only [legendreSym_three_eq_ite, Int.add_emod_right]

/-- Oddness $\left(\frac{-j}{3}\right) = -\left(\frac{j}{3}\right)$. -/
theorem legendreSym_three_neg (j : ℤ) :
    legendreSym 3 (-j) = -legendreSym 3 j := by
  simp only [legendreSym_three_eq_ite]
  omega

/-- Complete three-cycle vanishing $\left(\frac{j}{3}\right) + \left(\frac{j + 1}{3}\right) +
\left(\frac{j + 2}{3}\right) = 0$ for every $j \in \mathbb{Z}$. -/
theorem legendreSym_three_cycle_sum (j : ℤ) :
    legendreSym 3 j + legendreSym 3 (j + 1) + legendreSym 3 (j + 2) = 0 := by
  simp only [legendreSym_three_eq_ite]
  omega

/-- Eisenstein's sine ratio formula modulo $3$:
$\left(\frac{j}{3}\right) = \frac{\sin(2\pi j / 3)}{\sin(2\pi / 3)}$. -/
theorem legendreSym_three_eq_sin_div_sin (j : ℤ) :
    (legendreSym 3 j : ℝ) = Real.sin (2 * Real.pi * j / 3) / Real.sin (2 * Real.pi / 3) := by
  have h := legendreSym_eq_prod_sin (p := 3) (by decide) j
  have hset : Finset.Ico (1 : ℕ) (3 / 2).succ = {1} := by decide
  rw [hset, Finset.prod_singleton] at h
  simpa using h

/-- Denominator-cleared cyclotomic characterization of $\left(\frac{j}{3}\right)$ over an
arbitrary commutative ring `R` containing an element `w` satisfying $w^2 + w + 1 = 0$. -/
theorem legendreSym_three_mul_sub_sq_of_sq_add_add_one {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) (j : ℤ) :
    (legendreSym 3 j : R) * (w - w ^ 2) =
      w ^ (j % 3).toNat - (w ^ 2) ^ (j % 3).toNat := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by calc
    w ^ 4 = w ^ 3 * w := by ring
    _ = w := by rw [hw3, one_mul]
  rw [legendreSym_three_eq_ite]
  have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hrem with h | h | h <;> rw [h]
  · simp
  · simp
  · simp only [show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one]
    change -1 * (w - w ^ 2) = w ^ 2 - (w ^ 2) ^ 2
    rw [show (w ^ 2) ^ 2 = w ^ 4 by ring, hw4]
    ring

private lemma pow_zpow_mod_three_eq {K : Type*} [Field K] {w : K}
    (hw : w ^ 2 + w + 1 = 0) (j : ℤ) :
    w ^ j = w ^ (j % 3).toNat ∧ w⁻¹ ^ j = (w ^ 2) ^ (j % 3).toNat := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hw
    exact one_ne_zero hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hinv : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hw3)
  have hdiv : j = (j % 3) + 3 * (j / 3) := by omega
  have hnonneg : (j % 3 : ℤ) = ((j % 3).toNat : ℤ) := by omega
  have hwj : w ^ j = w ^ (j % 3).toNat := by
    conv_lhs => rw [hdiv, zpow_add₀ hw0, hnonneg, zpow_natCast, zpow_mul, zpow_ofNat, hw3,
      one_zpow, mul_one]
  refine ⟨hwj, ?_⟩
  rw [inv_zpow, hwj, ← inv_pow, hinv]

/-- Denominator-cleared cyclotomic formula for $\left(\frac{j}{3}\right)$ over any field `K`
containing an element `w` satisfying $w^2 + w + 1 = 0$:
$\left(\frac{j}{3}\right) (w - w^{-1}) = w^j - w^{-j}$. -/
theorem legendreSym_three_mul_sub_inv_of_sq_add_add_one {K : Type*} [Field K] {w : K}
    (hw : w ^ 2 + w + 1 = 0) (j : ℤ) :
    (legendreSym 3 j : K) * (w - w⁻¹) = w ^ j - w⁻¹ ^ j := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hinv : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hw3)
  obtain ⟨hwj, hwinvj⟩ := pow_zpow_mod_three_eq hw j
  rw [hwj, hwinvj, hinv]
  exact legendreSym_three_mul_sub_sq_of_sq_add_add_one hw j

/-- Eisenstein's cyclotomic formula for $\left(\frac{j}{3}\right)$ over any field `K`
containing a root `w` of $w^2 + w + 1 = 0$ with $w - w^{-1} \neq 0$:
$$\left(\frac{j}{3}\right) = \frac{w^j - w^{-j}}{w - w^{-1}}.$$ -/
theorem legendreSym_three_eq_sub_inv_div_of_sq_add_add_one {K : Type*} [Field K] {w : K}
    (hw : w ^ 2 + w + 1 = 0) (hdiff : w - w⁻¹ ≠ 0) (j : ℤ) :
    (legendreSym 3 j : K) = (w ^ j - w⁻¹ ^ j) / (w - w⁻¹) :=
  (eq_div_iff hdiff).mpr (legendreSym_three_mul_sub_inv_of_sq_add_add_one hw j)

end LegendreThree

end ZMod

namespace IsPrimitiveRoot

/-- Eisenstein's cyclotomic formula for $\left(\frac{j}{3}\right)$ at any primitive cube root
of unity `w` in a field `K`:
$$\left(\frac{j}{3}\right) = \frac{w^j - w^{-j}}{w - w^{-1}}.$$ -/
theorem legendreSym_three_eq_sub_inv {K : Type*} [Field K] {w : K}
    (hw : IsPrimitiveRoot w 3) (j : ℤ) :
    (legendreSym 3 j : K) = (w ^ j - w⁻¹ ^ j) / (w - w⁻¹) := by
  have hsum : w ^ 2 + w + 1 = 0 := by
    have h := hw.geom_sum_eq_zero (by decide : 1 < 3)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using h
  have hw1 : w ≠ 1 := hw.ne_one (by decide : 1 < 3)
  have hw0 : w ≠ 0 := hw.ne_zero (by decide : 3 ≠ 0)
  have hdiff : w - w⁻¹ ≠ 0 := by
    intro h
    have hmul : (w - w⁻¹) * w = 0 := by rw [h, zero_mul]
    rw [sub_mul, inv_mul_cancel₀ hw0] at hmul
    have hsq : w ^ 2 = 1 := by linear_combination hmul
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hw1 rfl
    · norm_num at hsum
  exact ZMod.legendreSym_three_eq_sub_inv_div_of_sq_add_add_one hsum hdiff j

end IsPrimitiveRoot

namespace ZMod

section ComplexRoot

private lemma isPrimitiveRoot_exp_two_pi_I_div_three :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
  refine { pow_eq_one := ?_, dvd_of_pow_eq_one := ?_ }
  · rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; ring⟩
  · intro l hl
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at hl
    rcases hl with ⟨m, hm⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((l : ℂ) / 3) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination hm
    have hdiv : ((l : ℂ) / 3) = (m : ℂ) := mul_right_cancel₀ hpi hmul
    have hreal : (l : ℝ) = 3 * (m : ℝ) := by
      have := congrArg Complex.re hdiv
      simp only [Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re] at this
      linarith
    have hint : (l : ℤ) = 3 * m := by exact_mod_cast hreal
    exact ⟨m.toNat, by omega⟩

/-- Eisenstein's complex root-of-unity formula for $\left(\frac{j}{3}\right)$ with
$w = \exp(2\pi i / 3)$:
$$\left(\frac{j}{3}\right) = \frac{w^j - w^{-j}}{w - w^{-1}}.$$ -/
theorem legendreSym_three_eq_exp_sub_inv (j : ℤ) :
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (legendreSym 3 j : ℂ) = (w ^ j - w⁻¹ ^ j) / (w - w⁻¹) := by
  intro w
  exact isPrimitiveRoot_exp_two_pi_I_div_three.legendreSym_three_eq_sub_inv j

/-- Eisenstein's complex conjugate root-of-unity formula for $\left(\frac{j}{3}\right)$ with
$w = \exp(2\pi i / 3)$ and $\bar w = \mathrm{star}(w)$:
$$\left(\frac{j}{3}\right) = \frac{w^j - \bar{w}^j}{w - \bar{w}}.$$ -/
theorem legendreSym_three_eq_exp_sub_star (j : ℤ) :
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (legendreSym 3 j : ℂ) =
      (w ^ j - (starRingEnd ℂ w) ^ j) / (w - starRingEnd ℂ w) := by
  intro w
  have hstar : starRingEnd ℂ w = w⁻¹ := by
    dsimp [w]
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar]
  exact legendreSym_three_eq_exp_sub_inv j

end ComplexRoot

/-! ### 3. Concrete positive witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive witness of Eisenstein's sine product formula at $p = 5$ and $j = 2$, where
$\left(\frac{2}{5}\right) = -1$. -/
theorem legendreSym_five_two_eq_prod_sin :
    (@legendreSym 5 ⟨by decide⟩ 2 : ℝ) = -1 ∧
      (∏ n ∈ Finset.Ico (1 : ℕ) (5 / 2).succ,
        Real.sin (2 * Real.pi * n * (2 : ℤ) / 5) / Real.sin (2 * Real.pi * n / 5)) = -1 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hnot : ¬ IsSquare (2 : ZMod 5) := by
    have h2ne : (2 : ZMod 5) ≠ 0 := fun h ↦
      absurd (congrArg ZMod.val h) (by simp [show ZMod.val (2 : ZMod 5) = 2 from rfl])
    rw [ZMod.euler_criterion 5 h2ne]
    intro h
    exact absurd (congrArg ZMod.val h)
      (by simp [show (5 / 2 : ℕ) = 2 from rfl,
        show ZMod.val ((2 : ZMod 5) ^ 2) = 4 from rfl, ZMod.val_one])
  have hleg : legendreSym 5 2 = -1 := (legendreSym.eq_neg_one_iff 5).mpr hnot
  have hprod := legendreSym_eq_prod_sin (p := 5) (by decide) 2
  refine ⟨by exact_mod_cast hleg, ?_⟩
  simpa only [Nat.cast_ofNat] using (hprod.symm.trans (by exact_mod_cast hleg))

/-- Concrete positive witness of Eisenstein's complex root-of-unity formula modulo $3$ at
$j = 1, 2, -1$. -/
theorem legendreSym_three_eq_exp_sub_star_witness :
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (w ^ (1 : ℤ) - (starRingEnd ℂ w) ^ (1 : ℤ)) / (w - starRingEnd ℂ w) = 1 ∧
      (w ^ (2 : ℤ) - (starRingEnd ℂ w) ^ (2 : ℤ)) / (w - starRingEnd ℂ w) = -1 ∧
      (w ^ (-1 : ℤ) - (starRingEnd ℂ w) ^ (-1 : ℤ)) / (w - starRingEnd ℂ w) = -1 := by
  intro w
  refine ⟨?_, ?_, ?_⟩
  · have h1 : legendreSym 3 1 = 1 := by rw [legendreSym_three_eq_ite]; decide
    simpa [w, h1] using (legendreSym_three_eq_exp_sub_star 1).symm
  · have h2 : legendreSym 3 2 = -1 := by rw [legendreSym_three_eq_ite]; decide
    simpa [w, h2] using (legendreSym_three_eq_exp_sub_star 2).symm
  · have hm1 : legendreSym 3 (-1) = -1 := by rw [legendreSym_three_eq_ite]; decide
    simpa [w, hm1] using (legendreSym_three_eq_exp_sub_star (-1)).symm

/-- Sharpness counterexample at $p = 2$ for the `Finset.Ico 1 (p / 2).succ` product:
$\left(\frac{1}{2}\right) = 1$, whereas the `n = 1` factor vanishes. -/
theorem legendreSym_two_one_ne_prod_sin :
    (@legendreSym 2 ⟨by decide⟩ 1 : ℝ) ≠
      ∏ n ∈ Finset.Ico (1 : ℕ) (2 / 2).succ,
        Real.sin (2 * Real.pi * n * (1 : ℤ) / 2) / Real.sin (2 * Real.pi * n / 2) := by
  have hp2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hleg : (legendreSym 2 1 : ℝ) = 1 := by simp
  have hprod : (∏ n ∈ Finset.Ico (1 : ℕ) (2 / 2).succ,
      Real.sin (2 * Real.pi * n * (1 : ℤ) / 2) / Real.sin (2 * Real.pi * n / 2)) = 0 := by
    have hset : Finset.Ico (1 : ℕ) (2 / 2).succ = {1} := by decide
    rw [hset, Finset.prod_singleton]
    simp [Real.sin_pi]
  rw [hleg, hprod]
  exact one_ne_zero

/-- Sharpness counterexample at $p = 2$ for the `Finset.Icc 1 ((p - 1) / 2)` product:
$\left(\frac{2}{2}\right) = 0$, whereas the empty product equals $1$. -/
theorem legendreSym_two_two_ne_prod_sin_Icc :
    (@legendreSym 2 ⟨by decide⟩ 2 : ℝ) ≠
      ∏ n ∈ Finset.Icc (1 : ℕ) ((2 - 1) / 2),
        Real.sin (2 * Real.pi * n * (2 : ℤ) / 2) / Real.sin (2 * Real.pi * n / 2) := by
  have hp2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hleg : (legendreSym 2 2 : ℝ) = 0 := by
    have h0 : (legendreSym 2 2 : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff 2 2]
      exact (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    exact_mod_cast h0
  have hset : Finset.Icc (1 : ℕ) ((2 - 1) / 2) = ∅ := by decide
  rw [hleg, hset, Finset.prod_empty]
  exact zero_ne_one

/-- Sharpness counterexample over $\mathbb{Z}/3\mathbb{Z}$: $w = 1$ satisfies $w^2 + w + 1 = 0$
yet $w - w^{-1} = 0$, so the division formula fails without $w - w^{-1} \neq 0$. -/
theorem legendreSym_three_zmod_three_ne_sub_inv_div :
    (1 : ZMod 3) ^ 2 + (1 : ZMod 3) + 1 = 0 ∧
      (legendreSym 3 1 : ZMod 3) ≠
        ((1 : ZMod 3) ^ (1 : ℤ) - (1 : ZMod 3)⁻¹ ^ (1 : ℤ)) /
          ((1 : ZMod 3) - (1 : ZMod 3)⁻¹) := by
  refine ⟨by decide, ?_⟩
  simp

end Witnesses

end ZMod
