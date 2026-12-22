module

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Defs
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.NumberTheory.Diophantine.ErdosStraus.JacobiObstruction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type I and Type II Erdős–Straus Solutions, Prime Dichotomy, and Square Obstructions

Structural classification of Erdős–Straus solutions $4 / n = 1 / x + 1 / y + 1 / z$ into Type~I
($\gcd(a, x) = \gcd(a, y) = 1$, $\gcd(a, z) = a$) and Type~II ($\gcd(a, x) = 1$,
$\gcd(a, y) = \gcd(a, z) = a$), together with the Monks–Velingker prime dichotomy and the
Schinzel–Yamamoto square obstruction, all proved under standard Lean axioms.

## Main results

- `PaperLib.Nat.IsErdosStrausSol.not_all_dvd`: no solution `(x, y, z)` for `a` has `a ∣ x, y, z`.
- `PaperLib.Nat.IsErdosStrausTypeIISol.swap_yz`, `PaperLib.Nat.IsErdosStrausTypeIISol.lt_y`,
  `PaperLib.Nat.IsErdosStrausTypeIISol.lt_z`: Type~II symmetry and strict bounds `x < y`, `x < z`.
- `PaperLib.Nat.IsErdosStrausTypeISol.swap_xy`, `PaperLib.Nat.IsErdosStrausTypeISol.lt_z_left`,
  `PaperLib.Nat.IsErdosStrausTypeISol.lt_z_right`: Type~I symmetry and strict bounds `x < z`,
  `y < z`.
- `PaperLib.Nat.IsErdosStrausSol.not_sq_dvd_z`, `PaperLib.Nat.IsErdosStrausSol.not_sq_dvd_x`,
  `PaperLib.Nat.IsErdosStrausSol.not_sq_dvd_y`: $p^2$-freeness for prime denominators.
- `PaperLib.Nat.IsErdosStrausSol.not_typeI_and_typeII`,
  `PaperLib.Nat.IsErdosStrausSol.typeI_or_typeII_of_sorted_prime`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_iff_hasTypeI_or_hasTypeII_of_prime`: exclusivity
  (`2 ≤ a`) and prime dichotomy between Type~I and Type~II solutions.
- `PaperLib.Nat.not_isErdosStrausTypeISol_sq`, `PaperLib.Nat.not_isErdosStrausTypeIISol_sq`,
  `PaperLib.Nat.not_hasErdosStrausTypeI_sq`, `PaperLib.Nat.not_hasErdosStrausTypeII_sq`,
  `PaperLib.Nat.not_hasErdosStrausTypeI_or_hasTypeII_sq`: Schinzel–Yamamoto square obstructions.
- `PaperLib.Nat.isErdosStrausSol_four_two_three_six`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_four`,
  `PaperLib.Nat.isErdosStrausSol_nine_three_twelve_thirtysix`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_nine`,
  `PaperLib.Nat.hasThreeTermEgyptianRep_four_sq_sharpness`: sorted sharpness examples for `2 ^ 2`
  and `3 ^ 2`.

## References

- R. C. Vaughan, *On a problem of Erdős, Straus and Schinzel*, Mathematika **17** (1970), no. 2,
  193–198, DOI `10.1112/s0025579300002886`.
- R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 1994,
  DOI `10.1007/978-1-4899-3585-4`; 3rd ed., Springer, 2004, DOI `10.1007/978-0-387-26677-0`.
- C. Elsholtz and T. Tao, *Counting the Number of Solutions to the Erdős–Straus Equation on Unit
  Fractions*, J. Austral. Math. Soc. **94** (2013), no. 1, 50–105,
  DOI `10.1017/s1446788712000468`.
* Miguel Angel Lopez, *A Complete Congruence System for the Erdos-Straus Conjecture*,
  arXiv:2404.01508 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. Monks–Velingker Structural Bounds and Prime Dichotomy -/

/-- No Erdős–Straus solution `(x, y, z)` for `a` has `a` dividing all three of `x`, `y`, `z`,
since dividing out `a ^ 3` would produce an Erdős–Straus solution for `1`. -/
theorem IsErdosStrausSol.not_all_dvd {a x y z : ℕ} (h : IsErdosStrausSol a x y z) :
    ¬ (a ∣ x ∧ a ∣ y ∧ a ∣ z) := by
  rintro ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩, ⟨z₁, rfl⟩⟩
  have ha : 0 < a := h.pos_n
  have hx₁ : 0 < x₁ := Nat.pos_of_mul_pos_left h.pos_x
  have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left h.pos_y
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left h.pos_z
  have heq₁ : 4 * x₁ * y₁ * z₁ = 1 * (x₁ * y₁ + x₁ * z₁ + y₁ * z₁) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a ^ 3) (by
      calc a ^ 3 * (4 * x₁ * y₁ * z₁) = 4 * (a * x₁) * (a * y₁) * (a * z₁) := by ring
        _ = a * (a * x₁ * (a * y₁) + a * x₁ * (a * z₁) + a * y₁ * (a * z₁)) := h.eq
        _ = a ^ 3 * (1 * (x₁ * y₁ + x₁ * z₁ + y₁ * z₁)) := by ring)
  exact not_hasThreeTermEgyptianRep_four_one
    (isErdosStrausSol_iff.mpr ⟨Nat.one_pos, hx₁, hy₁, hz₁, heq₁⟩).hasThreeTermEgyptianRep

/-- Exchanging `y` and `z` preserves Type II Erdős–Straus solutions. -/
theorem IsErdosStrausTypeIISol.swap_yz {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    IsErdosStrausTypeIISol a x z y :=
  isErdosStrausTypeIISol_iff.mpr ⟨h.sol.swap_yz, h.gcd_x, h.gcd_z, h.gcd_y⟩

/-- Every Type II Erdős–Straus solution `(x, y, z)` for `a` satisfies `x < y`. -/
theorem IsErdosStrausTypeIISol.lt_y {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    x < y := by
  obtain ⟨y₁, hy⟩ := h.dvd_y
  obtain ⟨z₁, hz⟩ := h.dvd_z
  have ha : 0 < a := h.sol.pos_n
  have hx : 0 < x := h.sol.pos_x
  have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left (hy ▸ h.sol.pos_y)
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ h.sol.pos_z)
  have heq : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + a * y₁ * z₁ :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < a ^ 2) (by
      calc a ^ 2 * (4 * x * y₁ * z₁) = 4 * x * (a * y₁) * (a * z₁) := by ring
        _ = 4 * x * y * z := by rw [← hy, ← hz]
        _ = a * (x * y + x * z + y * z) := h.sol.eq
        _ = a * (x * (a * y₁) + x * (a * z₁) + (a * y₁) * (a * z₁)) := by rw [hy, hz]
        _ = a ^ 2 * (x * (y₁ + z₁) + a * y₁ * z₁) := by ring)
  have hmul_lt : y₁ + z₁ + z₁ < 4 * y₁ * z₁ := by
    have h1 : y₁ ≤ y₁ * z₁ := Nat.le_mul_of_pos_right y₁ hz₁
    have h2 : z₁ ≤ y₁ * z₁ := Nat.le_mul_of_pos_left z₁ hy₁
    have h3 : 1 ≤ y₁ * z₁ := Nat.mul_pos hy₁ hz₁
    have h4 : 4 * (y₁ * z₁) = 4 * y₁ * z₁ := by ring
    omega
  have hlt : x * (y₁ + z₁) + x * z₁ < 4 * x * y₁ * z₁ := by
    calc x * (y₁ + z₁) + x * z₁ = x * (y₁ + z₁ + z₁) := by ring
      _ < x * (4 * y₁ * z₁) := Nat.mul_lt_mul_of_pos_left hmul_lt hx
      _ = 4 * x * y₁ * z₁ := by ring
  have hmul : x * z₁ < y * z₁ := by
    rw [hy]
    calc x * z₁ < 4 * x * y₁ * z₁ - x * (y₁ + z₁) := by omega
      _ = a * y₁ * z₁ := by omega
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Every Type II Erdős–Straus solution `(x, y, z)` for `a` satisfies `x < z`. -/
theorem IsErdosStrausTypeIISol.lt_z {a x y z : ℕ} (h : IsErdosStrausTypeIISol a x y z) :
    x < z :=
  h.swap_yz.lt_y

/-- Exchanging `x` and `y` preserves Type I Erdős–Straus solutions. -/
theorem IsErdosStrausTypeISol.swap_xy {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    IsErdosStrausTypeISol a y x z :=
  isErdosStrausTypeISol_iff.mpr ⟨h.sol.swap_xy, h.gcd_y, h.gcd_x, h.gcd_z⟩

private lemma typeISol_params {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    ∃ z₁ k : ℕ, 0 < z₁ ∧ 0 < k ∧ z = a * z₁ ∧ 4 * z₁ - 1 = a * k ∧ k * x * y = z₁ * (x + y) := by
  obtain ⟨z₁, hz⟩ := h.dvd_z
  have ha : 0 < a := h.sol.pos_n
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ h.sol.pos_z)
  have heq : 4 * x * y * z₁ = x * y + a * z₁ * (x + y) :=
    Nat.eq_of_mul_eq_mul_left ha (by
      calc a * (4 * x * y * z₁) = 4 * x * y * (a * z₁) := by ring
        _ = 4 * x * y * z := by rw [← hz]
        _ = a * (x * y + x * z + y * z) := h.sol.eq
        _ = a * (x * y + x * (a * z₁) + y * (a * z₁)) := by rw [hz]
        _ = a * (x * y + a * z₁ * (x + y)) := by ring)
  have heq_sub : x * y * (4 * z₁ - 1) = a * (z₁ * (x + y)) := by
    have hmul : x * y + a * (z₁ * (x + y)) = 4 * x * y * z₁ := by linarith
    have hassoc : x * y * (4 * z₁) = 4 * x * y * z₁ := by ring
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hassoc, ← hmul, Nat.add_sub_cancel_left]
  have hcop : a.Coprime (x * y) := Nat.Coprime.mul_right h.gcd_x h.gcd_y
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_left ⟨z₁ * (x + y), heq_sub⟩
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ by omega : 0 < a * k)
  have hkxy : k * x * y = z₁ * (x + y) :=
    Nat.eq_of_mul_eq_mul_left ha (by
      calc a * (k * x * y) = x * y * (a * k) := by ring
        _ = x * y * (4 * z₁ - 1) := by rw [← hk]
        _ = a * (z₁ * (x + y)) := heq_sub)
  exact ⟨z₁, k, hz₁, hk_pos, hz, hk, hkxy⟩

/-- Every Type I Erdős–Straus solution `(x, y, z)` for `a` satisfies `y < z`. -/
theorem IsErdosStrausTypeISol.lt_z_right {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    y < z := by
  obtain ⟨z₁, k, hz₁, -, hz, hk, hkxy⟩ := typeISol_params h
  have hx : 0 < x := h.sol.pos_x
  have hzx_lt : z₁ * y < k * x * y := by
    have hzx_pos : 0 < z₁ * x := Nat.mul_pos hz₁ hx
    linarith
  have hzx : z₁ < k * x := Nat.lt_of_mul_lt_mul_right hzx_lt
  obtain ⟨d, hd_pos, hkx_eq⟩ : ∃ d : ℕ, 0 < d ∧ k * x = z₁ + d :=
    ⟨k * x - z₁, by omega, by omega⟩
  have hdky : d * (k * y) = z₁ ^ 2 + d * z₁ := by
    have hmul : (z₁ + d) * k * y = z₁ * (z₁ + d) + z₁ * k * y := by
      calc (z₁ + d) * k * y = k * (k * x * y) := by rw [← hkx_eq]; ring
        _ = k * (z₁ * (x + y)) := by rw [hkxy]
        _ = z₁ * (k * x) + z₁ * k * y := by ring
        _ = z₁ * (z₁ + d) + z₁ * k * y := by rw [hkx_eq]
    nlinarith
  have hky_le : k * y ≤ z₁ * (z₁ + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ hd_pos
    calc d * (k * y) = z₁ ^ 2 + d * z₁ := hdky
      _ ≤ d * z₁ ^ 2 + d * z₁ := by
          have hz1_le : z₁ ^ 2 ≤ d * z₁ ^ 2 := Nat.le_mul_of_pos_left (z₁ ^ 2) hd_pos
          omega
      _ = d * (z₁ * (z₁ + 1)) := by ring
  have hlt_sub : z₁ + 1 < 4 * z₁ - 1 := by omega
  have hky_lt_kz : k * y < k * z := by
    calc k * y ≤ z₁ * (z₁ + 1) := hky_le
      _ < z₁ * (4 * z₁ - 1) := Nat.mul_lt_mul_of_pos_left hlt_sub hz₁
      _ = z₁ * (a * k) := by rw [hk]
      _ = k * (a * z₁) := by ring
      _ = k * z := by rw [← hz]
  exact Nat.lt_of_mul_lt_mul_left hky_lt_kz

/-- Every Type I Erdős–Straus solution `(x, y, z)` for `a` satisfies `x < z`. -/
theorem IsErdosStrausTypeISol.lt_z_left {a x y z : ℕ} (h : IsErdosStrausTypeISol a x y z) :
    x < z :=
  h.swap_xy.lt_z_right

private lemma sol_sq_dvd_z_eq {p x y z w : ℕ} (hp : p.Prime) (h : IsErdosStrausSol p x y z)
    (hw : z = p ^ 2 * w) : 4 * p * w * x * y = x * y + p ^ 2 * w * (x + y) :=
  Nat.eq_of_mul_eq_mul_left hp.pos (by
    calc p * (4 * p * w * x * y) = 4 * x * y * (p ^ 2 * w) := by ring
      _ = 4 * x * y * z := by rw [← hw]
      _ = p * (x * y + x * z + y * z) := h.eq
      _ = p * (x * y + x * (p ^ 2 * w) + y * (p ^ 2 * w)) := by rw [hw]
      _ = p * (x * y + p ^ 2 * w * (x + y)) := by ring)

private lemma not_sq_dvd_z_of_dvd_y {p x y z w : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSol p x y z) (hw : z = p ^ 2 * w)
    (h1 : 4 * p * w * x * y = x * y + p ^ 2 * w * (x + y)) (hy : p ∣ y) : False := by
  have hpx : ¬ p ∣ x := fun hpx ↦ h.not_all_dvd ⟨hpx, hy, ⟨p * w, by rw [hw]; ring⟩⟩
  have hcop_x_p2 : x.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpx).symm.pow_right 2
  have hw_pos : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ h.pos_z)
  have hx_pos : 0 < x := h.pos_x
  obtain ⟨y₁, hy₁_eq⟩ := hy
  have hy₁_pos : 0 < y₁ := Nat.pos_of_mul_pos_left (hy₁_eq ▸ h.pos_y)
  have h2 : 4 * p * w * x * y₁ = x * y₁ + p * w * x + p ^ 2 * w * y₁ :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc p * (4 * p * w * x * y₁) = 4 * p * w * x * (p * y₁) := by ring
        _ = 4 * p * w * x * y := by rw [← hy₁_eq]
        _ = x * (p * y₁) + p ^ 2 * w * (x + p * y₁) := by rw [h1, hy₁_eq]
        _ = p * (x * y₁ + p * w * x + p ^ 2 * w * y₁) := by ring)
  have hp_tail : p ∣ p * w * x + p ^ 2 * w * y₁ := ⟨w * x + p * w * y₁, by ring⟩
  have hp_sum : p ∣ x * y₁ + (p * w * x + p ^ 2 * w * y₁) := ⟨4 * w * x * y₁, by linarith⟩
  have hp_y₁ : p ∣ y₁ := (hp.dvd_mul.mp ((Nat.dvd_add_left hp_tail).mp hp_sum)).resolve_left hpx
  obtain ⟨y₂, hy₂_eq⟩ := hp_y₁
  have hy₂_pos : 0 < y₂ := Nat.pos_of_mul_pos_left (hy₂_eq ▸ hy₁_pos)
  have h3 : 4 * p * w * x * y₂ = x * (y₂ + w) + p ^ 2 * w * y₂ :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc p * (4 * p * w * x * y₂) = 4 * p * w * x * (p * y₂) := by ring
        _ = 4 * p * w * x * y₁ := by rw [← hy₂_eq]
        _ = x * (p * y₂) + p * w * x + p ^ 2 * w * (p * y₂) := by rw [h2, hy₂_eq]
        _ = p * (x * (y₂ + w) + p ^ 2 * w * y₂) := by ring)
  have hx_dvd : x ∣ p ^ 2 * (w * y₂) := by
    have hsub : x * (y₂ + w) + p ^ 2 * (w * y₂) = x * (4 * p * w * y₂) := by linarith
    refine ⟨4 * p * w * y₂ - (y₂ + w), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    exact Nat.eq_sub_of_add_eq' hsub
  obtain ⟨k, hk⟩ := hcop_x_p2.dvd_of_dvd_mul_left hx_dvd
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ Nat.mul_pos hw_pos hy₂_pos)
  have h4 : 4 * p * x * k = y₂ + w + p ^ 2 * k :=
    Nat.eq_of_mul_eq_mul_left hx_pos (by
      calc x * (4 * p * x * k) = 4 * p * x * (x * k) := by ring
        _ = 4 * p * w * x * y₂ := by rw [← hk]; ring
        _ = x * (y₂ + w) + p ^ 2 * (w * y₂) := by rw [h3]; ring
        _ = x * (y₂ + w) + p ^ 2 * (x * k) := by rw [hk]
        _ = x * (y₂ + w + p ^ 2 * k) := by ring)
  have hp_lt_4x : p < 4 * x :=
    Nat.lt_of_mul_lt_mul_left (by nlinarith [Nat.mul_pos hp.pos hk_pos] :
      p * k * p < p * k * (4 * x))
  obtain ⟨c, hc_pos, h4x_eq⟩ : ∃ c : ℕ, 0 < c ∧ 4 * x = p + c :=
    ⟨4 * x - p, by omega, by omega⟩
  have hy₂w_eq : y₂ + w = p * k * c := by
    have h4x_mul : p * (4 * x) * k = y₂ + w + p ^ 2 * k := by linarith
    rw [h4x_eq] at h4x_mul
    nlinarith
  have hy₂w_le : y₂ + w ≤ w * y₂ + 1 := by nlinarith [hy₂_pos, hw_pos]
  have h_upper : 4 * p * k * c ≤ (p + c) * k + 4 := by
    calc 4 * p * k * c = 4 * (y₂ + w) := by rw [hy₂w_eq]; ring
      _ ≤ 4 * (w * y₂ + 1) := by omega
      _ = 4 * x * k + 4 := by rw [hk]; ring
      _ = (p + c) * k + 4 := by rw [h4x_eq]
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ, p = p' + 2 := ⟨p - 2, by omega⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hp', hc', hk'] at h_upper
  ring_nf at h_upper
  omega

/-- For a prime `p`, no Erdős–Straus solution `(x, y, z)` for `p` satisfies `p ^ 2 ∣ z`. -/
theorem IsErdosStrausSol.not_sq_dvd_z {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSol p x y z) : ¬ p ^ 2 ∣ z := by
  rintro ⟨w, hw⟩
  have h1 := sol_sq_dvd_z_eq hp h hw
  have hp_tail : p ∣ p ^ 2 * w * (x + y) := ⟨p * w * (x + y), by ring⟩
  have hp_sum : p ∣ x * y + p ^ 2 * w * (x + y) := ⟨4 * w * x * y, by linarith⟩
  rcases hp.dvd_mul.mp ((Nat.dvd_add_left hp_tail).mp hp_sum) with hpx | hpy
  · have h1_swap : 4 * p * w * y * x = y * x + p ^ 2 * w * (y + x) := by linarith
    exact not_sq_dvd_z_of_dvd_y hp h.swap_xy hw h1_swap hpx
  · exact not_sq_dvd_z_of_dvd_y hp h hw h1 hpy

/-- For a prime `p`, no Erdős–Straus solution `(x, y, z)` for `p` satisfies `p ^ 2 ∣ x`. -/
theorem IsErdosStrausSol.not_sq_dvd_x {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSol p x y z) : ¬ p ^ 2 ∣ x :=
  h.swap_xz.not_sq_dvd_z hp

/-- For a prime `p`, no Erdős–Straus solution `(x, y, z)` for `p` satisfies `p ^ 2 ∣ y`. -/
theorem IsErdosStrausSol.not_sq_dvd_y {p x y z : ℕ} (hp : p.Prime)
    (h : IsErdosStrausSol p x y z) : ¬ p ^ 2 ∣ y :=
  h.swap_yz.not_sq_dvd_z hp

/-- For `2 ≤ a`, no triple `(x, y, z)` can be simultaneously a Type I and Type II Erdős–Straus
solution for `a`. -/
theorem IsErdosStrausSol.not_typeI_and_typeII {a x y z : ℕ} (ha : 2 ≤ a) :
    ¬ (IsErdosStrausTypeISol a x y z ∧ IsErdosStrausTypeIISol a x y z) := by
  rintro ⟨hI, hII⟩
  have h1 : a.gcd y = 1 := hI.gcd_y
  have h2 : a.gcd y = a := hII.gcd_y
  omega

private lemma gcd_eq_of_prime_dvd {p t : ℕ} (h : p ∣ t) : p.gcd t = p :=
  Nat.gcd_eq_left h

private lemma gcd_eq_one_of_prime_not_dvd {p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ t) : p.gcd t = 1 :=
  hp.coprime_iff_not_dvd.mpr h

/-- **Monks–Velingker prime dichotomy**: every sorted Erdős–Straus solution `x ≤ y ≤ z` for a
prime `p` is either a Type I solution or a Type II solution. -/
theorem IsErdosStrausSol.typeI_or_typeII_of_sorted_prime {p x y z : ℕ} (hp : p.Prime)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : IsErdosStrausSol p x y z) :
    IsErdosStrausTypeISol p x y z ∨ IsErdosStrausTypeIISol p x y z := by
  have h_not_none : ¬ (¬ p ∣ x ∧ ¬ p ∣ y ∧ ¬ p ∣ z) := by
    rintro ⟨hnx, hny, hnz⟩
    rcases eq_or_ne p 2 with rfl | hp2
    · have hx2 : x % 2 = 1 := Nat.mod_two_ne_zero.mp (fun hx0 ↦ hnx (Nat.dvd_of_mod_eq_zero hx0))
      have hy2 : y % 2 = 1 := Nat.mod_two_ne_zero.mp (fun hy0 ↦ hny (Nat.dvd_of_mod_eq_zero hy0))
      have hz2 : z % 2 = 1 := Nat.mod_two_ne_zero.mp (fun hz0 ↦ hnz (Nat.dvd_of_mod_eq_zero hz0))
      have heq' : 2 * (x * y * z) = x * y + x * z + y * z :=
        Nat.eq_of_mul_eq_mul_left Nat.two_pos (by linarith [h.eq])
      have hmod := congr_arg (· % 2) heq'
      simp [Nat.add_mod, Nat.mul_mod, hx2, hy2, hz2] at hmod
    · have hp4 : ¬ p ∣ 4 := fun h4 ↦ by
        have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using h4 : p ∣ 2 ^ 2)
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)
      have hp_dvd_prod : p ∣ 4 * (x * (y * z)) := ⟨x * y + x * z + y * z, by linarith [h.eq]⟩
      have hp_xyz : p ∣ x * (y * z) := (hp.dvd_mul.mp hp_dvd_prod).resolve_left hp4
      rcases hp.dvd_mul.mp hp_xyz with hpx | hpyz
      · exact hnx hpx
      · rcases hp.dvd_mul.mp hpyz with hpy | hpz
        · exact hny hpy
        · exact hnz hpz
  by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> by_cases hpz : p ∣ z
  · exact (h.not_all_dvd ⟨hpx, hpy, hpz⟩).elim
  · exact absurd (isErdosStrausTypeIISol_iff.mpr ⟨h.swap_xz,
      gcd_eq_one_of_prime_not_dvd hp hpz, gcd_eq_of_prime_dvd hpy,
      gcd_eq_of_prime_dvd hpx⟩).lt_z (by omega)
  · exact absurd (isErdosStrausTypeIISol_iff.mpr ⟨h.swap_xy,
      gcd_eq_one_of_prime_not_dvd hp hpy, gcd_eq_of_prime_dvd hpx,
      gcd_eq_of_prime_dvd hpz⟩).lt_y (by omega)
  · exact absurd (isErdosStrausTypeISol_iff.mpr ⟨h.swap_xz,
      gcd_eq_one_of_prime_not_dvd hp hpz, gcd_eq_one_of_prime_not_dvd hp hpy,
      gcd_eq_of_prime_dvd hpx⟩).lt_z_left (by omega)
  · exact Or.inr (isErdosStrausTypeIISol_iff.mpr ⟨h, gcd_eq_one_of_prime_not_dvd hp hpx,
      gcd_eq_of_prime_dvd hpy, gcd_eq_of_prime_dvd hpz⟩)
  · exact absurd (isErdosStrausTypeISol_iff.mpr ⟨h.swap_yz,
      gcd_eq_one_of_prime_not_dvd hp hpx, gcd_eq_one_of_prime_not_dvd hp hpz,
      gcd_eq_of_prime_dvd hpy⟩).lt_z_right (by omega)
  · exact Or.inl (isErdosStrausTypeISol_iff.mpr ⟨h, gcd_eq_one_of_prime_not_dvd hp hpx,
      gcd_eq_one_of_prime_not_dvd hp hpy, gcd_eq_of_prime_dvd hpz⟩)
  · exact (h_not_none ⟨hpx, hpy, hpz⟩).elim

/-- A prime `p` admits a three-term Egyptian fraction representation `4 / p` if and only if
it admits a Type I solution or a Type II solution. -/
theorem hasThreeTermEgyptianRep_four_iff_hasTypeI_or_hasTypeII_of_prime {p : ℕ} (hp : p.Prime) :
    HasThreeTermEgyptianRep 4 p ↔ HasErdosStrausTypeI p ∨ HasErdosStrausTypeII p := by
  constructor
  · intro h
    obtain ⟨x, y, z, hxy, hyz, hsol⟩ := hasThreeTermEgyptianRep_four_iff_exists_sorted.mp h
    rcases hsol.typeI_or_typeII_of_sorted_prime hp hxy hyz with hI | hII
    · exact Or.inl (hasErdosStrausTypeI_iff.mpr ⟨x, y, z, hxy, hyz, hI⟩)
    · exact Or.inr (hasErdosStrausTypeII_iff.mpr ⟨x, y, z, hxy, hyz, hII⟩)
  · rintro (hI | hII)
    · exact hI.hasThreeTermEgyptianRep
    · exact hII.hasThreeTermEgyptianRep

/-! ### 2. Schinzel–Yamamoto Square Obstruction and Sharpness -/

private lemma pos_of_sq_sol {m x y z : ℕ} (h : IsErdosStrausSol (m ^ 2) x y z) : 0 < m := by
  have hm2_le : 2 ≤ m ^ 2 := h.two_le
  by_contra hm0
  have hm_zero : m = 0 := by omega
  rw [hm_zero] at hm2_le
  omega

private lemma gcd_factor_sum_eq {A B u v : ℕ} (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (heq : A * u * v = B * (u + v)) :
    ∃ g u₀ v₀ w : ℕ, 0 < g ∧ 0 < u₀ ∧ 0 < v₀ ∧ 0 < w ∧
      u₀.Coprime v₀ ∧ B = u₀ * v₀ * w ∧ A * g = w * (u₀ + v₀) := by
  set g := u.gcd v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  set u₀ := u / g
  set v₀ := v / g
  have hu_eq : g * u₀ = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hv_eq : g * v₀ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hu₀ : 0 < u₀ := Nat.pos_of_mul_pos_left (hu_eq.symm ▸ hu)
  have hv₀ : 0 < v₀ := Nat.pos_of_mul_pos_left (hv_eq.symm ▸ hv)
  have hcop_uv : u₀.Coprime v₀ := Nat.coprime_div_gcd_div_gcd hg
  have heq0 : A * g * (u₀ * v₀) = B * (u₀ + v₀) :=
    Nat.eq_of_mul_eq_mul_left hg (by
      calc g * (A * g * (u₀ * v₀)) = A * (g * u₀) * (g * v₀) := by ring
        _ = B * (g * u₀ + g * v₀) := by rw [hu_eq, hv_eq, heq]
        _ = g * (B * (u₀ + v₀)) := by ring)
  have hcop_prod : (u₀ * v₀).Coprime (u₀ + v₀) :=
    (Nat.coprime_self_add_right.mpr hcop_uv).mul_left
      (by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hcop_uv.symm)
  obtain ⟨w, hw⟩ := hcop_prod.dvd_of_dvd_mul_right ⟨A * g, by rw [← heq0]; ring⟩
  have hw_pos : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hB)
  have hAg : A * g = w * (u₀ + v₀) :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu₀ hv₀) (by
      calc u₀ * v₀ * (A * g) = A * g * (u₀ * v₀) := by ring
        _ = u₀ * v₀ * (w * (u₀ + v₀)) := by rw [heq0, hw]; ring)
  exact ⟨g, u₀, v₀, w, hg, hu₀, hv₀, hw_pos, hcop_uv, hw, hAg⟩

/-- **Schinzel–Yamamoto square obstruction (Type I)**: no perfect square `m ^ 2` admits a Type I
Erdős–Straus solution `(x, y, z)`. -/
theorem not_isErdosStrausTypeISol_sq (m x y z : ℕ) :
    ¬ IsErdosStrausTypeISol (m ^ 2) x y z := by
  intro h
  have hm : 0 < m := pos_of_sq_sol h.sol
  obtain ⟨z₁, k, hz₁, hk_pos, -, hk, hkxy⟩ := typeISol_params h
  obtain ⟨g, x₀, y₀, w, _, hx₀, hy₀, hw_pos, _, hw, hkg⟩ :=
    gcd_factor_sum_eq hz₁ h.sol.pos_x h.sol.pos_y hkxy
  have hM_eq : 4 * (x₀ * y₀) * w - 1 = m ^ 2 * k := by rw [Nat.mul_assoc, ← hw]; exact hk
  have h4w : 4 * (x₀ * y₀) * w = m ^ 2 * k + 1 := by omega
  have hcop_mk_all : (m ^ 2 * k).Coprime (4 * (x₀ * y₀) * w) := by
    rw [Nat.Coprime]
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp
      (h4w ▸ Nat.gcd_dvd_right (m ^ 2 * k) (4 * (x₀ * y₀) * w)))
  have hcop_k : k.Coprime (4 * (x₀ * y₀) * w) := hcop_mk_all.coprime_dvd_left (dvd_mul_left _ _)
  have hcop_mw : m.Coprime w :=
    ((hcop_mk_all.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_left
      (dvd_pow_self m (by decide : 2 ≠ 0))).coprime_dvd_right (dvd_mul_left _ _)
  have hcop_k2 : k.Coprime 2 := hcop_k.coprime_dvd_right ⟨2 * (x₀ * y₀) * w, by ring⟩
  have hcop_kx₀ : k.Coprime x₀ := hcop_k.coprime_dvd_right ⟨4 * y₀ * w, by ring⟩
  have hcop_kw : k.Coprime w := hcop_k.coprime_dvd_right ⟨4 * (x₀ * y₀), by ring⟩
  have hJ_neg : jacobiSym (-(w : ℤ)) (m ^ 2 * k) = -1 :=
    hM_eq ▸ jacobiSym_neg_four_mul_sub_one (Nat.mul_pos hx₀ hy₀) hw_pos
  have hmod_z : (-(w : ℤ)) % (k : ℤ) = ((2 * (w : ℤ) * x₀) ^ 2) % (k : ℤ) := by
    refine (Int.modEq_iff_dvd.mpr ⟨4 * (w : ℤ) * x₀ * g - w * m ^ 2, ?_⟩).eq
    have hkg_z : (k : ℤ) * g = w * (x₀ + y₀) := by exact_mod_cast hkg
    have h4w_z : 4 * ((x₀ : ℤ) * y₀) * w = m ^ 2 * k + 1 := by exact_mod_cast h4w
    calc (2 * (w : ℤ) * x₀) ^ 2 - (-(w : ℤ))
        = 4 * w * x₀ * (w * (x₀ + y₀)) - w * (4 * ((x₀ : ℤ) * y₀) * w) + w := by ring
      _ = 4 * w * x₀ * ((k : ℤ) * g) - w * ((m : ℤ) ^ 2 * k + 1) + w := by rw [← hkg_z, h4w_z]
      _ = (k : ℤ) * (4 * (w : ℤ) * x₀ * g - w * m ^ 2) := by ring
  have hgcd_wm : (-(w : ℤ)).gcd m = 1 := by
    simp only [Int.gcd_eq_natAbs, Int.natAbs_neg, Int.natAbs_natCast]; exact hcop_mw.symm
  have hgcd_2wx_k : (2 * (w : ℤ) * x₀).gcd k = 1 := by
    have heq_cast : (2 * (w : ℤ) * x₀) = ((2 * w * x₀ : ℕ) : ℤ) := by push_cast; ring
    rw [heq_cast, Int.gcd_natCast_natCast]
    exact ((hcop_k2.mul_right hcop_kw).mul_right hcop_kx₀).symm
  have hJ_pos : jacobiSym (-(w : ℤ)) (m ^ 2 * k) = 1 := by
    rw [jacobiSym.mul_right' (-(w : ℤ)) (pow_ne_zero 2 hm.ne') hk_pos.ne',
      jacobiSym.pow_right (-(w : ℤ)) m 2, jacobiSym.sq_one hgcd_wm, one_mul,
      jacobiSym.mod_left' hmod_z, jacobiSym.sq_one' hgcd_2wx_k]
  rw [hJ_pos] at hJ_neg
  omega

/-- **Schinzel–Yamamoto square obstruction (Type II)**: no perfect square `m ^ 2` admits a
Type II Erdős–Straus solution `(x, y, z)`. -/
theorem not_isErdosStrausTypeIISol_sq (m x y z : ℕ) :
    ¬ IsErdosStrausTypeIISol (m ^ 2) x y z := by
  intro h
  have hm2_pos : 0 < m ^ 2 := h.sol.pos_n
  obtain ⟨y₁, hy⟩ := h.dvd_y
  obtain ⟨z₁, hz⟩ := h.dvd_z
  have hx : 0 < x := h.sol.pos_x
  have hy₁ : 0 < y₁ := Nat.pos_of_mul_pos_left (hy ▸ h.sol.pos_y)
  have hz₁ : 0 < z₁ := Nat.pos_of_mul_pos_left (hz ▸ h.sol.pos_z)
  have heq : 4 * x * y₁ * z₁ = x * (y₁ + z₁) + m ^ 2 * y₁ * z₁ :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m ^ 2) ^ 2) (by
      calc (m ^ 2) ^ 2 * (4 * x * y₁ * z₁) = 4 * x * y * z := by rw [hy, hz]; ring
        _ = m ^ 2 * (x * y + x * z + y * z) := h.sol.eq
        _ = (m ^ 2) ^ 2 * (x * (y₁ + z₁) + m ^ 2 * y₁ * z₁) := by rw [hy, hz]; ring)
  have hm2_lt : m ^ 2 < 4 * x := Nat.lt_of_mul_lt_mul_right
    (by nlinarith [Nat.mul_pos hy₁ hz₁] : m ^ 2 * (y₁ * z₁) < 4 * x * (y₁ * z₁))
  obtain ⟨A, -, hm2A⟩ : ∃ A : ℕ, 0 < A ∧ m ^ 2 + A = 4 * x := ⟨4 * x - m ^ 2, by omega, by omega⟩
  have hA_eq : A * y₁ * z₁ = x * (y₁ + z₁) := by
    have h4x_mul : (m ^ 2 + A) * y₁ * z₁ = x * (y₁ + z₁) + m ^ 2 * y₁ * z₁ := hm2A ▸ heq
    nlinarith
  obtain ⟨g, u₀, v₀, w, hg, hu₀, _, hw_pos, _, hw, hAg⟩ :=
    gcd_factor_sum_eq hx hy₁ hz₁ hA_eq
  have h4x_w : m ^ 2 + A = 4 * w * u₀ * v₀ := by rw [hm2A, hw]; ring
  have hcop_m2_w : (m ^ 2).Coprime w :=
    Nat.Coprime.coprime_dvd_right ⟨u₀ * v₀, by rw [hw]; ring⟩ h.gcd_x
  have hcop_w_A : w.Coprime A := by
    rw [Nat.Coprime]
    have hdvd_m2 : w.gcd A ∣ m ^ 2 := (Nat.dvd_add_left (Nat.gcd_dvd_right w A)).mp
      (h4x_w ▸ dvd_trans (Nat.gcd_dvd_left w A) ⟨4 * u₀ * v₀, by ring⟩)
    have hgcd_dvd : w.gcd A ∣ (m ^ 2).gcd w := Nat.dvd_gcd hdvd_m2 (Nat.gcd_dvd_left w A)
    rw [hcop_m2_w.gcd_eq_one] at hgcd_dvd
    exact Nat.dvd_one.mp hgcd_dvd
  obtain ⟨d, hgd⟩ := hcop_w_A.dvd_of_dvd_mul_left ⟨u₀ + v₀, hAg⟩
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (hgd ▸ hg)
  have hAd : A * d = u₀ + v₀ := Nat.eq_of_mul_eq_mul_left hw_pos
    (by calc w * (A * d) = A * (w * d) := by ring
      _ = w * (u₀ + v₀) := by rw [← hgd, hAg])
  have hM_pos : 1 ≤ 4 * (d * u₀) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hid : ((2 * w * d * m : ℕ) : ℤ) ^ 2 + (w : ℤ) =
      ((4 * (d * u₀) * w - 1 : ℕ) : ℤ) * ((w : ℤ) * (4 * (g : ℤ) * v₀ - 1)) := by
    rw [Int.ofNat_sub hM_pos]; push_cast
    have hg_z : (g : ℤ) = w * d := by exact_mod_cast hgd
    have hAd_z : (A : ℤ) * d = u₀ + v₀ := by exact_mod_cast hAd
    have hmA_z : (m : ℤ) ^ 2 + A = 4 * w * u₀ * v₀ := by exact_mod_cast h4x_w
    calc (2 * (w : ℤ) * d * m) ^ 2 + (w : ℤ)
        = (w : ℤ) * (4 * (w : ℤ) * d ^ 2 * (4 * w * u₀ * v₀ - A) + 1) := by
          rw [show 4 * (w : ℤ) * u₀ * v₀ - A = m ^ 2 by linarith]; ring
      _ = (w : ℤ) * (16 * (g : ℤ) ^ 2 * u₀ * v₀ - 4 * (g : ℤ) * (u₀ + v₀) + 1) := by
          rw [← hAd_z, hg_z]; ring
      _ = (4 * (d * u₀ : ℤ) * w - 1) * ((w : ℤ) * (4 * (g : ℤ) * v₀ - 1)) := by
          rw [hg_z]; ring
  have hmod := congr_arg (Int.cast : ℤ → ZMod (4 * (d * u₀) * w - 1)) hid
  push_cast at hmod
  rw [ZMod.natCast_self, zero_mul] at hmod
  have hsq : IsSquare (-(w : ZMod (4 * (d * u₀) * w - 1))) := by
    refine ⟨(2 * w * d * m : ZMod (4 * (d * u₀) * w - 1)), ?_⟩
    rw [add_comm] at hmod; simpa only [sq] using add_eq_zero_iff_neg_eq.mp hmod
  exact not_isSquare_neg_natCast_zmod_four_mul_sub_one (Nat.mul_pos hd_pos hu₀) hw_pos hsq

/-- No perfect square `m ^ 2` admits a sorted Type I Erdős–Straus solution. -/
theorem not_hasErdosStrausTypeI_sq (m : ℕ) : ¬ HasErdosStrausTypeI (m ^ 2) := by
  intro h; obtain ⟨x, y, z, _, _, hsol⟩ := hasErdosStrausTypeI_iff.mp h
  exact not_isErdosStrausTypeISol_sq m x y z hsol

/-- No perfect square `m ^ 2` admits a sorted Type II Erdős–Straus solution. -/
theorem not_hasErdosStrausTypeII_sq (m : ℕ) : ¬ HasErdosStrausTypeII (m ^ 2) := by
  intro h; obtain ⟨x, y, z, _, _, hsol⟩ := hasErdosStrausTypeII_iff.mp h
  exact not_isErdosStrausTypeIISol_sq m x y z hsol

/-- No perfect square `m ^ 2` admits either a Type I or a Type II Erdős–Straus solution. -/
theorem not_hasErdosStrausTypeI_or_hasTypeII_sq (m : ℕ) :
    ¬ (HasErdosStrausTypeI (m ^ 2) ∨ HasErdosStrausTypeII (m ^ 2)) :=
  not_or.mpr ⟨not_hasErdosStrausTypeI_sq m, not_hasErdosStrausTypeII_sq m⟩

/-- Sorted Erdős–Straus solution `(2, 3, 6)` for `2 ^ 2 = 4` (`4 / 4 = 1 / 2 + 1 / 3 + 1 / 6`). -/
theorem isErdosStrausSol_four_two_three_six : IsErdosStrausSol (2 ^ 2) 2 3 6 := by
  rw [isErdosStrausSol_iff]; decide

/-- `2 ^ 2 = 4` admits a three-term Egyptian fraction representation `4 / (2 ^ 2)`. -/
theorem hasThreeTermEgyptianRep_four_four : HasThreeTermEgyptianRep 4 (2 ^ 2) :=
  isErdosStrausSol_four_two_three_six.hasThreeTermEgyptianRep

/-- Sorted Erdős–Straus solution `(3, 12, 36)` for `3 ^ 2 = 9`
(`4 / 9 = 1 / 3 + 1 / 12 + 1 / 36`). -/
theorem isErdosStrausSol_nine_three_twelve_thirtysix : IsErdosStrausSol (3 ^ 2) 3 12 36 := by
  rw [isErdosStrausSol_iff]; decide

/-- `3 ^ 2 = 9` admits a three-term Egyptian fraction representation `4 / (3 ^ 2)`. -/
theorem hasThreeTermEgyptianRep_four_nine : HasThreeTermEgyptianRep 4 (3 ^ 2) :=
  isErdosStrausSol_nine_three_twelve_thirtysix.hasThreeTermEgyptianRep

/-- Sharpness witness for primality in the Type I / Type II dichotomy: `2 ^ 2` and `3 ^ 2` admit
three-term Egyptian fraction representations via sorted solutions `(2, 3, 6)` and `(3, 12, 36)` even
though neither admits any Type I or Type II solution. -/
theorem hasThreeTermEgyptianRep_four_sq_sharpness :
    (HasThreeTermEgyptianRep 4 (2 ^ 2) ∧ ¬ HasErdosStrausTypeI (2 ^ 2) ∧
        ¬ HasErdosStrausTypeII (2 ^ 2)) ∧
      (HasThreeTermEgyptianRep 4 (3 ^ 2) ∧ ¬ HasErdosStrausTypeI (3 ^ 2) ∧
        ¬ HasErdosStrausTypeII (3 ^ 2)) :=
  ⟨⟨hasThreeTermEgyptianRep_four_four, not_hasErdosStrausTypeI_sq 2,
      not_hasErdosStrausTypeII_sq 2⟩,
    ⟨hasThreeTermEgyptianRep_four_nine, not_hasErdosStrausTypeI_sq 3,
      not_hasErdosStrausTypeII_sq 3⟩⟩

end PaperLib.Nat
