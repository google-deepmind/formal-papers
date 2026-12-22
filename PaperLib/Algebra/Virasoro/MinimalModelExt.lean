module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Set.Insert

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N = 2 Superconformal Minimal Models

Formalizes the discrete algebraic data of the unitary `N = 2` superconformal minimal models at
integer level `k : ℕ`: central charges, primary field labels `(l, q, s)`, conformal weights and
`U(1)` charges, Neveu–Schwarz and Ramond parity sectors, the fundamental range, chiral and
anti-chiral primaries, spectral flow and Ramond ground states, field identification and charge
conjugation symmetries, and tensor products reaching critical Calabi–Yau central charges.

## Main declarations

* `Superconformal.n2MinimalCentralCharge`: level-`k` central charge `c_k = 3k / (k + 2)`, with
  `n2MinimalCentralCharge_pos`, `n2MinimalCentralCharge_lt_three`,
  `n2MinimalCentralCharge_strictMono`, and `n2MinimalCentralCharge_add_inv`.
* `Superconformal.N2MinimalModelLabel`: primary field labels `(l, q, s)` with `l ≤ k` and
  `Even (l + q + s)`, `weight`, `charge`, `IsNS`, `IsR`, `sModFour`, and `InFundamentalRange`.
* `Superconformal.N2MinimalModelLabel.chiral`, `antiChiral`, `weight_ge_abs_charge_div_two`,
  `weight_eq_charge_div_two_iff`, `weight_eq_neg_charge_div_two_iff`: Neveu–Schwarz unitarity
  bound and chiral/anti-chiral characterization.
* `Superconformal.N2MinimalModelLabel.spectralFlow`, `ramondGroundPos`, `ramondGroundNeg`,
  `weight_ge_centralCharge_div_twentyFour`, `weight_eq_centralCharge_div_twentyFour_iff`,
  `weight_of_l_eq_zero_of_abs_q_eq_one_of_abs_s_eq_one`: spectral flow and Ramond ground states.
* `Superconformal.N2MinimalModelLabel.fieldIdent`, `charge_fieldIdent`, `weight_fieldIdent_sub`,
  `weight_fieldIdent_mod_int`, `conj`, `weight_conj`, `charge_conj`: minimal-model symmetries.
* `Superconformal.totalN2CentralCharge`, `totalN2CentralCharge_eq`,
  `sum_inv_level_add_two_eq_one_iff`, `totalN2CentralCharge_eq_nine_iff_sum_inv`,
  `sum_field_weight_ge_half_sum_charge`: tensor-product central charge and BPS bounds.

## References

* Alexander Belavin, Sergej Parkhomenko, *Conformal bootstrap and Heterotic string Gepner
  models*, arXiv:2406.15144 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Superconformal

/-! ### 1. Minimal Model Level and Central Charge -/

section CentralCharge

/-- The central charge `c_k = 3k / (k + 2)` of the `N = 2` superconformal minimal model at
integer level `k`. -/
def n2MinimalCentralCharge (k : ℕ) : ℚ := (3 * (k : ℚ)) / ((k : ℚ) + 2)

/-- Definitional formula for `Superconformal.n2MinimalCentralCharge`. -/
theorem n2MinimalCentralCharge_def (k : ℕ) :
    n2MinimalCentralCharge k = (3 * (k : ℚ)) / ((k : ℚ) + 2) := by rfl

@[simp, grind =] theorem n2MinimalCentralCharge_zero : n2MinimalCentralCharge 0 = 0 := by
  rw [n2MinimalCentralCharge_def]; norm_num

/-- Alternative form `c_k = 3 - 6 / (k + 2)` of the `N = 2` minimal model central charge. -/
theorem n2MinimalCentralCharge_eq_three_sub (k : ℕ) :
    n2MinimalCentralCharge k = 3 - 6 / ((k : ℚ) + 2) := by
  rw [n2MinimalCentralCharge_def]; field_simp; ring

/-- Normalized ratio `c_k / 3 = k / (k + 2)` of the `N = 2` minimal model central charge. -/
theorem n2MinimalCentralCharge_div_three (k : ℕ) :
    n2MinimalCentralCharge k / 3 = (k : ℚ) / ((k : ℚ) + 2) := by
  rw [n2MinimalCentralCharge_def]; field_simp

/-- The `N = 2` minimal model central charge is nonnegative for all `k : ℕ`. -/
theorem n2MinimalCentralCharge_nonneg (k : ℕ) : 0 ≤ n2MinimalCentralCharge k := by
  rw [n2MinimalCentralCharge_def]; positivity

/-- The `N = 2` minimal model central charge is strictly positive whenever `1 ≤ k`. -/
theorem n2MinimalCentralCharge_pos {k : ℕ} (hk : 1 ≤ k) : 0 < n2MinimalCentralCharge k := by
  rw [n2MinimalCentralCharge_def]
  have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  positivity

/-- Characterization of strict positivity of `n2MinimalCentralCharge k`. -/
theorem n2MinimalCentralCharge_pos_iff (k : ℕ) : 0 < n2MinimalCentralCharge k ↔ 1 ≤ k := by
  refine ⟨fun h ↦ ?_, n2MinimalCentralCharge_pos⟩
  by_contra hk; have hk0 : k = 0 := by omega
  subst hk0; simp at h

/-- The `N = 2` minimal model central charge is strictly bounded above by `3`. -/
theorem n2MinimalCentralCharge_lt_three (k : ℕ) : n2MinimalCentralCharge k < 3 := by
  rw [n2MinimalCentralCharge_eq_three_sub]
  have hk : (0 : ℚ) < 6 / ((k : ℚ) + 2) := by positivity
  linarith

/-- The `N = 2` minimal model central charge is strictly increasing in the level `k`. -/
theorem n2MinimalCentralCharge_strictMono : StrictMono n2MinimalCentralCharge := by
  intro a b hab
  rw [n2MinimalCentralCharge_eq_three_sub, n2MinimalCentralCharge_eq_three_sub]
  have ha : (0 : ℚ) < (a : ℚ) + 2 := by positivity
  have hab' : (a : ℚ) + 2 < (b : ℚ) + 2 := by exact_mod_cast Nat.add_lt_add_right hab 2
  have hdiv : 6 / ((b : ℚ) + 2) < 6 / ((a : ℚ) + 2) :=
    div_lt_div_of_pos_left (by norm_num) ha hab'
  linarith

/-- Complementary identity `c_k / 3 + 2 / (k + 2) = 1` for the `N = 2` minimal model central
charge. -/
theorem n2MinimalCentralCharge_add_inv (k : ℕ) :
    n2MinimalCentralCharge k / 3 + 2 / ((k : ℚ) + 2) = 1 := by
  rw [n2MinimalCentralCharge_div_three]; field_simp

end CentralCharge

/-! ### 2. Primary Field Labels `(l, q, s)` -/

/-- A primary field label `(l, q, s)` of the `N = 2` superconformal minimal model at level `k`,
satisfying `l ≤ k` and the coset selection parity condition `Even (l + q + s)`. -/
@[ext]
structure N2MinimalModelLabel (k : ℕ) where
  /-- Affine `SU(2)_k` spin label `l ∈ {0, ..., k}`. -/
  l : ℕ
  /-- `U(1)` charge integer label `q`. -/
  q : ℤ
  /-- Fermion-number / sector integer label `s`. -/
  s : ℤ
  /-- Level bound `l ≤ k`. -/
  l_le : l ≤ k
  /-- Coset selection rule `l + q + s ∈ 2ℤ`. -/
  parity : Even ((l : ℤ) + q + s)

namespace N2MinimalModelLabel

section BasicFields

variable {k : ℕ}

@[simp] theorem mk_l (l : ℕ) (q s : ℤ) (hl : l ≤ k) (hp : Even ((l : ℤ) + q + s)) :
    ({ l := l, q := q, s := s, l_le := hl, parity := hp } : N2MinimalModelLabel k).l = l := by
  rfl

@[simp] theorem mk_q (l : ℕ) (q s : ℤ) (hl : l ≤ k) (hp : Even ((l : ℤ) + q + s)) :
    ({ l := l, q := q, s := s, l_le := hl, parity := hp } : N2MinimalModelLabel k).q = q := by
  rfl

@[simp] theorem mk_s (l : ℕ) (q s : ℤ) (hl : l ≤ k) (hp : Even ((l : ℤ) + q + s)) :
    ({ l := l, q := q, s := s, l_le := hl, parity := hp } : N2MinimalModelLabel k).s = s := by
  rfl

/-- Conformal weight `(l(l + 2) - q^2) / (4(k + 2)) + s^2 / 8` of a primary field label. -/
def weight (x : N2MinimalModelLabel k) : ℚ :=
  (((x.l : ℤ) * ((x.l : ℤ) + 2) - x.q ^ 2 : ℤ) : ℚ) / (4 * ((k : ℚ) + 2)) +
    (x.s : ℚ) ^ 2 / 8

/-- Definitional formula for `N2MinimalModelLabel.weight`. -/
theorem weight_def (x : N2MinimalModelLabel k) :
    x.weight =
      (((x.l : ℤ) * ((x.l : ℤ) + 2) - x.q ^ 2 : ℤ) : ℚ) / (4 * ((k : ℚ) + 2)) +
        (x.s : ℚ) ^ 2 / 8 := by rfl

/-- `U(1)` charge `q / (k + 2) - s / 2` of a primary field label. -/
def charge (x : N2MinimalModelLabel k) : ℚ :=
  (x.q : ℚ) / ((k : ℚ) + 2) - (x.s : ℚ) / 2

/-- Definitional formula for `N2MinimalModelLabel.charge`. -/
theorem charge_def (x : N2MinimalModelLabel k) :
    x.charge = (x.q : ℚ) / ((k : ℚ) + 2) - (x.s : ℚ) / 2 := by rfl

/-- Predicate expressing that `x` lies in the Neveu–Schwarz sector (`Even x.s`). -/
def IsNS (x : N2MinimalModelLabel k) : Prop := Even x.s

@[simp, grind =] theorem isNS_iff (x : N2MinimalModelLabel k) : x.IsNS ↔ Even x.s := Iff.rfl

/-- Predicate expressing that `x` lies in the Ramond sector (`Odd x.s`). -/
def IsR (x : N2MinimalModelLabel k) : Prop := Odd x.s

@[simp, grind =] theorem isR_iff (x : N2MinimalModelLabel k) : x.IsR ↔ Odd x.s := Iff.rfl

/-- Every primary field label lies in either the Neveu–Schwarz or the Ramond sector. -/
theorem isNS_or_isR (x : N2MinimalModelLabel k) : x.IsNS ∨ x.IsR := by
  simpa [IsNS, IsR] using Int.even_or_odd x.s

/-- No primary field label lies in both the Neveu–Schwarz and Ramond sectors. -/
theorem not_isNS_and_isR (x : N2MinimalModelLabel k) : ¬(x.IsNS ∧ x.IsR) := by
  rintro ⟨h1, h2⟩; rw [isNS_iff] at h1; rw [isR_iff, ← Int.not_even_iff_odd] at h2; exact h2 h1

/-- A primary field label is Ramond if and only if it is not Neveu–Schwarz. -/
theorem isR_iff_not_isNS (x : N2MinimalModelLabel k) : x.IsR ↔ ¬x.IsNS := by
  rw [isR_iff, isNS_iff, Int.not_even_iff_odd]

/-- A primary field label is Neveu–Schwarz if and only if it is not Ramond. -/
theorem isNS_iff_not_isR (x : N2MinimalModelLabel k) : x.IsNS ↔ ¬x.IsR := by
  rw [isNS_iff, isR_iff, Int.not_odd_iff_even]

/-- The residue `x.s % 4` indexing the four fermion-number sectors mod `4`. -/
def sModFour (x : N2MinimalModelLabel k) : ℤ := x.s % 4

/-- Definitional formula for `N2MinimalModelLabel.sModFour`. -/
theorem sModFour_def (x : N2MinimalModelLabel k) : x.sModFour = x.s % 4 := by rfl

/-- The sector residue `x.sModFour` is nonnegative. -/
theorem sModFour_nonneg (x : N2MinimalModelLabel k) : 0 ≤ x.sModFour :=
  Int.emod_nonneg x.s (by decide)

/-- The sector residue `x.sModFour` is strictly less than `4`. -/
theorem sModFour_lt_four (x : N2MinimalModelLabel k) : x.sModFour < 4 :=
  Int.emod_lt_of_pos x.s (by decide)

/-- The sector residue `x.sModFour` belongs to `{0, 1, 2, 3}`. -/
theorem sModFour_mem (x : N2MinimalModelLabel k) :
    x.sModFour ∈ ({0, 1, 2, 3} : Set ℤ) := by
  have h0 := x.sModFour_nonneg; have h4 := x.sModFour_lt_four
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- A label is Neveu–Schwarz if and only if `x.s % 4` is `0` or `2`. -/
theorem isNS_iff_sModFour (x : N2MinimalModelLabel k) :
    x.IsNS ↔ x.sModFour = 0 ∨ x.sModFour = 2 := by
  rw [isNS_iff, sModFour_def]
  exact ⟨fun ⟨m, hm⟩ ↦ by omega, fun h ↦ ⟨x.s / 2, by omega⟩⟩

/-- A label is Ramond if and only if `x.s % 4` is `1` or `3`. -/
theorem isR_iff_sModFour (x : N2MinimalModelLabel k) :
    x.IsR ↔ x.sModFour = 1 ∨ x.sModFour = 3 := by
  rw [isR_iff_not_isNS, isNS_iff_sModFour]
  have hm := x.sModFour_mem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega

end BasicFields

/-! ### 3. Fundamental Range, Chiral/Anti-Chiral Primaries, Spectral Flow, and Unitarity -/

section FundamentalRange

variable {k : ℕ}

/-- Fundamental range condition `|q - s| ≤ l` selecting standard primary field representatives. -/
def InFundamentalRange (x : N2MinimalModelLabel k) : Prop := |x.q - x.s| ≤ (x.l : ℤ)

@[simp, grind =] theorem inFundamentalRange_iff (x : N2MinimalModelLabel k) :
    x.InFundamentalRange ↔ |x.q - x.s| ≤ (x.l : ℤ) := Iff.rfl

/-- In the `s = 0` Neveu–Schwarz sector, `InFundamentalRange` simplifies to `|x.q| ≤ x.l`. -/
theorem inFundamentalRange_of_s_eq_zero {x : N2MinimalModelLabel k} (hs : x.s = 0) :
    x.InFundamentalRange ↔ |x.q| ≤ (x.l : ℤ) := by simp [InFundamentalRange, hs]

/-- Canonical chiral primary field `(l, l, 0)` at level `k` for `l ≤ k`. -/
def chiral (k l : ℕ) (hl : l ≤ k) : N2MinimalModelLabel k where
  l := l; q := (l : ℤ); s := 0; l_le := hl; parity := ⟨(l : ℤ), by ring⟩

@[simp, grind =] theorem chiral_l (k l : ℕ) (hl : l ≤ k) : (chiral k l hl).l = l := by rfl

@[simp, grind =] theorem chiral_q (k l : ℕ) (hl : l ≤ k) : (chiral k l hl).q = l := by rfl

@[simp, grind =] theorem chiral_s (k l : ℕ) (hl : l ≤ k) : (chiral k l hl).s = 0 := by rfl

/-- Every chiral primary `(l, l, 0)` lies in the Neveu–Schwarz sector. -/
theorem chiral_isNS (k l : ℕ) (hl : l ≤ k) : (chiral k l hl).IsNS := by simp [IsNS]

/-- Every chiral primary `(l, l, 0)` lies in the fundamental range. -/
theorem chiral_inFundamentalRange (k l : ℕ) (hl : l ≤ k) :
    (chiral k l hl).InFundamentalRange := by simp [InFundamentalRange]

/-- Exact conformal weight `l / (2(k + 2))` of the chiral primary `(l, l, 0)`. -/
@[simp, grind =] theorem weight_chiral (k l : ℕ) (hl : l ≤ k) :
    (chiral k l hl).weight = (l : ℚ) / (2 * ((k : ℚ) + 2)) := by
  rw [weight_def, chiral_l, chiral_q, chiral_s]; push_cast; field_simp; ring

/-- Exact `U(1)` charge `l / (k + 2)` of the chiral primary `(l, l, 0)`. -/
@[simp, grind =] theorem charge_chiral (k l : ℕ) (hl : l ≤ k) :
    (chiral k l hl).charge = (l : ℚ) / ((k : ℚ) + 2) := by rw [charge_def]; simp

/-- A chiral primary saturates the BPS equality `weight = charge / 2`. -/
theorem weight_chiral_eq_charge_div_two (k l : ℕ) (hl : l ≤ k) :
    (chiral k l hl).weight = (chiral k l hl).charge / 2 := by
  rw [weight_chiral, charge_chiral]; field_simp

/-- Canonical anti-chiral primary field `(l, -l, 0)` at level `k` for `l ≤ k`. -/
def antiChiral (k l : ℕ) (hl : l ≤ k) : N2MinimalModelLabel k where
  l := l; q := -(l : ℤ); s := 0; l_le := hl; parity := ⟨0, by ring⟩

@[simp, grind =] theorem antiChiral_l (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).l = l := by rfl

@[simp, grind =] theorem antiChiral_q (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).q = -(l : ℤ) := by rfl

@[simp, grind =] theorem antiChiral_s (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).s = 0 := by rfl

/-- Every anti-chiral primary `(l, -l, 0)` lies in the Neveu–Schwarz sector. -/
theorem antiChiral_isNS (k l : ℕ) (hl : l ≤ k) : (antiChiral k l hl).IsNS := by simp [IsNS]

/-- Every anti-chiral primary `(l, -l, 0)` lies in the fundamental range. -/
theorem antiChiral_inFundamentalRange (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).InFundamentalRange := by simp [InFundamentalRange]

/-- Exact conformal weight `l / (2(k + 2))` of the anti-chiral primary `(l, -l, 0)`. -/
@[simp, grind =] theorem weight_antiChiral (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).weight = (l : ℚ) / (2 * ((k : ℚ) + 2)) := by
  rw [weight_def, antiChiral_l, antiChiral_q, antiChiral_s]; push_cast; field_simp; ring

/-- Exact `U(1)` charge `-l / (k + 2)` of the anti-chiral primary `(l, -l, 0)`. -/
@[simp, grind =] theorem charge_antiChiral (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).charge = -(l : ℚ) / ((k : ℚ) + 2) := by rw [charge_def]; simp

/-- An anti-chiral primary saturates the anti-chiral BPS equality `weight = -charge / 2`. -/
theorem weight_antiChiral_eq_neg_charge_div_two (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).weight = -(antiChiral k l hl).charge / 2 := by
  rw [weight_antiChiral, charge_antiChiral]; field_simp

/-- Algebraic factorization of `weight - charge / 2` in the `s = 0` Neveu–Schwarz sector. -/
theorem weight_sub_charge_div_two_of_s_eq_zero {x : N2MinimalModelLabel k} (hs : x.s = 0) :
    x.weight - x.charge / 2 =
      (((x.l : ℤ) - x.q : ℤ) : ℚ) * (((x.l : ℤ) + x.q + 2 : ℤ) : ℚ) /
        (4 * ((k : ℚ) + 2)) := by
  rw [weight_def, charge_def, hs]; push_cast; field_simp; ring

/-- Algebraic factorization of `weight + charge / 2` in the `s = 0` Neveu–Schwarz sector. -/
theorem weight_add_charge_div_two_of_s_eq_zero {x : N2MinimalModelLabel k} (hs : x.s = 0) :
    x.weight + x.charge / 2 =
      (((x.l : ℤ) + x.q : ℤ) : ℚ) * (((x.l : ℤ) - x.q + 2 : ℤ) : ℚ) /
        (4 * ((k : ℚ) + 2)) := by
  rw [weight_def, charge_def, hs]; push_cast; field_simp; ring

private lemma intCast_nonneg_of_nonneg {a : ℤ} (ha : 0 ≤ a) : (0 : ℚ) ≤ (a : ℚ) := by
  exact_mod_cast ha

/-- The Neveu–Schwarz unitarity (BPS) bound `|Q| / 2 ≤ h` for every `s = 0` label in the
fundamental range `|q| ≤ l`. -/
theorem weight_ge_abs_charge_div_two {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) : |x.charge| / 2 ≤ x.weight := by
  rw [inFundamentalRange_of_s_eq_zero hs] at hr
  obtain ⟨hq1, hq2⟩ := abs_le.mp hr
  have h1 : x.charge / 2 ≤ x.weight := by
    have ha := intCast_nonneg_of_nonneg (by omega : 0 ≤ (x.l : ℤ) - x.q)
    have hb := intCast_nonneg_of_nonneg (by omega : 0 ≤ (x.l : ℤ) + x.q + 2)
    have hnn : 0 ≤ x.weight - x.charge / 2 := by
      rw [weight_sub_charge_div_two_of_s_eq_zero hs]; positivity
    linarith
  have h2 : -x.charge / 2 ≤ x.weight := by
    have ha := intCast_nonneg_of_nonneg (by omega : 0 ≤ (x.l : ℤ) + x.q)
    have hb := intCast_nonneg_of_nonneg (by omega : 0 ≤ (x.l : ℤ) - x.q + 2)
    have hnn : 0 ≤ x.weight + x.charge / 2 := by
      rw [weight_add_charge_div_two_of_s_eq_zero hs]; positivity
    linarith
  exact (div_le_iff₀ (by norm_num)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Conformal weights of fundamental-range `s = 0` Neveu–Schwarz labels are nonnegative. -/
theorem weight_nonneg_of_s_eq_zero {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) : 0 ≤ x.weight := by
  have h := weight_ge_abs_charge_div_two hs hr
  have hnn : (0 : ℚ) ≤ |x.charge| / 2 := by positivity
  linarith

/-- Characterization of chiral primaries: for `s = 0` and `|q| ≤ l`, `h = Q / 2 ↔ q = l`. -/
theorem weight_eq_charge_div_two_iff {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) : x.weight = x.charge / 2 ↔ x.q = (x.l : ℤ) := by
  rw [inFundamentalRange_of_s_eq_zero hs] at hr; obtain ⟨hq1, hq2⟩ := abs_le.mp hr
  refine ⟨fun heq ↦ ?_, fun hq ↦ ?_⟩
  · have hsub := sub_eq_zero.mpr heq; rw [weight_sub_charge_div_two_of_s_eq_zero hs] at hsub
    have hmul : (((x.l : ℤ) - x.q : ℤ) : ℚ) * (((x.l : ℤ) + x.q + 2 : ℤ) : ℚ) = 0 :=
      (div_eq_zero_iff.mp hsub).resolve_right (by positivity)
    have hmulZ : ((x.l : ℤ) - x.q) * ((x.l : ℤ) + x.q + 2) = 0 := by exact_mod_cast hmul
    rcases mul_eq_zero.mp hmulZ with h0 | h0 <;> omega
  · have hsub := weight_sub_charge_div_two_of_s_eq_zero hs
    rw [hq, sub_self, Int.cast_zero, zero_mul, zero_div] at hsub; linarith

/-- Characterization of anti-chiral primaries: for `s = 0` and `|q| ≤ l`,
`h = -Q / 2 ↔ q = -l`. -/
theorem weight_eq_neg_charge_div_two_iff {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) : x.weight = -x.charge / 2 ↔ x.q = -(x.l : ℤ) := by
  rw [inFundamentalRange_of_s_eq_zero hs] at hr; obtain ⟨hq1, hq2⟩ := abs_le.mp hr
  refine ⟨fun heq ↦ ?_, fun hq ↦ ?_⟩
  · have hadd : x.weight + x.charge / 2 = 0 := by linarith
    rw [weight_add_charge_div_two_of_s_eq_zero hs] at hadd
    have hmul : (((x.l : ℤ) + x.q : ℤ) : ℚ) * (((x.l : ℤ) - x.q + 2 : ℤ) : ℚ) = 0 :=
      (div_eq_zero_iff.mp hadd).resolve_right (by positivity)
    have hmulZ : ((x.l : ℤ) + x.q) * ((x.l : ℤ) - x.q + 2) = 0 := by exact_mod_cast hmul
    rcases mul_eq_zero.mp hmulZ with h0 | h0 <;> omega
  · have hadd := weight_add_charge_div_two_of_s_eq_zero hs
    rw [hq, add_neg_cancel, Int.cast_zero, zero_mul, zero_div] at hadd; linarith

/-- Equivalence between `x.weight = x.charge / 2` and `x = chiral k x.l x.l_le` for `s = 0`
labels in the fundamental range. -/
theorem eq_chiral_iff_weight_eq_charge_div_two {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) : x.weight = x.charge / 2 ↔ x = chiral k x.l x.l_le := by
  rw [weight_eq_charge_div_two_iff hs hr]
  exact ⟨fun hq ↦ N2MinimalModelLabel.ext rfl hq hs,
    fun hx ↦ by simpa using congrArg N2MinimalModelLabel.q hx⟩

/-- Equivalence between `x.weight = -x.charge / 2` and `x = antiChiral k x.l x.l_le` for `s = 0`
labels in the fundamental range. -/
theorem eq_antiChiral_iff_weight_eq_neg_charge_div_two {x : N2MinimalModelLabel k} (hs : x.s = 0)
    (hr : x.InFundamentalRange) :
    x.weight = -x.charge / 2 ↔ x = antiChiral k x.l x.l_le := by
  rw [weight_eq_neg_charge_div_two_iff hs hr]
  exact ⟨fun hq ↦ N2MinimalModelLabel.ext rfl hq hs,
    fun hx ↦ by simpa using congrArg N2MinimalModelLabel.q hx⟩

/-- Half-integer spectral flow shifting `(l, q, s) ↦ (l, q + m, s + m)` by `m / 2` units. -/
def spectralFlow (x : N2MinimalModelLabel k) (m : ℤ) : N2MinimalModelLabel k where
  l := x.l; q := x.q + m; s := x.s + m; l_le := x.l_le
  parity := by
    have heq : (x.l : ℤ) + (x.q + m) + (x.s + m) = ((x.l : ℤ) + x.q + x.s) + 2 * m := by ring
    rw [heq]; exact x.parity.add ⟨m, by ring⟩

@[simp, grind =] theorem spectralFlow_l (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).l = x.l := by rfl

@[simp, grind =] theorem spectralFlow_q (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).q = x.q + m := by rfl

@[simp, grind =] theorem spectralFlow_s (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).s = x.s + m := by rfl

@[simp, grind =] theorem spectralFlow_zero (x : N2MinimalModelLabel k) :
    x.spectralFlow 0 = x := by ext <;> simp

@[simp, grind =] theorem spectralFlow_spectralFlow (x : N2MinimalModelLabel k) (m n : ℤ) :
    (x.spectralFlow m).spectralFlow n = x.spectralFlow (m + n) := by ext <;> simp [add_assoc]

/-- Spectral flow preserves membership in the fundamental range. -/
theorem inFundamentalRange_spectralFlow (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).InFundamentalRange ↔ x.InFundamentalRange := by
  simp [InFundamentalRange, add_sub_add_right_eq_sub]

/-- Transformation of the `U(1)` charge under spectral flow `(l, q, s) ↦ (l, q + m, s + m)`. -/
theorem charge_spectralFlow (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).charge = x.charge - (m : ℚ) * n2MinimalCentralCharge k / 6 := by
  rw [charge_def, charge_def, n2MinimalCentralCharge_def]
  simp only [spectralFlow_q, spectralFlow_s]; push_cast; field_simp; ring

/-- Transformation of the conformal weight under spectral flow
`(l, q, s) ↦ (l, q + m, s + m)`. -/
theorem weight_spectralFlow (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).weight =
      x.weight - (m : ℚ) / 2 * x.charge + (m : ℚ) ^ 2 * n2MinimalCentralCharge k / 24 := by
  rw [weight_def, weight_def, charge_def, n2MinimalCentralCharge_def]
  simp only [spectralFlow_l, spectralFlow_q, spectralFlow_s]; push_cast; field_simp; ring

/-- The positive-shift Ramond ground state `(0, 1, 1)` obtained by spectral flow of
`(0, 0, 0)`. -/
def ramondGroundPos (k : ℕ) : N2MinimalModelLabel k :=
  (chiral k 0 (Nat.zero_le k)).spectralFlow 1

@[simp, grind =] theorem ramondGroundPos_l (k : ℕ) : (ramondGroundPos k).l = 0 := by rfl

@[simp, grind =] theorem ramondGroundPos_q (k : ℕ) : (ramondGroundPos k).q = 1 := by rfl

@[simp, grind =] theorem ramondGroundPos_s (k : ℕ) : (ramondGroundPos k).s = 1 := by rfl

/-- The negative-shift Ramond ground state `(0, -1, -1)` obtained by spectral flow of
`(0, 0, 0)`. -/
def ramondGroundNeg (k : ℕ) : N2MinimalModelLabel k :=
  (antiChiral k 0 (Nat.zero_le k)).spectralFlow (-1)

@[simp, grind =] theorem ramondGroundNeg_l (k : ℕ) : (ramondGroundNeg k).l = 0 := by rfl

@[simp, grind =] theorem ramondGroundNeg_q (k : ℕ) : (ramondGroundNeg k).q = -1 := by rfl

@[simp, grind =] theorem ramondGroundNeg_s (k : ℕ) : (ramondGroundNeg k).s = -1 := by rfl

/-- `ramondGroundPos k` lies in the Ramond sector. -/
theorem ramondGroundPos_isR (k : ℕ) : (ramondGroundPos k).IsR := by simp [IsR]

/-- `ramondGroundNeg k` lies in the Ramond sector. -/
theorem ramondGroundNeg_isR (k : ℕ) : (ramondGroundNeg k).IsR := by simp [IsR]

/-- `ramondGroundPos k` lies in the fundamental range. -/
theorem ramondGroundPos_inFundamentalRange (k : ℕ) :
    (ramondGroundPos k).InFundamentalRange := by simp [InFundamentalRange]

/-- `ramondGroundNeg k` lies in the fundamental range. -/
theorem ramondGroundNeg_inFundamentalRange (k : ℕ) :
    (ramondGroundNeg k).InFundamentalRange := by simp [InFundamentalRange]

/-- Conformal weight identity `(0, 1, 1).weight = c_k / 24` for the Ramond ground state. -/
theorem weight_ramondGroundPos (k : ℕ) :
    (ramondGroundPos k).weight = n2MinimalCentralCharge k / 24 := by
  rw [ramondGroundPos, weight_spectralFlow]
  simp only [weight_chiral, charge_chiral, Nat.cast_zero, zero_div, Int.cast_one]; ring

/-- `U(1)` charge identity `(0, 1, 1).charge = -c_k / 6` for the Ramond ground state. -/
theorem charge_ramondGroundPos (k : ℕ) :
    (ramondGroundPos k).charge = -(n2MinimalCentralCharge k / 6) := by
  rw [ramondGroundPos, charge_spectralFlow]
  simp only [charge_chiral, Nat.cast_zero, zero_div, Int.cast_one]; ring

/-- Conformal weight identity `(0, -1, -1).weight = c_k / 24` for the Ramond ground state. -/
theorem weight_ramondGroundNeg (k : ℕ) :
    (ramondGroundNeg k).weight = n2MinimalCentralCharge k / 24 := by
  rw [ramondGroundNeg, weight_spectralFlow]
  simp only [weight_antiChiral, charge_antiChiral, Nat.cast_zero, neg_zero, zero_div,
    Int.cast_neg, Int.cast_one]; ring

/-- `U(1)` charge identity `(0, -1, -1).charge = c_k / 6` for the Ramond ground state. -/
theorem charge_ramondGroundNeg (k : ℕ) :
    (ramondGroundNeg k).charge = n2MinimalCentralCharge k / 6 := by
  rw [ramondGroundNeg, charge_spectralFlow]
  simp only [charge_antiChiral, Nat.cast_zero, neg_zero, zero_div, Int.cast_neg, Int.cast_one]
  ring

/-- Every label `(0, ±1, ±1)` has conformal weight `c_k / 24`. -/
theorem weight_of_l_eq_zero_of_abs_q_eq_one_of_abs_s_eq_one {x : N2MinimalModelLabel k}
    (hl : x.l = 0) (hq : |x.q| = 1) (hs : |x.s| = 1) :
    x.weight = n2MinimalCentralCharge k / 24 := by
  rw [weight_def, n2MinimalCentralCharge_def, hl]
  have hq2 : x.q ^ 2 = 1 := by rw [← sq_abs, hq]; norm_num
  have hs2 : (x.s : ℚ) ^ 2 = 1 := by
    exact_mod_cast (by rw [← sq_abs, hs]; norm_num : x.s ^ 2 = 1)
  rw [hq2, hs2]; push_cast; field_simp; ring

/-- Algebraic formula for `x.weight - c_k / 24` when `x.s = ±1`. -/
theorem weight_sub_centralCharge_div_twentyFour_of_abs_s_eq_one {x : N2MinimalModelLabel k}
    (hs : x.s = 1 ∨ x.s = -1) :
    x.weight - n2MinimalCentralCharge k / 24 =
      ((((x.l : ℤ) + 1) ^ 2 - x.q ^ 2 : ℤ) : ℚ) / (4 * ((k : ℚ) + 2)) := by
  rw [weight_def, n2MinimalCentralCharge_def]
  have hs2 : (x.s : ℚ) ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  rw [hs2]; push_cast; field_simp; ring

/-- The Ramond unitarity bound `c_k / 24 ≤ h` for every `s = ±1` label in the fundamental range
`|q - s| ≤ l`. -/
theorem weight_ge_centralCharge_div_twentyFour {x : N2MinimalModelLabel k}
    (hs : x.s = 1 ∨ x.s = -1) (hr : x.InFundamentalRange) :
    n2MinimalCentralCharge k / 24 ≤ x.weight := by
  rw [inFundamentalRange_iff] at hr; obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hq : |x.q| ≤ (x.l : ℤ) + 1 := by
    rw [abs_le]; rcases hs with h | h <;> rw [h] at hr1 hr2 <;> constructor <;> omega
  have hq2 : x.q ^ 2 ≤ ((x.l : ℤ) + 1) ^ 2 := by
    rw [← sq_abs x.q]; have hnn : 0 ≤ |x.q| := abs_nonneg x.q; nlinarith
  have hnum := intCast_nonneg_of_nonneg (sub_nonneg.mpr hq2)
  have hnn : 0 ≤ x.weight - n2MinimalCentralCharge k / 24 := by
    rw [weight_sub_centralCharge_div_twentyFour_of_abs_s_eq_one hs]; positivity
  linarith

/-- Characterization of Ramond ground states in the fundamental range with `s = ±1`:
`h = c_k / 24 ↔ q = s * (l + 1)`. -/
theorem weight_eq_centralCharge_div_twentyFour_iff {x : N2MinimalModelLabel k}
    (hs : x.s = 1 ∨ x.s = -1) (hr : x.InFundamentalRange) :
    x.weight = n2MinimalCentralCharge k / 24 ↔ x.q = x.s * ((x.l : ℤ) + 1) := by
  rw [inFundamentalRange_iff] at hr; obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  refine ⟨fun heq ↦ ?_, fun hq ↦ ?_⟩
  · have hsub := sub_eq_zero.mpr heq
    rw [weight_sub_centralCharge_div_twentyFour_of_abs_s_eq_one hs] at hsub
    have hnum : ((((x.l : ℤ) + 1) ^ 2 - x.q ^ 2 : ℤ) : ℚ) = 0 :=
      (div_eq_zero_iff.mp hsub).resolve_right (by positivity)
    have hnumZ : ((x.l : ℤ) + 1) ^ 2 - x.q ^ 2 = 0 := by exact_mod_cast hnum
    have hfac : (x.q - ((x.l : ℤ) + 1)) * (x.q + ((x.l : ℤ) + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hq | hq <;>
      rcases hs with h | h <;> rw [h] at hr1 hr2 ⊢ <;> omega
  · have hsub := weight_sub_centralCharge_div_twentyFour_of_abs_s_eq_one hs
    have hq2 : x.q ^ 2 = ((x.l : ℤ) + 1) ^ 2 := by rcases hs with h | h <;> rw [hq, h] <;> ring
    rw [hq2, sub_self, Int.cast_zero, zero_div] at hsub; linarith

/-- Spectral flow by `1` sends every chiral primary `(l, l, 0)` to a Ramond ground state of
weight `c_k / 24`. -/
theorem weight_spectralFlow_chiral_one (k l : ℕ) (hl : l ≤ k) :
    ((chiral k l hl).spectralFlow 1).weight = n2MinimalCentralCharge k / 24 := by
  rw [weight_spectralFlow, weight_chiral_eq_charge_div_two]
  simp only [Int.cast_one, one_pow, one_mul]; ring

/-- Spectral flow by `-1` sends every anti-chiral primary `(l, -l, 0)` to a Ramond ground state
of weight `c_k / 24`. -/
theorem weight_spectralFlow_antiChiral_neg_one (k l : ℕ) (hl : l ≤ k) :
    ((antiChiral k l hl).spectralFlow (-1)).weight = n2MinimalCentralCharge k / 24 := by
  rw [weight_spectralFlow, weight_antiChiral_eq_neg_charge_div_two]
  simp only [Int.cast_neg, Int.cast_one, even_two, Even.neg_pow, one_pow, one_mul]; ring

end FundamentalRange

/-! ### 4. Field Identification Symmetry and Charge Conjugation -/

section Symmetries

variable {k : ℕ}

/-- Field identification involution `(l, q, s) ↦ (k - l, q + (k + 2), s + 2)` modulo
`(0, 2(k + 2), 4)`. -/
def fieldIdent (x : N2MinimalModelLabel k) : N2MinimalModelLabel k where
  l := k - x.l; q := x.q + ((k : ℤ) + 2); s := x.s + 2; l_le := Nat.sub_le k x.l
  parity := by
    have hk : ((k - x.l : ℕ) : ℤ) = (k : ℤ) - (x.l : ℤ) := Int.ofNat_sub x.l_le
    have heq : ((k - x.l : ℕ) : ℤ) + (x.q + ((k : ℤ) + 2)) + (x.s + 2) =
        ((x.l : ℤ) + x.q + x.s) + 2 * ((k : ℤ) - (x.l : ℤ) + 2) := by rw [hk]; ring
    rw [heq]; exact x.parity.add ⟨(k : ℤ) - (x.l : ℤ) + 2, by ring⟩

@[simp, grind =] theorem fieldIdent_l (x : N2MinimalModelLabel k) :
    x.fieldIdent.l = k - x.l := by rfl

@[simp, grind =] theorem fieldIdent_q (x : N2MinimalModelLabel k) :
    x.fieldIdent.q = x.q + ((k : ℤ) + 2) := by rfl

@[simp, grind =] theorem fieldIdent_s (x : N2MinimalModelLabel k) :
    x.fieldIdent.s = x.s + 2 := by rfl

/-- Field identification preserves the `U(1)` charge exactly. -/
@[simp, grind =] theorem charge_fieldIdent (x : N2MinimalModelLabel k) :
    x.fieldIdent.charge = x.charge := by
  rw [charge_def, charge_def]; simp only [fieldIdent_q, fieldIdent_s]; push_cast; field_simp; ring

/-- Exact integer shift `(x.s - x.q - x.l) / 2` in conformal weight under field
identification. -/
theorem weight_fieldIdent_sub (x : N2MinimalModelLabel k) :
    x.fieldIdent.weight - x.weight = (((x.s - x.q - (x.l : ℤ)) / 2 : ℤ) : ℚ) := by
  have heven : Even (x.s - x.q - (x.l : ℤ)) := by
    have heq : x.s - x.q - (x.l : ℤ) = ((x.l : ℤ) + x.q + x.s) - 2 * ((x.l : ℤ) + x.q) := by
      ring
    rw [heq]; exact x.parity.sub ⟨(x.l : ℤ) + x.q, by ring⟩
  have hdiv : (((x.s - x.q - (x.l : ℤ)) / 2 : ℤ) : ℚ) =
      ((x.s : ℚ) - (x.q : ℚ) - (x.l : ℚ)) / 2 := by
    have hq : (2 : ℚ) * (((x.s - x.q - (x.l : ℤ)) / 2 : ℤ) : ℚ) =
        (x.s : ℚ) - (x.q : ℚ) - (x.l : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' (even_iff_two_dvd.mp heven)
    linarith
  rw [hdiv, weight_def, weight_def]; simp only [fieldIdent_l, fieldIdent_q, fieldIdent_s]
  have hksub : ((k - x.l : ℕ) : ℚ) = (k : ℚ) - (x.l : ℚ) := by
    exact_mod_cast Int.ofNat_sub x.l_le
  push_cast; rw [hksub]; field_simp; ring

/-- Field identification preserves the conformal weight modulo `ℤ`. -/
theorem weight_fieldIdent_mod_int (x : N2MinimalModelLabel k) :
    ∃ z : ℤ, x.fieldIdent.weight - x.weight = (z : ℚ) :=
  ⟨(x.s - x.q - (x.l : ℤ)) / 2, x.weight_fieldIdent_sub⟩

/-- Field identification preserves the Neveu–Schwarz sector. -/
theorem isNS_fieldIdent (x : N2MinimalModelLabel k) : x.fieldIdent.IsNS ↔ x.IsNS := by
  simp only [isNS_iff, fieldIdent_s]
  have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
  exact ⟨fun h ↦ by simpa using h.sub h2, fun h ↦ h.add h2⟩

/-- Field identification preserves the Ramond sector. -/
theorem isR_fieldIdent (x : N2MinimalModelLabel k) : x.fieldIdent.IsR ↔ x.IsR := by
  rw [isR_iff_not_isNS, isR_iff_not_isNS, isNS_fieldIdent]

/-- Action of field identification on `s % 4`. -/
theorem sModFour_fieldIdent (x : N2MinimalModelLabel k) :
    x.fieldIdent.sModFour = (x.sModFour + 2) % 4 := by
  simp [sModFour_def, fieldIdent_s, Int.add_emod]

/-- Applying `fieldIdent` twice recovers `x.l`. -/
theorem fieldIdent_fieldIdent_l (x : N2MinimalModelLabel k) :
    x.fieldIdent.fieldIdent.l = x.l := by simp [fieldIdent_l, Nat.sub_sub_self x.l_le]

/-- Applying `fieldIdent` twice shifts `q` by `2 * (k + 2)`. -/
theorem fieldIdent_fieldIdent_q (x : N2MinimalModelLabel k) :
    x.fieldIdent.fieldIdent.q = x.q + 2 * ((k : ℤ) + 2) := by simp [fieldIdent_q]; ring

/-- Applying `fieldIdent` twice shifts `s` by `4`. -/
theorem fieldIdent_fieldIdent_s (x : N2MinimalModelLabel k) :
    x.fieldIdent.fieldIdent.s = x.s + 4 := by simp [fieldIdent_s]; ring

/-- Applying field identification twice shifts the conformal weight by `x.s - x.q - k`. -/
theorem weight_fieldIdent_fieldIdent_sub (x : N2MinimalModelLabel k) :
    x.fieldIdent.fieldIdent.weight - x.weight = ((x.s - x.q - (k : ℤ) : ℤ) : ℚ) := by
  rw [weight_def, weight_def]
  simp only [fieldIdent_fieldIdent_l, fieldIdent_fieldIdent_q, fieldIdent_fieldIdent_s]
  push_cast; field_simp; ring

/-- Field identification carries `ramondGroundNeg k` to the spectral flow of the top chiral
primary `(k, k, 0)`. -/
theorem fieldIdent_ramondGroundNeg (k : ℕ) :
    (ramondGroundNeg k).fieldIdent = (chiral k k le_rfl).spectralFlow 1 := by
  ext <;> simp; ring

/-- Charge conjugation involution `(l, q, s) ↦ (l, -q, -s)`. -/
def conj (x : N2MinimalModelLabel k) : N2MinimalModelLabel k where
  l := x.l; q := -x.q; s := -x.s; l_le := x.l_le
  parity := by
    have heq : (x.l : ℤ) + -x.q + -x.s = 2 * (x.l : ℤ) - ((x.l : ℤ) + x.q + x.s) := by ring
    have h2 : Even (2 * (x.l : ℤ)) := ⟨(x.l : ℤ), by ring⟩
    rw [heq]; exact h2.sub x.parity

@[simp, grind =] theorem conj_l (x : N2MinimalModelLabel k) : x.conj.l = x.l := by rfl

@[simp, grind =] theorem conj_q (x : N2MinimalModelLabel k) : x.conj.q = -x.q := by rfl

@[simp, grind =] theorem conj_s (x : N2MinimalModelLabel k) : x.conj.s = -x.s := by rfl

@[simp, grind =] theorem conj_conj (x : N2MinimalModelLabel k) : x.conj.conj = x := by
  ext <;> simp

/-- Charge conjugation preserves the conformal weight. -/
@[simp, grind =] theorem weight_conj (x : N2MinimalModelLabel k) : x.conj.weight = x.weight := by
  rw [weight_def, weight_def]; simp

/-- Charge conjugation negates the `U(1)` charge. -/
@[simp, grind =] theorem charge_conj (x : N2MinimalModelLabel k) : x.conj.charge = -x.charge := by
  rw [charge_def, charge_def]; simp only [conj_q, conj_s, Int.cast_neg]; ring

/-- Charge conjugation preserves the Neveu–Schwarz sector. -/
theorem isNS_conj (x : N2MinimalModelLabel k) : x.conj.IsNS ↔ x.IsNS := by simp [IsNS]

/-- Charge conjugation preserves the Ramond sector. -/
theorem isR_conj (x : N2MinimalModelLabel k) : x.conj.IsR ↔ x.IsR := by simp [IsR]

/-- Charge conjugation preserves membership in the fundamental range. -/
theorem inFundamentalRange_conj (x : N2MinimalModelLabel k) :
    x.conj.InFundamentalRange ↔ x.InFundamentalRange := by
  simp only [inFundamentalRange_iff, conj_l, conj_q, conj_s]
  rw [show -x.q - -x.s = -(x.q - x.s) by ring, abs_neg]

@[simp, grind =] theorem conj_chiral (k l : ℕ) (hl : l ≤ k) :
    (chiral k l hl).conj = antiChiral k l hl := by ext <;> simp

@[simp, grind =] theorem conj_antiChiral (k l : ℕ) (hl : l ≤ k) :
    (antiChiral k l hl).conj = chiral k l hl := by ext <;> simp

@[simp, grind =] theorem conj_ramondGroundPos (k : ℕ) :
    (ramondGroundPos k).conj = ramondGroundNeg k := by ext <;> simp

@[simp, grind =] theorem conj_ramondGroundNeg (k : ℕ) :
    (ramondGroundNeg k).conj = ramondGroundPos k := by ext <;> simp

@[simp, grind =] theorem conj_spectralFlow (x : N2MinimalModelLabel k) (m : ℤ) :
    (x.spectralFlow m).conj = x.conj.spectralFlow (-m) := by ext <;> simp [add_comm]

end Symmetries

end N2MinimalModelLabel

/-! ### 5. Tensor Products of Minimal Models and Critical Central Charge -/

section TensorProducts

variable {ι : Type*} [Fintype ι]

private lemma sum_div_const (f : ι → ℚ) (c : ℚ) :
    (∑ i : ι, f i) / c = ∑ i : ι, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Total central charge `∑ i, c_{k_i}` of a finite tensor product of `N = 2` minimal models
with levels `k : ι → ℕ`. -/
def totalN2CentralCharge (k : ι → ℕ) : ℚ := ∑ i : ι, n2MinimalCentralCharge (k i)

/-- Definitional formula for `Superconformal.totalN2CentralCharge`. -/
theorem totalN2CentralCharge_def (k : ι → ℕ) :
    totalN2CentralCharge k = ∑ i : ι, n2MinimalCentralCharge (k i) := by rfl

/-- The total central charge of a tensor product of `N = 2` minimal models is nonnegative. -/
theorem totalN2CentralCharge_nonneg (k : ι → ℕ) : 0 ≤ totalN2CentralCharge k :=
  Finset.sum_nonneg fun i _ ↦ n2MinimalCentralCharge_nonneg (k i)

/-- For a nonempty tensor product of `N = 2` minimal models, the total central charge is
strictly bounded above by `3 * card ι`. -/
theorem totalN2CentralCharge_lt (k : ι → ℕ) [Nonempty ι] :
    totalN2CentralCharge k < 3 * (Fintype.card ι : ℚ) := by
  rw [totalN2CentralCharge_def]
  have h : ∑ i : ι, n2MinimalCentralCharge (k i) < ∑ _i : ι, (3 : ℚ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      n2MinimalCentralCharge_lt_three (k i)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h

/-- Expansion `c_tot = 3 * card ι - 6 * ∑ i, 1 / (k_i + 2)` for the total central charge of a
tensor product of `N = 2` minimal models. -/
theorem totalN2CentralCharge_eq (k : ι → ℕ) :
    totalN2CentralCharge k =
      3 * (Fintype.card ι : ℚ) - 6 * ∑ i : ι, (1 : ℚ) / ((k i : ℚ) + 2) := by
  rw [totalN2CentralCharge_def]
  simp only [n2MinimalCentralCharge_eq_three_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have h6 : ∑ i : ι, (6 : ℚ) / ((k i : ℚ) + 2) =
      6 * ∑ i : ι, (1 : ℚ) / ((k i : ℚ) + 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h6]; ring

/-- Expression `c_tot = 3 * ∑ i, k_i / (k_i + 2)` for the total central charge. -/
theorem totalN2CentralCharge_eq_three_mul_sum (k : ι → ℕ) :
    totalN2CentralCharge k = 3 * ∑ i : ι, (k i : ℚ) / ((k i : ℚ) + 2) := by
  rw [totalN2CentralCharge_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [n2MinimalCentralCharge_def]; ring

/-- Gepner critical-dimension identity: `c_tot = 3 * (card ι - 2)` if and only if
`∑ i, 1 / (k_i + 2) = 1`. -/
theorem sum_inv_level_add_two_eq_one_iff (k : ι → ℕ) :
    totalN2CentralCharge k = 3 * ((Fintype.card ι : ℚ) - 2) ↔
      ∑ i : ι, (1 : ℚ) / ((k i : ℚ) + 2) = 1 := by
  rw [totalN2CentralCharge_eq]; constructor <;> intro h <;> linarith

/-- Calabi–Yau threefold Gepner criterion: for five minimal-model factors (`card ι = 5`),
`c_tot = 9` if and only if `∑ i, 1 / (k_i + 2) = 1`. -/
theorem totalN2CentralCharge_eq_nine_iff_sum_inv (k : ι → ℕ) (hcard : Fintype.card ι = 5) :
    totalN2CentralCharge k = 9 ↔ ∑ i : ι, (1 : ℚ) / ((k i : ℚ) + 2) = 1 := by
  have h := sum_inv_level_add_two_eq_one_iff k; rw [hcard] at h
  have h9 : (3 : ℚ) * (((5 : ℕ) : ℚ) - 2) = 9 := by norm_num
  rwa [h9] at h

/-- Equivalent form of `c_tot = 9`: `totalN2CentralCharge k = 9 ↔ ∑ i, k_i / (k_i + 2) = 3`. -/
theorem totalN2CentralCharge_eq_nine_iff_sum_div (k : ι → ℕ) :
    totalN2CentralCharge k = 9 ↔ ∑ i : ι, (k i : ℚ) / ((k i : ℚ) + 2) = 3 := by
  rw [totalN2CentralCharge_eq_three_mul_sum]; constructor <;> intro h <;> linarith

/-- Equivalence between `∑ i, 1 / (k_i + 2) = 1` and `∑ i, k_i / (k_i + 2) = 3` when
`card ι = 5`. -/
theorem sum_inv_level_add_two_eq_one_iff_sum_div (k : ι → ℕ) (hcard : Fintype.card ι = 5) :
    ∑ i : ι, (1 : ℚ) / ((k i : ℚ) + 2) = 1 ↔ ∑ i : ι, (k i : ℚ) / ((k i : ℚ) + 2) = 3 := by
  rw [← totalN2CentralCharge_eq_nine_iff_sum_inv k hcard,
    totalN2CentralCharge_eq_nine_iff_sum_div]

/-- The quintic Gepner tensor product `(k = 3)^5` has critical central charge `9`. -/
theorem totalN2CentralCharge_quintic : totalN2CentralCharge (fun _ : Fin 5 ↦ 3) = 9 := by
  rw [totalN2CentralCharge_eq_nine_iff_sum_inv _ (Fintype.card_fin 5)]; norm_num

/-- The quartic K3 Gepner tensor product `(k = 2)^4` has critical central charge `6`. -/
theorem totalN2CentralCharge_k3 : totalN2CentralCharge (fun _ : Fin 4 ↦ 2) = 6 := by
  have h := (sum_inv_level_add_two_eq_one_iff (fun _ : Fin 4 ↦ 2)).mpr (by norm_num)
  rw [Fintype.card_fin] at h; norm_num at h; exact h

/-- The elliptic-curve Gepner tensor product `(k = 1)^3` has critical central charge `3`. -/
theorem totalN2CentralCharge_elliptic : totalN2CentralCharge (fun _ : Fin 3 ↦ 1) = 3 := by
  have h := (sum_inv_level_add_two_eq_one_iff (fun _ : Fin 3 ↦ 1)).mpr (by norm_num)
  rw [Fintype.card_fin] at h; norm_num at h; exact h

/-- Factorwise BPS bound `(∑ i, |(x i).charge|) / 2 ≤ ∑ i, (x i).weight` for tensor products of
fundamental-range `s = 0` Neveu–Schwarz labels. -/
theorem sum_abs_charge_div_two_le_sum_weight {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 0)
    (hr : ∀ i, (x i).InFundamentalRange) :
    (∑ i : ι, |(x i).charge|) / 2 ≤ ∑ i : ι, (x i).weight := by
  rw [sum_div_const]
  exact Finset.sum_le_sum fun i _ ↦ N2MinimalModelLabel.weight_ge_abs_charge_div_two (hs i) (hr i)

/-- Tensor-product Neveu–Schwarz unitarity (BPS) bound `|∑ i, Q_i| / 2 ≤ ∑ i, h_i` for
fundamental-range `s = 0` primary field labels. -/
theorem sum_field_weight_ge_half_sum_charge {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 0)
    (hr : ∀ i, (x i).InFundamentalRange) :
    |∑ i : ι, (x i).charge| / 2 ≤ ∑ i : ι, (x i).weight := by
  have htri : |∑ i : ι, (x i).charge| ≤ ∑ i : ι, |(x i).charge| := Finset.abs_sum_le_sum_abs _ _
  have hdiv : |∑ i : ι, (x i).charge| / 2 ≤ (∑ i : ι, |(x i).charge|) / 2 := by linarith
  exact hdiv.trans (sum_abs_charge_div_two_le_sum_weight x hs hr)

/-- A tensor product of fundamental-range `s = 0` labels saturates `∑ h_i = (∑ Q_i) / 2` if and
only if every factor is a chiral primary (`q_i = l_i`). -/
theorem sum_weight_eq_half_sum_charge_iff {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 0)
    (hr : ∀ i, (x i).InFundamentalRange) :
    ∑ i : ι, (x i).weight = (∑ i : ι, (x i).charge) / 2 ↔
      ∀ i, (x i).q = ((x i).l : ℤ) := by
  have hle : ∀ i ∈ (Finset.univ : Finset ι), (x i).charge / 2 ≤ (x i).weight := fun i _ ↦ by
    have h1 := N2MinimalModelLabel.weight_ge_abs_charge_div_two (hs i) (hr i)
    have h2 : (x i).charge ≤ |(x i).charge| := le_abs_self (x i).charge; linarith
  rw [sum_div_const, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (N2MinimalModelLabel.weight_eq_charge_div_two_iff (hs i) (hr i)).mp
      (h i (Finset.mem_univ i)).symm
  · exact ((N2MinimalModelLabel.weight_eq_charge_div_two_iff (hs i) (hr i)).mpr (h i)).symm

/-- A tensor product of fundamental-range `s = 0` labels saturates `∑ h_i = -(∑ Q_i) / 2` if and
only if every factor is an anti-chiral primary (`q_i = -l_i`). -/
theorem sum_weight_eq_neg_half_sum_charge_iff {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 0)
    (hr : ∀ i, (x i).InFundamentalRange) :
    ∑ i : ι, (x i).weight = -(∑ i : ι, (x i).charge) / 2 ↔
      ∀ i, (x i).q = -((x i).l : ℤ) := by
  have hle : ∀ i ∈ (Finset.univ : Finset ι), -(x i).charge / 2 ≤ (x i).weight := fun i _ ↦ by
    have h1 := N2MinimalModelLabel.weight_ge_abs_charge_div_two (hs i) (hr i)
    have h2 : -(x i).charge ≤ |(x i).charge| := neg_le_abs (x i).charge; linarith
  have hdiv : -(∑ i : ι, (x i).charge) / 2 = ∑ i : ι, -(x i).charge / 2 := by
    rw [← Finset.sum_neg_distrib, sum_div_const]
  rw [hdiv, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (N2MinimalModelLabel.weight_eq_neg_charge_div_two_iff (hs i) (hr i)).mp
      (h i (Finset.mem_univ i)).symm
  · exact ((N2MinimalModelLabel.weight_eq_neg_charge_div_two_iff (hs i) (hr i)).mpr (h i)).symm

/-- Tensor-product Ramond unitarity bound `c_tot / 24 ≤ ∑ i, h_i` for fundamental-range `s = ±1`
labels. -/
theorem sum_weight_ge_totalN2CentralCharge_div_twentyFour {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 1 ∨ (x i).s = -1)
    (hr : ∀ i, (x i).InFundamentalRange) :
    totalN2CentralCharge k / 24 ≤ ∑ i : ι, (x i).weight := by
  rw [totalN2CentralCharge_def, sum_div_const]
  exact Finset.sum_le_sum fun i _ ↦
    N2MinimalModelLabel.weight_ge_centralCharge_div_twentyFour (hs i) (hr i)

/-- A tensor product of fundamental-range `s = ±1` labels achieves the Ramond ground-state weight
`c_tot / 24` if and only if every factor is a Ramond ground state (`q_i = s_i * (l_i + 1)`). -/
theorem sum_weight_eq_totalN2CentralCharge_div_twentyFour_iff {k : ι → ℕ}
    (x : ∀ i, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 1 ∨ (x i).s = -1)
    (hr : ∀ i, (x i).InFundamentalRange) :
    ∑ i : ι, (x i).weight = totalN2CentralCharge k / 24 ↔
      ∀ i, (x i).q = (x i).s * (((x i).l : ℤ) + 1) := by
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      n2MinimalCentralCharge (k i) / 24 ≤ (x i).weight := fun i _ ↦
    N2MinimalModelLabel.weight_ge_centralCharge_div_twentyFour (hs i) (hr i)
  rw [totalN2CentralCharge_def, sum_div_const, eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (N2MinimalModelLabel.weight_eq_centralCharge_div_twentyFour_iff (hs i) (hr i)).mp
      (h i (Finset.mem_univ i)).symm
  · exact ((N2MinimalModelLabel.weight_eq_centralCharge_div_twentyFour_iff (hs i) (hr i)).mpr
      (h i)).symm

end TensorProducts

end Superconformal
