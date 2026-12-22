module

public import PaperLib.NumberTheory.QSeries.TwoDissection
public import TauCeti.RingTheory.MvPowerSeries.Inverse

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Two- and Three-Dissections of Euler and Ramanujan Theta Series

Characteristic-free formal power-series identities over arbitrary commutative rings $R$ for
rescalings, $2$-dissections, and $3$-dissections of Euler's pentagonal series
`PowerSeries.pentagonalSeries` and Ramanujan's theta series `PowerSeries.ramanujanPhi` and
`PowerSeries.ramanujanPsi`, extending `PaperLib.NumberTheory.QSeries.TwoDissection`.

## Main declarations

* `PowerSeries.dissect_nsmul`, `PowerSeries.dissect_X_pow_mul_expand`,
  `PowerSeries.dissect_three_zero_of_eq`, `PowerSeries.dissect_three_one_of_eq`,
  `PowerSeries.dissect_three_two_of_eq`: dissection extraction helpers.
* `PowerSeries.expand_invOfUnit`, `PowerSeries.rescale_invOfUnit`,
  `PowerSeries.invOfUnit_mul_invOfUnit`, `PowerSeries.invOfUnit_pow`,
  `PowerSeries.eq_mul_invOfUnit_iff`,
  `PowerSeries.rescale_neg_one_expand_even`, `PowerSeries.rescale_neg_one_expand_odd`,
  `PowerSeries.constantCoeff_expand_pentagonalSeries`: unit-inverse and rescaling API
  (re-exporting `PowerSeries.map_invOfUnit_ringHom` from
  `TauCeti.RingTheory.MvPowerSeries.Inverse`).
* `PowerSeries.ramanujanPhi_rescale_neg_one_eq_mul_invOfUnit`,
  `PowerSeries.ramanujanPsi_rescale_neg_one_eq_mul_invOfUnit`,
  `PowerSeries.ramanujanPsi_eq_expand_two_sq_mul_invOfUnit`: `invOfUnit` representations.
* `PowerSeries.pentagonalSeries_sq_two_dissect`,
  `PowerSeries.pentagonalSeries_sq_eq_invOfUnit_two_dissect`,
  `PowerSeries.invOfUnit_pentagonalSeries_sq_two_dissect_cleared`,
  `PowerSeries.invOfUnit_pentagonalSeries_sq_two_dissect`,
  `PowerSeries.dissect_two_zero_pentagonalSeries_sq_invOfUnit`,
  `PowerSeries.dissect_two_one_pentagonalSeries_sq_invOfUnit`, and their `dissect 2` corollaries.
* `PowerSeries.rescale_neg_one_ramanujanPhi_three_dissect`,
  `PowerSeries.pentagonalSeries_sq_mul_expand_three_dissect`,
  `PowerSeries.rescale_neg_one_ramanujanPhi_eq_invOfUnit`,
  `PowerSeries.ramanujanPsi_three_dissect`,
  `PowerSeries.expand_two_sq_mul_expand_three_dissect`,
  `PowerSeries.ramanujanPsi_eq_invOfUnit_three_dissect`, and their `dissect 3` corollaries.

## References

* Robson da Silva, James A. Sellers, *Arithmetic Properties Satisfied by a Recent Integer
  Partition Function of Dombos*, arXiv:2606.17440 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Dissection, Rescaling, and Unit-Inverse API -/

section DissectionAndInvAPI
variable {R : Type*} [CommRing R]

/-- Natural-number scalar multiplication commutes with `PowerSeries.dissect`. -/
@[grind =] theorem dissect_nsmul (m r k : ℕ) (f : R⟦X⟧) :
    dissect m r (k • f) = k • dissect m r f := by
  ext n; simp

/-- Extracting the `r`-th `m`-dissection component of `X ^ s * expand m hm g` for `r, s < m`. -/
theorem dissect_X_pow_mul_expand {m r s : ℕ} (hm : m ≠ 0) (hr : r < m) (hs : s < m)
    (g : R⟦X⟧) : dissect m r (X ^ s * expand m hm g) = if r = s then g else 0 := by
  split_ifs with hrs
  · subst hrs; rw [dissect_X_pow_mul, dissect_expand_zero]
  · ext n; rw [coeff_dissect, map_zero, coeff_X_pow_mul']
    split_ifs with hle
    · refine coeff_expand_of_not_dvd m hm g fun ⟨k, hk⟩ ↦ hrs ?_
      have h3 : (m * k + s) % m = s := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      have h4 : (m * n + r) % m = r := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      rw [← hk, Nat.sub_add_cancel hle] at h3
      exact h4.symm.trans h3
    · rfl

/-- Extracting the residue-`0` part from a $3$-dissection
`f = g₀(X^3) + X * g₁(X^3) + X^2 * g₂(X^3)`. -/
theorem dissect_three_zero_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 0 f = g₀ := by
  rw [heq, dissect_add, dissect_add, dissect_expand_zero,
    dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Extracting the residue-`1` part from a $3$-dissection
`f = g₀(X^3) + X * g₁(X^3) + X^2 * g₂(X^3)`. -/
theorem dissect_three_one_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 1 f = g₁ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide),
    dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Extracting the residue-`2` part from a $3$-dissection
`f = g₀(X^3) + X * g₁(X^3) + X^2 * g₂(X^3)`. -/
theorem dissect_three_two_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 2 f = g₂ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide),
    dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_X_pow_mul_expand (NeZero.ne 3) (by decide) (by decide)]
  simp

/-- Expansion commutes with `invOfUnit` on power series of constant coefficient `1`. -/
theorem expand_invOfUnit {p : ℕ} (hp : p ≠ 0) {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    expand p hp (invOfUnit f 1) = invOfUnit (expand p hp f) 1 := by
  have hu : IsUnit (expand p hp f) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_expand, hf]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one,
    mul_invOfUnit _ 1 (by rw [constantCoeff_expand, hf]; rfl)]

/-- Rescaling commutes with `invOfUnit` on power series of constant coefficient `1`. -/
theorem rescale_invOfUnit (a : R) {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    rescale a (invOfUnit f 1) = invOfUnit (rescale a f) 1 := by
  have hcc : constantCoeff (rescale a f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hf]
  have hu : IsUnit (rescale a f) := by
    rw [isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hcc]

/-- Product law for `invOfUnit` on power series of constant coefficient `1`. -/
theorem invOfUnit_mul_invOfUnit {a b : R⟦X⟧} (ha : constantCoeff a = 1)
    (hb : constantCoeff b = 1) : invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hcc : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  have hu : IsUnit (a * b) := by rw [isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hcc,
    show a * b * (invOfUnit a 1 * invOfUnit b 1) = (a * invOfUnit a 1) * (b * invOfUnit b 1) by
      ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

/-- Power law for `invOfUnit` on power series of constant coefficient `1`. -/
theorem invOfUnit_pow {a : R⟦X⟧} (ha : constantCoeff a = 1) (n : ℕ) :
    invOfUnit a 1 ^ n = invOfUnit (a ^ n) 1 := by
  have hcc : constantCoeff (a ^ n) = 1 := by rw [map_pow, ha, one_pow]
  have hu : IsUnit (a ^ n) := by rw [isUnit_iff_constantCoeff, hcc]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← mul_pow, mul_invOfUnit _ 1 ha, one_pow, mul_invOfUnit _ 1 hcc]

/-- Clearing a single unit denominator of constant coefficient `1`. -/
theorem eq_mul_invOfUnit_iff {a b c : R⟦X⟧} (hb : constantCoeff b = 1) :
    a = c * invOfUnit b 1 ↔ a * b = c :=
  ⟨fun h ↦ by rw [h, mul_assoc, invOfUnit_mul _ 1 hb, mul_one],
   fun h ↦ by rw [← h, mul_assoc, mul_invOfUnit _ 1 hb, mul_one]⟩

/-- Rescaling by `-1` fixes `expand k hk f` when `k` is even. -/
theorem rescale_neg_one_expand_even {k : ℕ} (hk : k ≠ 0) (he : Even k) (f : R⟦X⟧) :
    rescale (-1 : R) (expand k hk f) = expand k hk f := by
  rw [rescale_expand, he.neg_one_pow, rescale_one, RingHom.id_apply]

/-- Rescaling by `-1` commutes with `expand k hk` when `k` is odd. -/
theorem rescale_neg_one_expand_odd {k : ℕ} (hk : k ≠ 0) (ho : Odd k) (f : R⟦X⟧) :
    rescale (-1 : R) (expand k hk f) = expand k hk (rescale (-1 : R) f) := by
  rw [rescale_expand, ho.neg_one_pow]

/-- Constant coefficient of `expand k hk (pentagonalSeries R)` is `1`. -/
@[grind =] theorem constantCoeff_expand_pentagonalSeries (k : ℕ) (hk : k ≠ 0) :
    constantCoeff (expand k hk (pentagonalSeries R)) = 1 := by
  rw [constantCoeff_expand, constantCoeff_pentagonalSeries]

private alias cc_expand_pentagonal := constantCoeff_expand_pentagonalSeries

end DissectionAndInvAPI

/-! ### Unit-Inverse Representations for Rescaled Theta Series -/

section RescaleNegOne
variable (R : Type*) [CommRing R]

/-- Unit-inverse representation $\varphi(-X) = E(X)^2 E(X^2)^{-1}$ in $R[\![X]\!]$. -/
theorem ramanujanPhi_rescale_neg_one_eq_mul_invOfUnit :
    rescale (-1) (ramanujanPhi R) =
      pentagonalSeries R ^ 2 * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 :=
  (eq_mul_invOfUnit_iff (cc_expand_pentagonal 2 (NeZero.ne 2))).mpr
    rescale_neg_one_ramanujanPhi_mul

/-- Unit-inverse representation $\psi(-X) = E(X) E(X^4) E(X^2)^{-1}$ in $R[\![X]\!]$. -/
theorem ramanujanPsi_rescale_neg_one_eq_mul_invOfUnit :
    rescale (-1) (ramanujanPsi R) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 :=
  (eq_mul_invOfUnit_iff (cc_expand_pentagonal 2 (NeZero.ne 2))).mpr
    rescale_neg_one_ramanujanPsi_mul

/-- Unit-inverse representation $\psi(X) = E(X^2)^2 E(X)^{-1}$ in $R[\![X]\!]$. -/
theorem ramanujanPsi_eq_expand_two_sq_mul_invOfUnit :
    ramanujanPsi R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * invOfUnit (pentagonalSeries R) 1 :=
  (eq_mul_invOfUnit_iff (constantCoeff_pentagonalSeries R)).mpr
    (by rw [mul_comm]; exact pentagonalSeries_mul_ramanujanPsi (R := R))

end RescaleNegOne

/-! ### Two-Dissections of $E(X)^2$ and $E(X)^{-2}$ -/

section TwoDissections
variable (R : Type*) [CommRing R]

/-- Denominator-free $2$-dissection of $E(X)^2$:
$E(X)^2 E(X^4)^2 E(X^8) E(X^{16})^2 = E(X^2) E(X^8)^6 - 2 X E(X^2) E(X^4)^2 E(X^{16})^4$. -/
theorem pentagonalSeries_sq_two_dissect :
    pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 -
        2 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
  have hphi := congrArg (rescale (-1 : R)) (ramanujanPhi_eq_expand_four_add (R := R))
  rw [map_add, map_nsmul, map_mul, rescale_neg_one_X,
    rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 8) (by decide),
    neg_mul, smul_neg, ← sub_eq_add_neg] at hphi
  have h4 := congrArg (expand 4 (NeZero.ne 4))
    (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R))
  simp only [map_mul, map_pow, ← expand_mul] at h4
  have h8 := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  simp only [map_mul, map_pow, ← expand_mul] at h8
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁; set f₈ := expand 8 (NeZero.ne 8) f₁
  set f₁₆ := expand 16 (NeZero.ne 16) f₁
  have hmul := congrArg (· * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2)) hphi
  rw [sub_mul, smul_mul_assoc] at hmul
  have hlhs : rescale (-1) (ramanujanPhi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2) =
      f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2 := by
    calc rescale (-1) (ramanujanPhi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2)
        = (rescale (-1) (ramanujanPhi R) * f₂) * f₄ ^ 2 * f₈ * f₁₆ ^ 2 := by ring
      _ = f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2 := by
          rw [rescale_neg_one_ramanujanPhi_mul]
  have hr1 : expand 4 (NeZero.ne 4) (ramanujanPhi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2) =
      f₂ * f₈ ^ 6 := by
    calc expand 4 (NeZero.ne 4) (ramanujanPhi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2)
        = (expand 4 (NeZero.ne 4) (ramanujanPhi R) * f₄ ^ 2 * f₁₆ ^ 2) * f₂ * f₈ := by ring
      _ = f₈ ^ 5 * f₂ * f₈ := by rw [h4]
      _ = f₂ * f₈ ^ 6 := by ring
  have hr2 : X * expand 8 (NeZero.ne 8) (ramanujanPsi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2) =
      X * f₂ * f₄ ^ 2 * f₁₆ ^ 4 := by
    calc X * expand 8 (NeZero.ne 8) (ramanujanPsi R) * (f₂ * f₄ ^ 2 * f₈ * f₁₆ ^ 2)
        = X * f₂ * f₄ ^ 2 * f₁₆ ^ 2 * (f₈ * expand 8 (NeZero.ne 8) (ramanujanPsi R)) := by ring
      _ = X * f₂ * f₄ ^ 2 * f₁₆ ^ 2 * f₁₆ ^ 2 := by rw [h8]
      _ = X * f₂ * f₄ ^ 2 * f₁₆ ^ 4 := by ring
  rw [hlhs, hr1, hr2] at hmul
  exact hmul

/-- Unit-inverse $2$-dissection of $E(X)^2$:
$E(X)^2 = E(X^2) E(X^8)^5 E(X^4)^{-2} E(X^{16})^{-2} - 2 X E(X^2) E(X^{16})^2 E(X^8)^{-1}$. -/
theorem pentagonalSeries_sq_eq_invOfUnit_two_dissect :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 2 *
          invOfUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R)) 1 ^ 2 -
        2 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1) := by
  have hc4 := cc_expand_pentagonal (R := R) 4 (NeZero.ne 4)
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  have hc16 := cc_expand_pentagonal (R := R) 16 (NeZero.ne 16)
  rw [invOfUnit_pow hc4, invOfUnit_pow hc16]
  have h := congrArg (· * (invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) 1 *
    invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 *
    invOfUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) 1))
    (pentagonalSeries_sq_two_dissect R)
  have h4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [map_pow, hc4, one_pow]; rfl)
  have h8 : expand 8 (NeZero.ne 8) (pentagonalSeries R) *
      invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [hc8]; rfl)
  have h16 : expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
      invOfUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [map_pow, hc16, one_pow]; rfl)
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁; set f₈ := expand 8 (NeZero.ne 8) f₁
  set f₁₆ := expand 16 (NeZero.ne 16) f₁
  set i₄ := invOfUnit (f₄ ^ 2) 1
  set i₈ := invOfUnit f₈ 1
  set i₁₆ := invOfUnit (f₁₆ ^ 2) 1
  have hl : f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2 * (i₄ * i₈ * i₁₆) = f₁ ^ 2 := by
    calc f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2 * (i₄ * i₈ * i₁₆)
        = f₁ ^ 2 * (f₄ ^ 2 * i₄) * (f₈ * i₈) * (f₁₆ ^ 2 * i₁₆) := by ring
      _ = f₁ ^ 2 := by rw [h4, h8, h16]; ring
  have hr1 : f₂ * f₈ ^ 6 * (i₄ * i₈ * i₁₆) = f₂ * f₈ ^ 5 * i₄ * i₁₆ := by
    calc f₂ * f₈ ^ 6 * (i₄ * i₈ * i₁₆)
        = f₂ * f₈ ^ 5 * (f₈ * i₈) * i₄ * i₁₆ := by ring
      _ = f₂ * f₈ ^ 5 * i₄ * i₁₆ := by rw [h8, mul_one]
  have hr2 : 2 • (X * f₂ * f₄ ^ 2 * f₁₆ ^ 4) * (i₄ * i₈ * i₁₆) =
      2 • (X * f₂ * f₁₆ ^ 2 * i₈) := by
    rw [smul_mul_assoc]; congr 1
    calc X * f₂ * f₄ ^ 2 * f₁₆ ^ 4 * (i₄ * i₈ * i₁₆)
        = X * f₂ * (f₄ ^ 2 * i₄) * f₁₆ ^ 2 * (f₁₆ ^ 2 * i₁₆) * i₈ := by ring
      _ = X * f₂ * f₁₆ ^ 2 * i₈ := by rw [h4, h16]; ring
  rw [hl, sub_mul, hr1, hr2] at h
  exact h

private lemma pentagonalSeries_sq_two_dissect_form :
    pentagonalSeries R ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 2 *
          invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 ^ 2) +
        X * expand 2 (NeZero.ne 2) (-(2 • (pentagonalSeries R *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1))) := by
  have hc2 := cc_expand_pentagonal (R := R) 2 (NeZero.ne 2)
  have hc4 := cc_expand_pentagonal (R := R) 4 (NeZero.ne 4)
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  have e4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2) _
  have e8 : expand 8 (NeZero.ne 8) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 4 (NeZero.ne 4) _
  have e16 : expand 16 (NeZero.ne 16) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 8 (NeZero.ne 8) _
  rw [pentagonalSeries_sq_eq_invOfUnit_two_dissect, sub_eq_add_neg]
  simp only [map_neg, map_nsmul, map_mul, map_pow, expand_invOfUnit _ hc2,
    expand_invOfUnit _ hc4, expand_invOfUnit _ hc8]
  rw [← e4, ← e8, ← e16]
  simp only [mul_assoc]
  rw [← mul_smul_comm 2 X, ← mul_neg]

/-- Even $2$-dissection component of $E(X)^2$ (unit-inverse form). -/
theorem dissect_two_zero_pentagonalSeries_sq_invOfUnit :
    dissect 2 0 (pentagonalSeries R ^ 2) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 2 *
        invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 ^ 2 :=
  dissect_two_zero_of_eq (pentagonalSeries_sq_two_dissect_form R)

/-- Odd $2$-dissection component of $E(X)^2$ (unit-inverse form). -/
theorem dissect_two_one_pentagonalSeries_sq_invOfUnit :
    dissect 2 1 (pentagonalSeries R ^ 2) =
      -(2 • (pentagonalSeries R * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1)) :=
  dissect_two_one_of_eq (pentagonalSeries_sq_two_dissect_form R)

/-- Cleared-product even $2$-dissection component of $E(X)^2$. -/
theorem dissect_two_zero_pentagonalSeries_sq_mul :
    dissect 2 0 (pentagonalSeries R ^ 2) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 := by
  have hc2 := cc_expand_pentagonal (R := R) 2 (NeZero.ne 2)
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  rw [dissect_two_zero_pentagonalSeries_sq_invOfUnit, invOfUnit_pow hc2, invOfUnit_pow hc8]
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  calc f₁ * f₄ ^ 5 * invOfUnit (f₂ ^ 2) 1 * invOfUnit (f₈ ^ 2) 1 * f₂ ^ 2 * f₈ ^ 2
      = f₁ * f₄ ^ 5 * (invOfUnit (f₂ ^ 2) 1 * f₂ ^ 2) * (invOfUnit (f₈ ^ 2) 1 * f₈ ^ 2) := by ring
    _ = f₁ * f₄ ^ 5 := by
        rw [invOfUnit_mul _ 1 (by rw [map_pow, hc2, one_pow]; rfl),
          invOfUnit_mul _ 1 (by rw [map_pow, hc8, one_pow]; rfl)]; ring

/-- Cleared-product odd $2$-dissection component of $E(X)^2$. -/
theorem dissect_two_one_pentagonalSeries_sq_mul :
    dissect 2 1 (pentagonalSeries R ^ 2) * expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      -(2 • (pentagonalSeries R * expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2)) := by
  have hc4 := cc_expand_pentagonal (R := R) 4 (NeZero.ne 4)
  rw [dissect_two_one_pentagonalSeries_sq_invOfUnit, neg_mul, smul_mul_assoc, mul_assoc,
    invOfUnit_mul _ 1 hc4, mul_one]

/-- Denominator-free $2$-dissection of $E(X)^{-2}$:
$E(X^2)^5 E(X^8) E(X^{16})^2 = E(X)^2 (E(X^8)^6 + 2 X E(X^4)^2 E(X^{16})^4)$. -/
theorem invOfUnit_pentagonalSeries_sq_two_dissect_cleared :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      pentagonalSeries R ^ 2 * (expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 +
        2 • (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4)) := by
  have hres := congrArg (rescale (-1 : R)) (pentagonalSeries_sq_two_dissect R)
  simp only [map_sub, map_mul, map_pow, map_nsmul, rescale_neg_one_X,
    rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 8) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 16) (by decide),
    neg_mul, smul_neg, sub_neg_eq_add] at hres
  have hmul := congrArg (pentagonalSeries R ^ 2 * ·) hres
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁; set f₈ := expand 8 (NeZero.ne 8) f₁
  set f₁₆ := expand 16 (NeZero.ne 16) f₁
  have hsq : f₁ ^ 2 * rescale (-1) f₁ ^ 2 * f₄ ^ 2 = f₂ ^ 6 := by
    calc f₁ ^ 2 * rescale (-1) f₁ ^ 2 * f₄ ^ 2
        = (rescale (-1) f₁ * f₁ * f₄) ^ 2 := by ring
      _ = (f₂ ^ 3) ^ 2 := by rw [rescale_neg_one_pentagonalSeries_mul]
      _ = f₂ ^ 6 := by ring
  have hlhs : f₁ ^ 2 * (rescale (-1) f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2) = f₂ ^ 6 * f₈ * f₁₆ ^ 2 := by
    calc f₁ ^ 2 * (rescale (-1) f₁ ^ 2 * f₄ ^ 2 * f₈ * f₁₆ ^ 2)
        = (f₁ ^ 2 * rescale (-1) f₁ ^ 2 * f₄ ^ 2) * f₈ * f₁₆ ^ 2 := by ring
      _ = f₂ ^ 6 * f₈ * f₁₆ ^ 2 := by rw [hsq]
  have hrhs : f₁ ^ 2 * (f₂ * f₈ ^ 6 + 2 • (X * f₂ * f₄ ^ 2 * f₁₆ ^ 4)) =
      f₂ * (f₁ ^ 2 * (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4))) := by
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm]; ring_nf
  rw [hlhs, hrhs] at hmul
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_left_cancel ?_
  calc f₂ * (f₂ ^ 5 * f₈ * f₁₆ ^ 2) = f₂ ^ 6 * f₈ * f₁₆ ^ 2 := by ring
    _ = f₂ * (f₁ ^ 2 * (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4))) := hmul

/-- Unit-inverse $2$-dissection of $E(X)^{-2}$:
$E(X)^{-2} = E(X^8)^5 E(X^2)^{-5} E(X^{16})^{-2} +
  2 X E(X^4)^2 E(X^{16})^2 E(X^2)^{-5} E(X^8)^{-1}$. -/
theorem invOfUnit_pentagonalSeries_sq_two_dissect :
    invOfUnit (pentagonalSeries R) 1 ^ 2 =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
          invOfUnit (expand 16 (NeZero.ne 16) (pentagonalSeries R)) 1 ^ 2 +
        2 • (X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
          invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc2 := cc_expand_pentagonal (R := R) 2 (NeZero.ne 2)
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  have hc16 := cc_expand_pentagonal (R := R) 16 (NeZero.ne 16)
  rw [invOfUnit_pow hc1, invOfUnit_pow hc2, invOfUnit_pow hc16]
  set f₁ := pentagonalSeries R; set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁; set f₈ := expand 8 (NeZero.ne 8) f₁
  set f₁₆ := expand 16 (NeZero.ne 16) f₁
  set i₁ := invOfUnit (f₁ ^ 2) 1
  set i₂ := invOfUnit (f₂ ^ 5) 1
  set i₈ := invOfUnit f₈ 1
  set i₁₆ := invOfUnit (f₁₆ ^ 2) 1
  have h1 : f₁ ^ 2 * i₁ = 1 := mul_invOfUnit _ 1 (by rw [map_pow, hc1, one_pow]; rfl)
  have h2 : f₂ ^ 5 * i₂ = 1 := mul_invOfUnit _ 1 (by rw [map_pow, hc2, one_pow]; rfl)
  have h8 : f₈ * i₈ = 1 := mul_invOfUnit _ 1 (by rw [hc8]; rfl)
  have h16 : f₁₆ ^ 2 * i₁₆ = 1 := mul_invOfUnit _ 1 (by rw [map_pow, hc16, one_pow]; rfl)
  have h := congrArg (· * (i₁ * i₂ * i₈ * i₁₆))
    (invOfUnit_pentagonalSeries_sq_two_dissect_cleared R)
  have hl : f₂ ^ 5 * f₈ * f₁₆ ^ 2 * (i₁ * i₂ * i₈ * i₁₆) = i₁ := by
    calc f₂ ^ 5 * f₈ * f₁₆ ^ 2 * (i₁ * i₂ * i₈ * i₁₆)
        = (f₂ ^ 5 * i₂) * (f₈ * i₈) * (f₁₆ ^ 2 * i₁₆) * i₁ := by ring
      _ = i₁ := by rw [h2, h8, h16]; ring
  have hr : f₁ ^ 2 * (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4)) * (i₁ * i₂ * i₈ * i₁₆) =
      f₈ ^ 5 * i₂ * i₁₆ + 2 • (X * f₄ ^ 2 * f₁₆ ^ 2 * i₂ * i₈) := by
    calc f₁ ^ 2 * (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4)) * (i₁ * i₂ * i₈ * i₁₆)
        = (f₁ ^ 2 * i₁) * (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4)) * (i₂ * i₈ * i₁₆) := by ring
      _ = (f₈ ^ 6 + 2 • (X * f₄ ^ 2 * f₁₆ ^ 4)) * (i₂ * i₈ * i₁₆) := by rw [h1, one_mul]
      _ = f₈ ^ 5 * (f₈ * i₈) * i₂ * i₁₆ +
            2 • (X * f₄ ^ 2 * f₁₆ ^ 2 * (f₁₆ ^ 2 * i₁₆) * i₂ * i₈) := by
          rw [add_mul, smul_mul_assoc]; ring_nf
      _ = f₈ ^ 5 * i₂ * i₁₆ + 2 • (X * f₄ ^ 2 * f₁₆ ^ 2 * i₂ * i₈) := by rw [h8, h16]; ring
  rw [hl, hr] at h
  exact h

private lemma invOfUnit_pentagonalSeries_sq_two_dissect_form :
    invOfUnit (pentagonalSeries R) 1 ^ 2 =
      expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
          invOfUnit (pentagonalSeries R) 1 ^ 5 *
          invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 ^ 2) +
        X * expand 2 (NeZero.ne 2) (2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
          invOfUnit (pentagonalSeries R) 1 ^ 5 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1)) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc4 := cc_expand_pentagonal (R := R) 4 (NeZero.ne 4)
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  have e4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2) _
  have e8 : expand 8 (NeZero.ne 8) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 4 (NeZero.ne 4) _
  have e16 : expand 16 (NeZero.ne 16) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 8 (NeZero.ne 8) (pentagonalSeries R)) :=
    expand_mul 2 (NeZero.ne 2) 8 (NeZero.ne 8) _
  rw [invOfUnit_pentagonalSeries_sq_two_dissect]
  simp only [map_nsmul, map_mul, map_pow, expand_invOfUnit _ hc1,
    expand_invOfUnit _ hc4, expand_invOfUnit _ hc8]
  rw [← e4, ← e8, ← e16]
  simp only [mul_assoc]
  rw [← mul_smul_comm 2 X]

/-- Even $2$-dissection component of $E(X)^{-2}$ (unit-inverse form). -/
theorem dissect_two_zero_invOfUnit_pentagonalSeries_sq :
    dissect 2 0 (invOfUnit (pentagonalSeries R) 1 ^ 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 *
        invOfUnit (pentagonalSeries R) 1 ^ 5 *
        invOfUnit (expand 8 (NeZero.ne 8) (pentagonalSeries R)) 1 ^ 2 :=
  dissect_two_zero_of_eq (invOfUnit_pentagonalSeries_sq_two_dissect_form R)

/-- Odd $2$-dissection component of $E(X)^{-2}$ (unit-inverse form). -/
theorem dissect_two_one_invOfUnit_pentagonalSeries_sq :
    dissect 2 1 (invOfUnit (pentagonalSeries R) 1 ^ 2) =
      2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) :=
  dissect_two_one_of_eq (invOfUnit_pentagonalSeries_sq_two_dissect_form R)

/-- Cleared-product even $2$-dissection component of $E(X)^{-2}$. -/
theorem dissect_two_zero_invOfUnit_pentagonalSeries_sq_mul :
    dissect 2 0 (invOfUnit (pentagonalSeries R) 1 ^ 2) * pentagonalSeries R ^ 5 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc8 := cc_expand_pentagonal (R := R) 8 (NeZero.ne 8)
  rw [dissect_two_zero_invOfUnit_pentagonalSeries_sq, invOfUnit_pow hc1, invOfUnit_pow hc8]
  set f₁ := pentagonalSeries R
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  calc f₄ ^ 5 * invOfUnit (f₁ ^ 5) 1 * invOfUnit (f₈ ^ 2) 1 * f₁ ^ 5 * f₈ ^ 2
      = f₄ ^ 5 * (invOfUnit (f₁ ^ 5) 1 * f₁ ^ 5) * (invOfUnit (f₈ ^ 2) 1 * f₈ ^ 2) := by ring
    _ = f₄ ^ 5 := by
        rw [invOfUnit_mul _ 1 (by rw [map_pow, hc1, one_pow]; rfl),
          invOfUnit_mul _ 1 (by rw [map_pow, hc8, one_pow]; rfl)]; ring

/-- Cleared-product odd $2$-dissection component of $E(X)^{-2}$. -/
theorem dissect_two_one_invOfUnit_pentagonalSeries_sq_mul :
    dissect 2 1 (invOfUnit (pentagonalSeries R) 1 ^ 2) * pentagonalSeries R ^ 5 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc4 := cc_expand_pentagonal (R := R) 4 (NeZero.ne 4)
  rw [dissect_two_one_invOfUnit_pentagonalSeries_sq, invOfUnit_pow hc1, smul_mul_assoc,
    smul_mul_assoc]
  congr 1
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  calc f₂ ^ 2 * f₈ ^ 2 * invOfUnit (f₁ ^ 5) 1 * invOfUnit f₄ 1 * f₁ ^ 5 * f₄
      = f₂ ^ 2 * f₈ ^ 2 * (invOfUnit (f₁ ^ 5) 1 * f₁ ^ 5) * (invOfUnit f₄ 1 * f₄) := by ring
    _ = f₂ ^ 2 * f₈ ^ 2 := by
        rw [invOfUnit_mul _ 1 (by rw [map_pow, hc1, one_pow]; rfl),
          invOfUnit_mul _ 1 hc4]; ring

end TwoDissections

/-! ### Three-Dissections of $\varphi(-X)$ and $\psi(X)$ -/

section ThreeDissectionsPhiPsi
variable (R : Type*) [CommRing R]

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private def intEquivThreeMod : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ where
  toFun
    | Sum.inl m => 3 * m
    | Sum.inr (Sum.inl m) => 3 * m + 1
    | Sum.inr (Sum.inr m) => -(3 * m + 1)
  invFun k :=
    if k % 3 = 0 then Sum.inl (k / 3)
    else if k % 3 = 1 then Sum.inr (Sum.inl (k / 3))
    else Sum.inr (Sum.inr ((-k) / 3))
  left_inv x := by
    rcases x with m | m | m <;> dsimp only
    · rw [ite_eq_left (by omega : 3 * m % 3 = 0),
        Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
    · rw [ite_eq_right (by omega : (3 * m + 1) % 3 ≠ 0),
        ite_eq_left (by omega : (3 * m + 1) % 3 = 1), show (3 * m + 1) / 3 = m by omega]
    · rw [ite_eq_right (by omega : (-(3 * m + 1)) % 3 ≠ 0),
        ite_eq_right (by omega : (-(3 * m + 1)) % 3 ≠ 1),
        show (- -(3 * m + 1)) / 3 = m by omega]
  right_inv k := by
    dsimp only; split_ifs with h0 h1 <;> dsimp only <;> omega

private def natPlusIntEquivNat : ℕ ⊕ ℤ ≃ ℕ where
  toFun
    | Sum.inl k => 3 * k + 1
    | Sum.inr (Int.ofNat m) => 3 * m
    | Sum.inr (Int.negSucc r) => 3 * r + 2
  invFun n :=
    if n % 3 = 1 then Sum.inl (n / 3)
    else if n % 3 = 0 then Sum.inr (Int.ofNat (n / 3))
    else Sum.inr (Int.negSucc (n / 3))
  left_inv x := by
    rcases x with k | m
    · dsimp only
      rw [ite_eq_left (by omega : (3 * k + 1) % 3 = 1), show (3 * k + 1) / 3 = k by omega]
    · cases m with
      | ofNat m =>
        dsimp only
        rw [ite_eq_right (by omega : (3 * m) % 3 ≠ 1),
          ite_eq_left (by omega : (3 * m) % 3 = 0), Nat.mul_div_right _ (by decide : 0 < 3)]
      | negSucc r =>
        dsimp only
        rw [ite_eq_right (by omega : (3 * r + 2) % 3 ≠ 1),
          ite_eq_right (by omega : (3 * r + 2) % 3 ≠ 0), show (3 * r + 2) / 3 = r by omega]
  right_inv n := by
    dsimp only; split_ifs with h1 h0 <;> dsimp only <;> omega

private lemma hasSum_elim {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : α → M} {g : β → M} {a b : M}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a + b) :=
  HasSum.sum (f := Sum.elim f g) hf hg

private lemma neg_one_pow_sq_eq_negOnePow (n : ℕ) :
    ((-1 : R⟦X⟧) ^ (n * n)) = (n : ℤ).negOnePow := by
  rw [Int.coe_negOnePow, Int.natAbs_natCast]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he1 : Even ((k + k) * (k + k)) := ⟨2 * k * k, by ring⟩
    have he2 : Even (k + k) := ⟨k, rfl⟩
    rw [he1.neg_one_pow, he2.neg_one_pow]
  · have ho1 : Odd ((2 * k + 1) * (2 * k + 1)) := ⟨2 * k * k + 2 * k, by ring⟩
    have ho2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [ho1.neg_one_pow, ho2.neg_one_pow]

private lemma X_mul_jacobiTerm_neg15_neg3 (m : ℤ) :
    (X : R⟦X⟧) * jacobiTerm (-(X : R⟦X⟧) ^ 15) (-X ^ 3) m =
      m.negOnePow • (X : R⟦X⟧) ^ (3 * m + 1).natAbs ^ 2 := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast]
    have ht1 := two_mul_tri n
    have ht2 := two_mul_tri_pred n
    have hexp : 1 + 15 * (n * (n + 1) / 2) + 3 * (n * (n - 1) / 2) = (3 * n + 1) ^ 2 := by
      rcases n with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel] at ht2
        refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
        calc 2 * (1 + 15 * ((k + 1) * (k + 1 + 1) / 2) + 3 * ((k + 1) * k / 2))
            = 2 + 15 * (2 * ((k + 1) * (k + 1 + 1) / 2)) +
                3 * (2 * ((k + 1) * k / 2)) := by ring
          _ = 2 + 15 * ((k + 1) * (k + 1 + 1)) + 3 * ((k + 1) * k) := by rw [ht1, ht2]
          _ = 2 * (3 * (k + 1) + 1) ^ 2 := by ring
    have hpar : n * (n + 1) / 2 + n * (n - 1) / 2 = n * n := by
      rcases n with _ | k
      · rfl
      · simp only [Nat.add_sub_cancel] at ht2
        refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
        calc 2 * ((k + 1) * (k + 1 + 1) / 2 + (k + 1) * k / 2)
            = 2 * ((k + 1) * (k + 1 + 1) / 2) + 2 * ((k + 1) * k / 2) := by ring
          _ = (k + 1) * (k + 1 + 1) + (k + 1) * k := by rw [ht1, ht2]
          _ = 2 * ((k + 1) * (k + 1)) := by ring
    have hnat : (3 * (n : ℤ) + 1).natAbs = 3 * n + 1 := by omega
    rw [neg_pow ((X : R⟦X⟧) ^ 15), neg_pow ((X : R⟦X⟧) ^ 3), ← pow_mul, ← pow_mul]
    calc (X : R⟦X⟧) * ((-1) ^ (n * (n + 1) / 2) * X ^ (15 * (n * (n + 1) / 2)) *
          ((-1) ^ (n * (n - 1) / 2) * X ^ (3 * (n * (n - 1) / 2))))
        = ((-1) ^ (n * (n + 1) / 2) * (-1) ^ (n * (n - 1) / 2)) *
            (X ^ (15 * (n * (n + 1) / 2)) * X ^ (3 * (n * (n - 1) / 2)) * X) := by ring
      _ = (-1) ^ (n * (n + 1) / 2 + n * (n - 1) / 2) *
            X ^ (1 + 15 * (n * (n + 1) / 2) + 3 * (n * (n - 1) / 2)) := by
          rw [← pow_add, ← pow_add, ← pow_succ]; congr 2; ring
      _ = (n : ℤ).negOnePow • (X : R⟦X⟧) ^ (3 * (n : ℤ) + 1).natAbs ^ 2 := by
          rw [hpar, neg_one_pow_sq_eq_negOnePow, hexp, hnat, ← zsmul_eq_mul, ← Units.smul_def]
  | negSucc n =>
    simp only [jacobiTerm_negSucc]
    have ht1 := two_mul_tri n
    have ht2 := two_mul_tri (n + 1)
    have hexp : 1 + 15 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2) = (3 * n + 2) ^ 2 := by
      refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
      calc 2 * (1 + 15 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2))
          = 2 + 15 * (2 * (n * (n + 1) / 2)) +
              3 * (2 * ((n + 1) * (n + 1 + 1) / 2)) := by ring
        _ = 2 + 15 * (n * (n + 1)) + 3 * ((n + 1) * (n + 1 + 1)) := by rw [ht1, ht2]
        _ = 2 * (3 * n + 2) ^ 2 := by ring
    have hpar : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) * (n + 1) := by
      refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
      calc 2 * (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2)
          = 2 * (n * (n + 1) / 2) + 2 * ((n + 1) * (n + 1 + 1) / 2) := by ring
        _ = n * (n + 1) + (n + 1) * (n + 1 + 1) := by rw [ht1, ht2]
        _ = 2 * ((n + 1) * (n + 1)) := by ring
    have hnat : (3 * Int.negSucc n + 1).natAbs = 3 * n + 2 := by
      rw [Int.negSucc_eq]; omega
    rw [neg_pow ((X : R⟦X⟧) ^ 15), neg_pow ((X : R⟦X⟧) ^ 3), ← pow_mul, ← pow_mul]
    calc (X : R⟦X⟧) * ((-1) ^ (n * (n + 1) / 2) * X ^ (15 * (n * (n + 1) / 2)) *
          ((-1) ^ ((n + 1) * (n + 2) / 2) * X ^ (3 * ((n + 1) * (n + 2) / 2))))
        = ((-1) ^ (n * (n + 1) / 2) * (-1) ^ ((n + 1) * (n + 2) / 2)) *
            (X ^ (15 * (n * (n + 1) / 2)) * X ^ (3 * ((n + 1) * (n + 2) / 2)) * X) := by ring
      _ = (-1) ^ (n * (n + 1) / 2 + (n + 1) * (n + 2) / 2) *
            X ^ (1 + 15 * (n * (n + 1) / 2) + 3 * ((n + 1) * (n + 2) / 2)) := by
          rw [← pow_add, ← pow_add, ← pow_succ]; congr 2; ring
      _ = (Int.negSucc n).negOnePow • (X : R⟦X⟧) ^ (3 * Int.negSucc n + 1).natAbs ^ 2 := by
          rw [hnat, hpar, neg_one_pow_sq_eq_negOnePow, Int.negSucc_eq,
            show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.negOnePow_neg, hexp, ← zsmul_eq_mul, ← Units.smul_def]

private lemma jacobiTerm_six_three (m : ℤ) :
    jacobiTerm ((X : R⟦X⟧) ^ 6) (X ^ 3) m =
      (X : R⟦X⟧) ^ (let n := match m with | Int.ofNat k => 3 * k | Int.negSucc r => 3 * r + 2
        n * (n + 1) / 2) := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri k
    have h2 := two_mul_tri_pred k
    have h3 := two_mul_tri (3 * k)
    rcases k with _ | t
    · rfl
    · simp only [Nat.add_sub_cancel] at h2
      refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
      calc 2 * (6 * ((t + 1) * (t + 1 + 1) / 2) + 3 * ((t + 1) * t / 2))
          = 6 * (2 * ((t + 1) * (t + 1 + 1) / 2)) + 3 * (2 * ((t + 1) * t / 2)) := by ring
        _ = 6 * ((t + 1) * (t + 1 + 1)) + 3 * ((t + 1) * t) := by rw [h1, h2]
        _ = 3 * (t + 1) * (3 * (t + 1) + 1) := by ring
        _ = 2 * (3 * (t + 1) * (3 * (t + 1) + 1) / 2) := h3.symm
  | negSucc r =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := two_mul_tri r
    have h2 := two_mul_tri (r + 1)
    have h3 := two_mul_tri (3 * r + 2)
    refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
    calc 2 * (6 * (r * (r + 1) / 2) + 3 * ((r + 1) * (r + 2) / 2))
        = 6 * (2 * (r * (r + 1) / 2)) + 3 * (2 * ((r + 1) * (r + 1 + 1) / 2)) := by ring
      _ = 6 * (r * (r + 1)) + 3 * ((r + 1) * (r + 1 + 1)) := by rw [h1, h2]
      _ = (3 * r + 2) * (3 * r + 2 + 1) := by ring
      _ = 2 * ((3 * r + 2) * (3 * r + 2 + 1) / 2) := h3.symm

private lemma negOnePow_three_mul_add_one (m : ℤ) :
    (3 * m + 1).negOnePow = -m.negOnePow := by
  rw [show 3 * m + 1 = 2 * m + m + 1 by ring, Int.negOnePow_add, Int.negOnePow_add,
    Int.negOnePow_two_mul, Int.negOnePow_one, one_mul, mul_neg_one]

private lemma tprod_one_sub_mod_six_pair [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) := by
  have hm3 : Multipliable fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have h3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := R))
  have h9 := congrArg (expand 9 (NeZero.ne 9)) (tprod_one_sub_odd_mul_expand_two (R := R))
  rw [map_mul, ← expand_mul, expand_tprod hm3] at h3 h9
  have h3e : expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      (∏' k : ℕ, (1 - (X : R⟦X⟧) ^ (6 * k + 3))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    rw [show (expand 6 (NeZero.ne 6) (pentagonalSeries R)) =
        expand (3 * 2) (NeZero.ne 6) (pentagonalSeries R) from rfl,
      show (fun k : ℕ ↦ (1 - (X : R⟦X⟧) ^ (6 * k + 3))) =
        fun k : ℕ ↦ expand 3 (NeZero.ne 3) (1 - (X : R⟦X⟧) ^ (2 * k + 1)) from funext fun k ↦ by
          rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega]
    exact h3.symm
  have h9e : expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 9))) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) := by
    rw [show (expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
        expand (9 * 2) (NeZero.ne 18) (pentagonalSeries R) from rfl,
      show (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (18 * n + 9))) =
        fun n : ℕ ↦ expand 9 (NeZero.ne 9) (1 - (X : R⟦X⟧) ^ (2 * n + 1)) from funext fun n ↦ by
          rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega]
    exact h9.symm
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun k : ℕ ↦ 1 - (X : R⟦X⟧) ^ (6 * k + 3))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have h0' : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (3 * n + 0) + 3))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
  have h1' : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (3 * n + 1) + 3))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 9)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
  have h2' : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (6 * (3 * n + 2) + 3))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 - (X : R⟦X⟧) ^ e) (by omega))
  rw [h0', h1', h2'] at hsplit
  rw [hsplit] at h3e
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R)
      = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 9))) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by rw [h9e]
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 9))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R)) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) := by ring
    _ = expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) := by rw [← h3e]

private lemma tprod_one_add_mod_nine_pair [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) := by
  have hm1 : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [add_sub_cancel_left]; refine pow_dvd_pow (X : R⟦X⟧) ?_
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have h3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
  have h9 := congrArg (expand 9 (NeZero.ne 9)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
  rw [map_mul, ← expand_mul, expand_tprod hm1] at h3 h9
  have h3e : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      (∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (3 * k + 3))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
    rw [show expand 6 (NeZero.ne 6) (pentagonalSeries R) =
        expand (3 * 2) (NeZero.ne 6) (pentagonalSeries R) from rfl,
      show (fun k : ℕ ↦ (1 + (X : R⟦X⟧) ^ (3 * k + 3))) =
        fun k : ℕ ↦ expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (k + 1)) from funext fun k ↦ by
          rw [map_add, map_one, map_pow, expand_X, ← pow_mul, mul_add, mul_one]]
    exact h3.symm
  have h9e : expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 9))) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) := by
    rw [show expand 18 (NeZero.ne 18) (pentagonalSeries R) =
        expand (9 * 2) (NeZero.ne 18) (pentagonalSeries R) from rfl,
      show (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (9 * n + 9))) =
        fun n : ℕ ↦ expand 9 (NeZero.ne 9) (1 + (X : R⟦X⟧) ^ (n + 1)) from funext fun n ↦ by
          rw [map_add, map_one, map_pow, expand_X, ← pow_mul, mul_add, mul_one]]
    exact h9.symm
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun k : ℕ ↦ 1 + (X : R⟦X⟧) ^ (3 * k + 3))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have h0' : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 0) + 3))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 + (X : R⟦X⟧) ^ e) (by omega))
  have h1' : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 1) + 3))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 + (X : R⟦X⟧) ^ e) (by omega))
  have h2' : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * (3 * n + 2) + 3))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 9)) :=
    congrArg tprod (funext fun n ↦ congrArg (fun e ↦ 1 + (X : R⟦X⟧) ^ e) (by omega))
  rw [h0', h1', h2'] at hsplit
  rw [hsplit] at h3e
  calc (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R)
      = (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 9))) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R)) := by rw [h9e]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) *
          (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 9))) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) := by ring
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) := by rw [← h3e]

/-- Denominator-free $3$-dissection of $\varphi(-X)$:
$\varphi(-X) E(X^6) E(X^9) E(X^{18}) = E(X^6) E(X^9)^3 - 2 X E(X^3) E(X^{18})^3$. -/
theorem rescale_neg_one_ramanujanPhi_three_dissect :
    rescale (-1) (ramanujanPhi R) * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 -
        2 • (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hF : HasSum (fun k : ℤ ↦ k.negOnePow • (X : R⟦X⟧) ^ k.natAbs ^ 2)
      (rescale (-1) (ramanujanPhi R)) := hasSum_rescale_neg_one_ramanujanPhi
  have h0 : HasSum (fun m : ℤ ↦ (3 * m).negOnePow • (X : R⟦X⟧) ^ (3 * m).natAbs ^ 2)
      (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R))) := by
    refine (hasSum_expand hF 9 (NeZero.ne 9)).congr_fun fun m ↦ ?_
    simp only [Units.smul_def, map_zsmul, map_pow, expand_X, ← pow_mul]
    have hpar : (3 * m).negOnePow = m.negOnePow := by
      rw [show 3 * m = 2 * m + m by ring, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul]
    have hexp : 9 * m.natAbs ^ 2 = (3 * m).natAbs ^ 2 := by
      rw [Int.natAbs_mul]; norm_num; ring
    rw [hpar, hexp]
  set J : R⟦X⟧ := ∑' m : ℤ, jacobiTerm (-(X : R⟦X⟧) ^ 15) (-X ^ 3) m
  have hJ : HasSum (jacobiTerm (-(X : R⟦X⟧) ^ 15) (-X ^ 3)) J :=
    (summable_jacobiTerm (by simp) (by simp)).hasSum
  have h1 : HasSum (fun m : ℤ ↦ (3 * m + 1).negOnePow • (X : R⟦X⟧) ^ (3 * m + 1).natAbs ^ 2)
      (-(X * J)) := by
    refine (hJ.mul_left (X : R⟦X⟧)).neg.congr_fun fun m ↦ ?_
    rw [X_mul_jacobiTerm_neg15_neg3, negOnePow_three_mul_add_one,
      Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul]
  have h2 : HasSum
      (fun m : ℤ ↦ (-(3 * m + 1)).negOnePow • (X : R⟦X⟧) ^ (-(3 * m + 1)).natAbs ^ 2)
      (-(X * J)) := by
    refine h1.congr_fun fun m ↦ ?_
    rw [Int.negOnePow_neg, Int.natAbs_neg]
  have hsum : rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) - 2 • (X * J) := by
    have h012 : HasSum ((fun k : ℤ ↦ k.negOnePow • (X : R⟦X⟧) ^ k.natAbs ^ 2) ∘
        intEquivThreeMod)
        (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) + (-(X * J) + -(X * J))) := by
      refine (hasSum_elim h0 (hasSum_elim h1 h2)).congr_fun fun x ↦ ?_
      rcases x with m | m | m <;> rfl
    have hcomb := (intEquivThreeMod.hasSum_iff.mp h012).unique hF
    nth_rw 1 [← hcomb]
    rw [two_smul]; ring
  have hjtp := jacobi_triple_product (a := -(X : R⟦X⟧) ^ 15) (b := -X ^ 3) (by simp) (by simp)
  have hj_eq : J = expand 18 (NeZero.ne 18) (pentagonalSeries R) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) := by
    dsimp only [J]
    rw [← hjtp]
    have hab : (-(X : R⟦X⟧) ^ 15) * (-X ^ 3) = X ^ 18 := by ring
    rw [hab, expand_pentagonalSeries_eq_tprod]
    congr 1
    · congr 1
      · exact congrArg tprod (funext fun n ↦ by rw [← pow_mul])
      · exact congrArg tprod (funext fun n ↦ by
          rw [← pow_mul, neg_mul, ← pow_add, add_comm 15, ← sub_eq_add_neg])
    · exact congrArg tprod (funext fun n ↦ by
        rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg])
  have h9 := congrArg (expand 9 (NeZero.ne 9)) (rescale_neg_one_ramanujanPhi_mul (R := R))
  rw [map_mul, map_pow, ← expand_mul] at h9
  set f₃ := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f₉ := expand 9 (NeZero.ne 9) (pentagonalSeries R)
  set f₁₈ := expand 18 (NeZero.ne 18) (pentagonalSeries R)
  have hJmul : J * f₆ * f₉ = f₃ * f₁₈ ^ 2 := by
    calc J * f₆ * f₉
        = f₁₈ * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 3))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (18 * n + 15))) * f₆ * f₉) := by rw [hj_eq]; ring
      _ = f₁₈ * (f₃ * f₁₈) := by rw [tprod_one_sub_mod_six_pair]
      _ = f₃ * f₁₈ ^ 2 := by ring
  have hres := congrArg (· * (f₆ * f₉ * f₁₈)) hsum
  rw [sub_mul, smul_mul_assoc] at hres
  have hr1 : expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) * (f₆ * f₉ * f₁₈) =
      f₆ * f₉ ^ 3 := by
    calc expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) * (f₆ * f₉ * f₁₈)
        = (expand 9 (NeZero.ne 9) (rescale (-1) (ramanujanPhi R)) * f₁₈) * f₆ * f₉ := by ring
      _ = f₉ ^ 2 * f₆ * f₉ := by rw [h9]
      _ = f₆ * f₉ ^ 3 := by ring
  have hr2 : X * J * (f₆ * f₉ * f₁₈) = X * f₃ * f₁₈ ^ 3 := by
    calc X * J * (f₆ * f₉ * f₁₈)
        = X * (J * f₆ * f₉) * f₁₈ := by ring
      _ = X * (f₃ * f₁₈ ^ 2) * f₁₈ := by rw [hJmul]
      _ = X * f₃ * f₁₈ ^ 3 := by ring
  rw [hr1, hr2] at hres
  calc rescale (-1) (ramanujanPhi R) * f₆ * f₉ * f₁₈
      = rescale (-1) (ramanujanPhi R) * (f₆ * f₉ * f₁₈) := by ring
    _ = f₆ * f₉ ^ 3 - 2 • (X * f₃ * f₁₈ ^ 3) := hres

/-- Denominator-free $3$-dissection of $E(X)^2 / E(X^2)$:
$E(X)^2 E(X^6) E(X^9) E(X^{18}) = E(X^2) E(X^6) E(X^9)^3 - 2 X E(X^2) E(X^3) E(X^{18})^3$. -/
theorem pentagonalSeries_sq_mul_expand_three_dissect :
    pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 -
        2 • (X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) := by
  have h := congrArg (expand 2 (NeZero.ne 2) (pentagonalSeries R) * ·)
    (rescale_neg_one_ramanujanPhi_three_dissect R)
  rw [mul_sub, mul_smul_comm] at h
  calc pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R)
      = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          (rescale (-1) (ramanujanPhi R) * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
          rw [← rescale_neg_one_ramanujanPhi_mul]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          (expand 6 (NeZero.ne 6) (pentagonalSeries R) *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3) -
          2 • (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
              expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3)) := h
    _ = _ := by ring_nf

/-- Unit-inverse $3$-dissection of $\varphi(-X)$:
$\varphi(-X) = E(X^9)^2 E(X^{18})^{-1} - 2 X E(X^3) E(X^{18})^2 E(X^6)^{-1} E(X^9)^{-1}$. -/
theorem rescale_neg_one_ramanujanPhi_eq_invOfUnit :
    rescale (-1) (ramanujanPhi R) =
      expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) 1 -
        2 • (X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1) := by
  have hc6 := cc_expand_pentagonal (R := R) 6 (NeZero.ne 6)
  have hc9 := cc_expand_pentagonal (R := R) 9 (NeZero.ne 9)
  have hc18 := cc_expand_pentagonal (R := R) 18 (NeZero.ne 18)
  set f₃ := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f₉ := expand 9 (NeZero.ne 9) (pentagonalSeries R)
  set f₁₈ := expand 18 (NeZero.ne 18) (pentagonalSeries R)
  set i₆ := invOfUnit f₆ 1
  set i₉ := invOfUnit f₉ 1
  set i₁₈ := invOfUnit f₁₈ 1
  have h := congrArg (· * (i₆ * i₉ * i₁₈)) (rescale_neg_one_ramanujanPhi_three_dissect R)
  have u6 : f₆ * i₆ = 1 := mul_invOfUnit _ 1 hc6
  have u9 : f₉ * i₉ = 1 := mul_invOfUnit _ 1 hc9
  have u18 : f₁₈ * i₁₈ = 1 := mul_invOfUnit _ 1 hc18
  have hl : rescale (-1) (ramanujanPhi R) * f₆ * f₉ * f₁₈ * (i₆ * i₉ * i₁₈) =
      rescale (-1) (ramanujanPhi R) := by
    calc rescale (-1) (ramanujanPhi R) * f₆ * f₉ * f₁₈ * (i₆ * i₉ * i₁₈)
        = rescale (-1) (ramanujanPhi R) * (f₆ * i₆) * (f₉ * i₉) * (f₁₈ * i₁₈) := by ring
      _ = rescale (-1) (ramanujanPhi R) := by rw [u6, u9, u18]; ring
  have hr1 : f₆ * f₉ ^ 3 * (i₆ * i₉ * i₁₈) = f₉ ^ 2 * i₁₈ := by
    calc f₆ * f₉ ^ 3 * (i₆ * i₉ * i₁₈)
        = (f₆ * i₆) * f₉ ^ 2 * (f₉ * i₉) * i₁₈ := by ring
      _ = f₉ ^ 2 * i₁₈ := by rw [u6, u9]; ring
  have hr2 : 2 • (X * f₃ * f₁₈ ^ 3) * (i₆ * i₉ * i₁₈) = 2 • (X * f₃ * f₁₈ ^ 2 * i₆ * i₉) := by
    rw [smul_mul_assoc]; congr 1
    calc X * f₃ * f₁₈ ^ 3 * (i₆ * i₉ * i₁₈)
        = X * f₃ * f₁₈ ^ 2 * (f₁₈ * i₁₈) * i₆ * i₉ := by ring
      _ = X * f₃ * f₁₈ ^ 2 * i₆ * i₉ := by rw [u18]; ring
  rw [hl, sub_mul, hr1, hr2] at h
  exact h

private lemma rescale_neg_one_ramanujanPhi_three_form :
    rescale (-1) (ramanujanPhi R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1) +
        X * expand 3 (NeZero.ne 3) (-(2 • (pentagonalSeries R *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1))) +
        X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
  have hc2 := cc_expand_pentagonal (R := R) 2 (NeZero.ne 2)
  have hc3 := cc_expand_pentagonal (R := R) 3 (NeZero.ne 3)
  have hc6 := cc_expand_pentagonal (R := R) 6 (NeZero.ne 6)
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) _
  have e9 : expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) _
  have e18 : expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 6 (NeZero.ne 6) _
  rw [rescale_neg_one_ramanujanPhi_eq_invOfUnit, map_zero, mul_zero, add_zero, sub_eq_add_neg]
  simp only [map_neg, map_nsmul, map_mul, map_pow, expand_invOfUnit _ hc2,
    expand_invOfUnit _ hc3, expand_invOfUnit _ hc6]
  rw [← e6, ← e9, ← e18]
  simp only [mul_assoc]
  rw [← mul_smul_comm 2 X, ← mul_neg]

/-- Residue-$0$ $3$-dissection component of $\varphi(-X)$. -/
theorem dissect_three_zero_rescale_neg_one_ramanujanPhi :
    dissect 3 0 (rescale (-1) (ramanujanPhi R)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 :=
  dissect_three_zero_of_eq (rescale_neg_one_ramanujanPhi_three_form R)

/-- Residue-$1$ $3$-dissection component of $\varphi(-X)$. -/
theorem dissect_three_one_rescale_neg_one_ramanujanPhi :
    dissect 3 1 (rescale (-1) (ramanujanPhi R)) =
      -(2 • (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1)) :=
  dissect_three_one_of_eq (rescale_neg_one_ramanujanPhi_three_form R)

/-- Residue-$2$ $3$-dissection component of $\varphi(-X)$ vanishes identically. -/
@[simp] theorem dissect_three_two_rescale_neg_one_ramanujanPhi :
    dissect 3 2 (rescale (-1) (ramanujanPhi R)) = 0 :=
  dissect_three_two_of_eq (rescale_neg_one_ramanujanPhi_three_form R)

/-- Denominator-free $3$-dissection of $\psi(X)$:
$\psi(X) E(X^3) E(X^9) E(X^{18}) = E(X^6) E(X^9)^3 + X E(X^3) E(X^{18})^3$. -/
theorem ramanujanPsi_three_dissect :
    ramanujanPsi R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
        X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hF : HasSum (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2)) (ramanujanPsi R) :=
    hasSum_ramanujanPsi
  have h0 : HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ ((3 * k + 1) * (3 * k + 1 + 1) / 2))
      (X * expand 9 (NeZero.ne 9) (ramanujanPsi R)) := by
    refine ((hasSum_expand hF 9 (NeZero.ne 9)).mul_left X).congr_fun fun k ↦ ?_
    rw [map_pow, expand_X, ← pow_mul, ← pow_succ']
    congr 1
    have h1 := two_mul_tri k
    have h2 := two_mul_tri (3 * k + 1)
    symm
    refine Nat.mul_left_cancel (by decide : 0 < 2) ?_
    calc 2 * (9 * (k * (k + 1) / 2) + 1)
        = 9 * (2 * (k * (k + 1) / 2)) + 2 := by ring
      _ = 9 * (k * (k + 1)) + 2 := by rw [h1]
      _ = (3 * k + 1) * (3 * k + 1 + 1) := by ring
      _ = 2 * ((3 * k + 1) * (3 * k + 1 + 1) / 2) := h2.symm
  set J : R⟦X⟧ := ∑' m : ℤ, jacobiTerm ((X : R⟦X⟧) ^ 6) (X ^ 3) m
  have hJ : HasSum (jacobiTerm ((X : R⟦X⟧) ^ 6) (X ^ 3)) J :=
    (summable_jacobiTerm (by simp) (by simp)).hasSum
  have h1 : HasSum (fun m : ℤ ↦
      (X : R⟦X⟧) ^ (let n := match m with | Int.ofNat k => 3 * k | Int.negSucc r => 3 * r + 2
        n * (n + 1) / 2)) J := by
    refine hJ.congr_fun fun m ↦ (jacobiTerm_six_three R m).symm
  have hsum : ramanujanPsi R = J + X * expand 9 (NeZero.ne 9) (ramanujanPsi R) := by
    have h01 : HasSum ((fun n : ℕ ↦ (X : R⟦X⟧) ^ (n * (n + 1) / 2)) ∘ natPlusIntEquivNat)
        (X * expand 9 (NeZero.ne 9) (ramanujanPsi R) + J) := by
      refine (hasSum_elim h0 h1).congr_fun fun x ↦ ?_
      rcases x with k | m
      · rfl
      · cases m <;> rfl
    have hcomb := (natPlusIntEquivNat.hasSum_iff.mp h01).unique hF
    nth_rw 1 [← hcomb]
    rw [add_comm]
  have hjtp := jacobi_triple_product (a := (X : R⟦X⟧) ^ 6) (b := X ^ 3) (by simp) (by simp)
  have hj_eq : J = expand 9 (NeZero.ne 9) (pentagonalSeries R) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) *
      (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) := by
    dsimp only [J]
    rw [← hjtp]
    have hab : (X : R⟦X⟧) ^ 6 * X ^ 3 = X ^ 9 := by ring
    rw [hab, expand_pentagonalSeries_eq_tprod]
    have hp0 : (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ 9) ^ (n + 1))) =
        ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (9 * (n + 1))) :=
      congrArg tprod (funext fun n ↦ by rw [← pow_mul])
    have hp1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 6 * ((X : R⟦X⟧) ^ 9) ^ n)) =
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6)) :=
      congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm 6])
    have hp2 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ 9) ^ n)) =
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3)) :=
      congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm 3])
    rw [hp0, hp1, hp2]
  have h9 := congrArg (expand 9 (NeZero.ne 9)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, ← expand_mul] at h9
  set f₃ := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f₉ := expand 9 (NeZero.ne 9) (pentagonalSeries R)
  set f₁₈ := expand 18 (NeZero.ne 18) (pentagonalSeries R)
  have hJmul : J * f₃ * f₁₈ = f₆ * f₉ ^ 2 := by
    calc J * f₃ * f₁₈
        = f₉ * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 3))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (9 * n + 6))) * f₃ * f₁₈) := by rw [hj_eq]; ring
      _ = f₉ * (f₆ * f₉) := by rw [tprod_one_add_mod_nine_pair]
      _ = f₆ * f₉ ^ 2 := by ring
  have hres := congrArg (· * (f₃ * f₉ * f₁₈)) hsum
  rw [add_mul] at hres
  have hr1 : J * (f₃ * f₉ * f₁₈) = f₆ * f₉ ^ 3 := by
    calc J * (f₃ * f₉ * f₁₈) = (J * f₃ * f₁₈) * f₉ := by ring
      _ = f₆ * f₉ ^ 2 * f₉ := by rw [hJmul]
      _ = f₆ * f₉ ^ 3 := by ring
  have hr2 : X * expand 9 (NeZero.ne 9) (ramanujanPsi R) * (f₃ * f₉ * f₁₈) =
      X * f₃ * f₁₈ ^ 3 := by
    calc X * expand 9 (NeZero.ne 9) (ramanujanPsi R) * (f₃ * f₉ * f₁₈)
        = X * f₃ * f₁₈ * (f₉ * expand 9 (NeZero.ne 9) (ramanujanPsi R)) := by ring
      _ = X * f₃ * f₁₈ * f₁₈ ^ 2 := by rw [h9]
      _ = X * f₃ * f₁₈ ^ 3 := by ring
  rw [hr1, hr2] at hres
  calc ramanujanPsi R * f₃ * f₉ * f₁₈ = ramanujanPsi R * (f₃ * f₉ * f₁₈) := by ring
    _ = f₆ * f₉ ^ 3 + X * f₃ * f₁₈ ^ 3 := hres

/-- Denominator-free $3$-dissection of $E(X^2)^2 / E(X)$:
$E(X^2)^2 E(X^3) E(X^9) E(X^{18}) = E(X) E(X^6) E(X^9)^3 + X E(X) E(X^3) E(X^{18})^3$. -/
theorem expand_two_sq_mul_expand_three_dissect :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 +
        X * pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 := by
  have h := congrArg (pentagonalSeries R * ·) (ramanujanPsi_three_dissect R)
  rw [mul_add] at h
  calc expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) *
        expand 18 (NeZero.ne 18) (pentagonalSeries R)
      = pentagonalSeries R * (ramanujanPsi R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) := by
          rw [← pentagonalSeries_mul_ramanujanPsi]; ring
    _ = _ := by rw [h]; ring

/-- Unit-inverse $3$-dissection of $\psi(X)$:
$\psi(X) = E(X^6) E(X^9)^2 E(X^3)^{-1} E(X^{18})^{-1} + X E(X^{18})^2 E(X^9)^{-1}$. -/
theorem ramanujanPsi_eq_invOfUnit_three_dissect :
    ramanujanPsi R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 *
          invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries R)) 1 +
        X * expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 9 (NeZero.ne 9) (pentagonalSeries R)) 1 := by
  have hc3 := cc_expand_pentagonal (R := R) 3 (NeZero.ne 3)
  have hc9 := cc_expand_pentagonal (R := R) 9 (NeZero.ne 9)
  have hc18 := cc_expand_pentagonal (R := R) 18 (NeZero.ne 18)
  set f₃ := expand 3 (NeZero.ne 3) (pentagonalSeries R)
  set f₆ := expand 6 (NeZero.ne 6) (pentagonalSeries R)
  set f₉ := expand 9 (NeZero.ne 9) (pentagonalSeries R)
  set f₁₈ := expand 18 (NeZero.ne 18) (pentagonalSeries R)
  set i₃ := invOfUnit f₃ 1
  set i₉ := invOfUnit f₉ 1
  set i₁₈ := invOfUnit f₁₈ 1
  have h := congrArg (· * (i₃ * i₉ * i₁₈)) (ramanujanPsi_three_dissect R)
  have u3 : f₃ * i₃ = 1 := mul_invOfUnit _ 1 hc3
  have u9 : f₉ * i₉ = 1 := mul_invOfUnit _ 1 hc9
  have u18 : f₁₈ * i₁₈ = 1 := mul_invOfUnit _ 1 hc18
  have hl : ramanujanPsi R * f₃ * f₉ * f₁₈ * (i₃ * i₉ * i₁₈) = ramanujanPsi R := by
    calc ramanujanPsi R * f₃ * f₉ * f₁₈ * (i₃ * i₉ * i₁₈)
        = ramanujanPsi R * (f₃ * i₃) * (f₉ * i₉) * (f₁₈ * i₁₈) := by ring
      _ = ramanujanPsi R := by rw [u3, u9, u18]; ring
  have hr1 : f₆ * f₉ ^ 3 * (i₃ * i₉ * i₁₈) = f₆ * f₉ ^ 2 * i₃ * i₁₈ := by
    calc f₆ * f₉ ^ 3 * (i₃ * i₉ * i₁₈)
        = f₆ * f₉ ^ 2 * (f₉ * i₉) * i₃ * i₁₈ := by ring
      _ = f₆ * f₉ ^ 2 * i₃ * i₁₈ := by rw [u9]; ring
  have hr2 : X * f₃ * f₁₈ ^ 3 * (i₃ * i₉ * i₁₈) = X * f₁₈ ^ 2 * i₉ := by
    calc X * f₃ * f₁₈ ^ 3 * (i₃ * i₉ * i₁₈)
        = X * (f₃ * i₃) * f₁₈ ^ 2 * (f₁₈ * i₁₈) * i₉ := by ring
      _ = X * f₁₈ ^ 2 * i₉ := by rw [u3, u18]; ring
  rw [hl, add_mul, hr1, hr2] at h
  exact h

private lemma ramanujanPsi_three_form :
    ramanujanPsi R =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          invOfUnit (pentagonalSeries R) 1 *
          invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1) +
        X * expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1) +
        X ^ 2 * expand 3 (NeZero.ne 3) 0 := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc3 := cc_expand_pentagonal (R := R) 3 (NeZero.ne 3)
  have hc6 := cc_expand_pentagonal (R := R) 6 (NeZero.ne 6)
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) _
  have e9 : expand 9 (NeZero.ne 9) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3) _
  have e18 : expand 18 (NeZero.ne 18) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 6 (NeZero.ne 6) _
  rw [ramanujanPsi_eq_invOfUnit_three_dissect, map_zero, mul_zero, add_zero]
  simp only [map_mul, map_pow, expand_invOfUnit _ hc1, expand_invOfUnit _ hc3,
    expand_invOfUnit _ hc6]
  rw [← e6, ← e9, ← e18]
  simp only [mul_assoc]

/-- Residue-$0$ $3$-dissection component of $\psi(X)$. -/
theorem dissect_three_zero_ramanujanPsi :
    dissect 3 0 (ramanujanPsi R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 :=
  dissect_three_zero_of_eq (ramanujanPsi_three_form R)

/-- Residue-$1$ $3$-dissection component of $\psi(X)$. -/
theorem dissect_three_one_ramanujanPsi :
    dissect 3 1 (ramanujanPsi R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 :=
  dissect_three_one_of_eq (ramanujanPsi_three_form R)

/-- Residue-$2$ $3$-dissection component of $\psi(X)$ vanishes identically. -/
@[simp] theorem dissect_three_two_ramanujanPsi :
    dissect 3 2 (ramanujanPsi R) = 0 :=
  dissect_three_two_of_eq (ramanujanPsi_three_form R)

/-- Cleared-product residue-$0$ $3$-dissection component of $\varphi(-X)$. -/
theorem dissect_three_zero_rescale_neg_one_ramanujanPhi_mul :
    dissect 3 0 (rescale (-1) (ramanujanPhi R)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
  rw [dissect_three_zero_rescale_neg_one_ramanujanPhi, mul_assoc,
    invOfUnit_mul _ 1 (cc_expand_pentagonal (R := R) 6 (NeZero.ne 6)), mul_one]

/-- Cleared-product residue-$1$ $3$-dissection component of $\varphi(-X)$. -/
theorem dissect_three_one_rescale_neg_one_ramanujanPhi_mul :
    dissect 3 1 (rescale (-1) (ramanujanPhi R)) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      -(2 • (pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2)) := by
  have hc2 := cc_expand_pentagonal (R := R) 2 (NeZero.ne 2)
  have hc3 := cc_expand_pentagonal (R := R) 3 (NeZero.ne 3)
  rw [dissect_three_one_rescale_neg_one_ramanujanPhi, neg_mul, neg_mul, smul_mul_assoc,
    smul_mul_assoc]
  congr 2
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁
  calc f₁ * f₆ ^ 2 * invOfUnit f₂ 1 * invOfUnit f₃ 1 * f₂ * f₃
      = f₁ * f₆ ^ 2 * (invOfUnit f₂ 1 * f₂) * (invOfUnit f₃ 1 * f₃) := by ring
    _ = f₁ * f₆ ^ 2 := by rw [invOfUnit_mul _ 1 hc2, invOfUnit_mul _ 1 hc3]; ring

/-- Cleared-product residue-$0$ $3$-dissection component of $\psi(X)$. -/
theorem dissect_three_zero_ramanujanPsi_mul :
    dissect 3 0 (ramanujanPsi R) * pentagonalSeries R *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc6 := cc_expand_pentagonal (R := R) 6 (NeZero.ne 6)
  rw [dissect_three_zero_ramanujanPsi]
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁
  calc f₂ * f₃ ^ 2 * invOfUnit f₁ 1 * invOfUnit f₆ 1 * f₁ * f₆
      = f₂ * f₃ ^ 2 * (invOfUnit f₁ 1 * f₁) * (invOfUnit f₆ 1 * f₆) := by ring
    _ = f₂ * f₃ ^ 2 := by rw [invOfUnit_mul _ 1 hc1, invOfUnit_mul _ 1 hc6]; ring

/-- Cleared-product residue-$1$ $3$-dissection component of $\psi(X)$. -/
theorem dissect_three_one_ramanujanPsi_mul :
    dissect 3 1 (ramanujanPsi R) * expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  rw [dissect_three_one_ramanujanPsi, mul_assoc,
    invOfUnit_mul _ 1 (cc_expand_pentagonal (R := R) 3 (NeZero.ne 3)), mul_one]

end ThreeDissectionsPhiPsi

end PowerSeries
