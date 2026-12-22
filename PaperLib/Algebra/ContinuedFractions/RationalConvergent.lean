/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Rational Continued-Fraction Convergents and Modular Rescaling

This module develops continued-fraction convergent results for unreduced integer fractions,
rational-to-real convergent casting, and modular residue rescaling via continued fractions,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Legendre's theorem for unreduced fractions**: any integer fraction `p / q` (`q > 0`, not
   necessarily coprime) satisfying `|(p : ℝ) / q - x| < 1 / (2 * q ^ 2)` is a regular
   continued-fraction convergent of `x`.
2. **Rational and real continued-fraction convergents**: the convergents of `GenContFract.of q`
   over `ℚ` agree with those of `GenContFract.of (q : ℝ)` and `(q : ℝ).convergent`.
3. **Modular convergent characterization and gcd rescaling**: dividing `v` by
   `d = gcd(v, 1 + (a * v) / M)` preserves and sharpens lower bounds on `(a * v) % M`, yielding a
   complete equivalence between small multipliers `0 < v < B` with `(t * v) % M ≥ M - B` and
   reduced convergent denominators of `t / M`.

## Main results

* `Real.exists_convergent_eq_div_of_abs_sub_lt`, `Real.exists_convs_eq_div_of_abs_sub_lt`:
  Legendre's criterion for unreduced integer fractions.
* `GenContFract.cast_convs_of_rat`, `GenContFract.convs_of_rat_eq_convergent`:
  compatibility between rational and real continued-fraction convergents.
* `GenContFract.exists_convs_of_emod_ge`, `GenContFract.exists_convs_real_floor_of_emod_ge`,
  `GenContFract.exists_convs_of_emod_two_pow_ge`,
  `GenContFract.exists_convs_real_floor_of_emod_two_pow_ge`:
  modular residue lower bounds imply continued-fraction convergents.
* `Int.mul_ediv_gcd_emod`, `Int.sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge`,
  `Int.sub_le_mul_ediv_gcd_emod_of_ge`, `Int.mul_ediv_gcd_emod_two_pow`,
  `Int.sub_ediv_gcd_le_mul_ediv_gcd_emod`, `Int.two_pow_sub_le_mul_ediv_gcd_emod`:
  modular rescaling identities and lower bounds under gcd reduction.
* `GenContFract.exists_pos_lt_emod_ge_iff`, `GenContFract.exists_pos_lt_emod_ge_iff_convs_den`,
  `GenContFract.exists_pos_lt_two_pow_emod_ge_iff`,
  `GenContFract.exists_pos_lt_two_pow_emod_ge_iff_convs_den`,
  `GenContFract.exists_pos_lt_two_pow_emod_ge_witness`:
  convergent-denominator characterizations and nontrivial rescaling witness.

## References

* A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, 1963.
* C. D. Olds, *Continued Fractions*, Mathematical Association of America, 1963,
  `ISBN 978-0-88385-926-1`, `doi:10.5948/upo9780883859261`.
* P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics 32 (1980),
  125–161, `doi:10.1016/0012-365x(80)90050-3`.
* Noble Mushtak, Daniel Lemire, *Fast Number Parsing Without Fallback*, arXiv:2212.06644 (2022)
  (source licensed under CC BY 4.0).

## Tags

continued fractions, convergents, Legendre's theorem, modular arithmetic
-/

public section

namespace Real

/-- If `p / q` with `q > 0` satisfies `|p / q - x| < 1 / (2 * q ^ 2)`, then `(p : ℚ) / q` equals
`x.convergent n` for some `n : ℕ`. Here `p` and `q` need not be coprime. -/
theorem exists_convergent_eq_div_of_abs_sub_lt {p q : ℤ} (hq : 0 < q) {x : ℝ}
    (h : |(p : ℝ) / q - x| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ n : ℕ, x.convergent n = (p : ℚ) / q := by
  set r : ℚ := (p : ℚ) / q
  have hden_dvd : (r.den : ℤ) ∣ q := by
    simpa [r, Rat.intCast_div_eq_divInt] using Rat.den_dvd p q
  have hden_le : (r.den : ℝ) ≤ q := by exact_mod_cast Int.le_of_dvd hq hden_dvd
  have hr : |x - r| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [abs_sub_comm]
    have hcast : (r : ℝ) = (p : ℝ) / q := by simp [r]
    rw [hcast]
    refine h.trans_le ?_
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨n, hn⟩ := exists_rat_eq_convergent hr
  exact ⟨n, hn.symm⟩

/-- If `p / q` with `q > 0` satisfies `|p / q - x| < 1 / (2 * q ^ 2)`, then `p / q` equals
`(GenContFract.of x).convs n` for some `n : ℕ`. Here `p` and `q` need not be coprime. -/
theorem exists_convs_eq_div_of_abs_sub_lt {p q : ℤ} (hq : 0 < q) {x : ℝ}
    (h : |(p : ℝ) / q - x| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ n : ℕ, (GenContFract.of x).convs n = (p : ℝ) / q := by
  obtain ⟨n, hn⟩ := exists_convergent_eq_div_of_abs_sub_lt hq h
  refine ⟨n, ?_⟩
  rw [Real.convs_eq_convergent, hn]
  simp

end Real

namespace GenContFract

private theorem contsAux_of_rat_map (q : ℚ) (n : ℕ) :
    ((GenContFract.of q).contsAux n).map (Rat.cast : ℚ → ℝ) =
      (GenContFract.of (q : ℝ)).contsAux n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [zeroth_contAux_eq_one_zero, Pair.map]
    | 1 => simp [first_contAux_eq_h_one, of_h_eq_floor, Pair.map]
    | n + 2 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hcoe := GenContFract.coe_of_rat_eq (K := ℝ) (v := (q : ℝ)) (q := q) rfl
      have hs : (((GenContFract.of q).s.get? n).map (Pair.map (Rat.cast : ℚ → ℝ)) :
          Option (Pair ℝ)) = (GenContFract.of (q : ℝ)).s.get? n := by
        rw [← hcoe]
        simp [Stream'.Seq.map_get?]
      cases hsq : (GenContFract.of q).s.get? n with
      | none =>
        rw [hsq, Option.map_none] at hs
        rw [contsAux, hsq, contsAux, ← hs, h1]
      | some gp =>
        rw [hsq, Option.map_some] at hs
        have hrec_q := contsAux_recurrence hsq rfl rfl
        have hrec_r := contsAux_recurrence hs.symm rfl rfl
        rw [hrec_q, hrec_r, ← h0, ← h1]
        cases (GenContFract.of q).contsAux n with
        | mk a₀ b₀ =>
          cases (GenContFract.of q).contsAux (n + 1) with
          | mk a₁ b₁ =>
            simp [Pair.map]

private theorem dens_of_rat_cast (q : ℚ) (n : ℕ) :
    (((GenContFract.of q).dens n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).dens n := by
  have h := congrArg Pair.b (contsAux_of_rat_map q (n + 1))
  simpa [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, Pair.map] using h

/-- The `n`-th convergent of `GenContFract.of q` over `ℚ` casts to the `n`-th convergent of
`GenContFract.of (q : ℝ)` over `ℝ`. -/
theorem cast_convs_of_rat (q : ℚ) (n : ℕ) :
    (((GenContFract.of q).convs n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).convs n := by
  have h := contsAux_of_rat_map q (n + 1)
  have ha : (((GenContFract.of q).nums n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).nums n := by
    simpa [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, Pair.map] using congrArg Pair.a h
  have hb : (((GenContFract.of q).dens n : ℚ) : ℝ) = (GenContFract.of (q : ℝ)).dens n :=
    dens_of_rat_cast q n
  rw [conv_eq_num_div_den, Rat.cast_div, ha, hb, ← conv_eq_num_div_den]

/-- The `n`-th convergent of `GenContFract.of q` over `ℚ` equals `(q : ℝ).convergent n`. -/
theorem convs_of_rat_eq_convergent (q : ℚ) (n : ℕ) :
    (GenContFract.of q).convs n = (q : ℝ).convergent n := by
  refine Rat.cast_injective (α := ℝ) ?_
  rw [cast_convs_of_rat, Real.convs_eq_convergent]

private theorem int_ediv_eq_floor_real (a b : ℤ) (hb : 0 < b) :
    (⌊(a : ℝ) / b⌋ : ℤ) = a / b := by
  have hbR : (0 : ℝ) < b := Int.cast_pos.mpr hb
  rw [Int.floor_eq_iff]
  have hdivR : (a : ℝ) = (b : ℝ) * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a b).symm
  have hmod0 : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hb.ne'
  have hmod1 : ((a % b : ℤ) : ℝ) < (b : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos a hb
  constructor
  · rw [le_div_iff₀ hbR, hdivR]
    linarith
  · rw [div_lt_iff₀ hbR, hdivR]
    linarith

/-- General modular convergent theorem: if `0 < v ≤ B`, `2 * v * B < M`, and
`(t * v) % M ≥ M - B`, then `(1 + (t * v) / M) / v` is a rational continued-fraction convergent
of `(t : ℚ) / M`. -/
theorem exists_convs_of_emod_ge {t v M B : ℤ}
    (hv_pos : 0 < v) (hB : v ≤ B) (hM : 2 * v * B < M)
    (hmod : (t * v) % M ≥ M - B) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℚ) / M)).convs k =
        ((1 + (t * v) / M : ℤ) : ℚ) / v := by
  have hM_pos : 0 < M := by nlinarith [hv_pos.trans_le hB]
  set n : ℤ := 1 + (t * v) / M
  set r : ℤ := (t * v) % M
  set x : ℤ := M - r
  have hr_lt : r < M := Int.emod_lt_of_pos (t * v) hM_pos
  have hx_le : x ≤ B := by omega
  have hident : t * v + x = M * n := by
    have hdiv := Int.mul_ediv_add_emod (t * v) M
    linarith [hdiv]
  have hvR : (0 : ℝ) < v := Int.cast_pos.mpr hv_pos
  have hMR : (0 : ℝ) < M := Int.cast_pos.mpr hM_pos
  have hxR_pos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hdiff : |((n : ℝ) / v) - ((t : ℝ) / M)| < 1 / (2 * (v : ℝ) ^ 2) := by
    have heq : (n : ℝ) / v - (t : ℝ) / M = (x : ℝ) / ((v : ℝ) * M) := by
      have hidentR : (t : ℝ) * v + x = M * n := by exact_mod_cast hident
      field_simp [hvR.ne', hMR.ne']
      linarith
    rw [heq, abs_of_pos (div_pos hxR_pos (mul_pos hvR hMR))]
    have hlt_num : (x : ℝ) * (2 * v) < M := by
      have hxR : (x : ℝ) ≤ B := by exact_mod_cast hx_le
      have hMR_gt : 2 * (v : ℝ) * B < M := by exact_mod_cast hM
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_div_of_abs_sub_lt hv_pos hdiff
  refine ⟨k, Rat.cast_injective (α := ℝ) ?_⟩
  rw [cast_convs_of_rat]
  simpa using hk

/-- Real-valued floor variant of `GenContFract.exists_convs_of_emod_ge`: if `0 < v ≤ B`,
`2 * v * B < M`, and `(t * v) % M ≥ M - B`, then `(1 + ⌊(t * v : ℝ) / M⌋) / v` is a convergent of
`GenContFract.of ((t : ℝ) / M)`. -/
theorem exists_convs_real_floor_of_emod_ge {t v M B : ℤ}
    (hv_pos : 0 < v) (hB : v ≤ B) (hM : 2 * v * B < M)
    (hmod : (t * v) % M ≥ M - B) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℝ) / M)).convs k =
        ((1 + ⌊(t * v : ℝ) / M⌋ : ℤ) : ℝ) / v := by
  have hM_pos : 0 < M := by nlinarith [hv_pos.trans_le hB]
  obtain ⟨k, hk⟩ := exists_convs_of_emod_ge hv_pos hB hM hmod
  refine ⟨k, ?_⟩
  have hfl : ⌊(t * v : ℝ) / M⌋ = (t * v) / M := by
    have h := int_ediv_eq_floor_real (t * v) M hM_pos
    exact_mod_cast h
  rw [hfl]
  have hkR := congrArg (Rat.cast : ℚ → ℝ) hk
  rw [cast_convs_of_rat] at hkR
  simpa using hkR

/-- If `0 < v < 2 ^ 64` and `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`, then
`(1 + (t * v) / 2 ^ 137) / v` is a rational continued-fraction convergent of `t / 2 ^ 137`. -/
theorem exists_convs_of_emod_two_pow_ge {t v : ℤ}
    (hv_pos : 0 < v) (hv_lt : v < 2 ^ 64)
    (hmod : (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k =
        ((1 + (t * v) / 2 ^ 137 : ℤ) : ℚ) / v :=
  exists_convs_of_emod_ge (M := 2 ^ 137) (B := 2 ^ 64) hv_pos (by linarith) (by linarith) hmod

/-- Real-valued floor variant of `GenContFract.exists_convs_of_emod_two_pow_ge`:
if `0 < v < 2 ^ 64` and `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`, then
`(1 + ⌊(t * v : ℝ) / 2 ^ 137⌋) / v` is a convergent of `GenContFract.of ((t : ℝ) / 2 ^ 137)`. -/
theorem exists_convs_real_floor_of_emod_two_pow_ge {t v : ℤ}
    (hv_pos : 0 < v) (hv_lt : v < 2 ^ 64)
    (hmod : (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    ∃ k : ℕ,
      (GenContFract.of ((t : ℝ) / 2 ^ 137)).convs k =
        ((1 + ⌊(t * v : ℝ) / 2 ^ 137⌋ : ℤ) : ℝ) / v := by
  have hpow : (((2 ^ 137 : ℤ) : ℝ)) = (2 : ℝ) ^ 137 := by norm_num
  rw [← hpow]
  exact exists_convs_real_floor_of_emod_ge (M := 2 ^ 137) (B := 2 ^ 64)
    hv_pos (by linarith) (by linarith) hmod

end GenContFract

namespace Int

private theorem gcd_one_add_ediv_pos (M a v : ℤ) :
    0 < (Int.gcd v (1 + (a * v) / M) : ℤ) := by
  refine Int.natCast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ ?_)
  rw [Int.gcd_eq_zero_iff] at h
  have hv0 : v = 0 := h.1
  have hn0 : 1 + (a * v) / M = 0 := h.2
  rw [hv0, mul_zero, Int.zero_ediv, add_zero] at hn0
  omega

private theorem gcd_one_add_ediv_dvd_emod_sub (M a v : ℤ) :
    (Int.gcd v (1 + (a * v) / M) : ℤ) ∣ (a * v) % M - M := by
  have hm_eq : (a * v) % M - M = a * v - M * (1 + (a * v) / M) := by
    linarith [Int.mul_ediv_add_emod (a * v) M]
  rw [hm_eq]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left v _))
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right v _))

/-- General modular rescaling identity modulo `M > 0`: dividing `v` by
`d = gcd(v, 1 + (a * v) / M)` satisfies
`(a * (v / d)) % M = M + ((a * v) % M - M) / d`. -/
theorem mul_ediv_gcd_emod {M : ℤ} (hM : 0 < M) (a v : ℤ) :
    (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M =
      M + ((a * v) % M - M) / (Int.gcd v (1 + (a * v) / M) : ℤ) := by
  set n : ℤ := 1 + (a * v) / M
  set d : ℤ := (Int.gcd v n : ℤ)
  have hd_pos : 0 < d := gcd_one_add_ediv_pos M a v
  have hdv : d ∣ v := Int.gcd_dvd_left v n
  have hdn : d ∣ n := Int.gcd_dvd_right v n
  set m : ℤ := (a * v) % M - M
  have hdiv : a * v = M * n + m := by
    linarith [Int.mul_ediv_add_emod (a * v) M]
  have hdm : d ∣ m := gcd_one_add_ediv_dvd_emod_sub M a v
  have hdiv_d : a * (v / d) = M * (n / d) + m / d := by
    refine Int.eq_of_mul_eq_mul_left hd_pos.ne' ?_
    calc
      d * (a * (v / d)) = a * (d * (v / d)) := by ring
      _ = a * v := by rw [Int.mul_ediv_cancel' hdv]
      _ = M * n + m := hdiv
      _ = M * (d * (n / d)) + d * (m / d) := by
        rw [Int.mul_ediv_cancel' hdn, Int.mul_ediv_cancel' hdm]
      _ = d * (M * (n / d) + m / d) := by ring
  have hm_ge : -M ≤ m := by
    have h0 := Int.emod_nonneg (a * v) hM.ne'
    linarith
  have hm_neg : m < 0 := by
    have h1 := Int.emod_lt_of_pos (a * v) hM
    linarith
  have hm_eq_d : m = d * (m / d) := (Int.mul_ediv_cancel' hdm).symm
  have hmd_neg : m / d < 0 := by nlinarith
  have hmd_ge : -M ≤ m / d := by nlinarith
  have hrem : a * (v / d) = M * (n / d - 1) + (M + m / d) := by
    rw [hdiv_d]
    ring
  rw [hrem, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Quantitative modular rescaling lower bound modulo `M > 0`: if `(a * v) % M ≥ M - B`, then
`(a * (v / d)) % M ≥ M - B / d` where `d = gcd(v, 1 + (a * v) / M)`. -/
theorem sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge {M B : ℤ} (hM : 0 < M) {a v : ℤ}
    (hmod : (a * v) % M ≥ M - B) :
    M - B / (Int.gcd v (1 + (a * v) / M) : ℤ) ≤
      (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M := by
  set d : ℤ := (Int.gcd v (1 + (a * v) / M) : ℤ)
  set m : ℤ := (a * v) % M - M
  have hd_pos : 0 < d := gcd_one_add_ediv_pos M a v
  have hm_eq_d : d * (m / d) = m :=
    Int.mul_ediv_cancel' (gcd_one_add_ediv_dvd_emod_sub M a v)
  have hk_le : -(m / d) ≤ B / d := Int.le_ediv_of_mul_le hd_pos (by linarith)
  rw [mul_ediv_gcd_emod hM]
  linarith

/-- Threshold preservation under gcd rescaling modulo `M > 0`: if `(a * v) % M ≥ M - B` with
`0 ≤ B`, then `(a * (v / d)) % M ≥ M - B` where `d = gcd(v, 1 + (a * v) / M)`. -/
theorem sub_le_mul_ediv_gcd_emod_of_ge {M B : ℤ} (hM : 0 < M) (hB : 0 ≤ B) {a v : ℤ}
    (hmod : (a * v) % M ≥ M - B) :
    M - B ≤ (a * (v / (Int.gcd v (1 + (a * v) / M) : ℤ))) % M := by
  have hed : B / (Int.gcd v (1 + (a * v) / M) : ℤ) ≤ B := Int.ediv_le_self _ hB
  linarith [sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge hM hmod]

/-- Rescaling identity modulo `2 ^ 137`: dividing `v` by `d = gcd(v, 1 + (a * v) / 2 ^ 137)`
satisfies `(a * (v / d)) % 2 ^ 137 = 2 ^ 137 + ((a * v) % 2 ^ 137 - 2 ^ 137) / d`. -/
theorem mul_ediv_gcd_emod_two_pow (a v : ℤ) :
    (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 =
      2 ^ 137 + ((a * v) % 2 ^ 137 - 2 ^ 137) /
        (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ) :=
  mul_ediv_gcd_emod (M := 2 ^ 137) (by positivity) a v

/-- Quantitative rescaling lower bound modulo `2 ^ 137`: if `(a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`,
then `(a * (v / d)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 / d` where
`d = gcd(v, 1 + (a * v) / 2 ^ 137)`. -/
theorem sub_ediv_gcd_le_mul_ediv_gcd_emod {a v : ℤ}
    (hmod : (a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    2 ^ 137 - 2 ^ 64 / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ) ≤
      (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 :=
  sub_ediv_gcd_le_mul_ediv_gcd_emod_of_ge (M := 2 ^ 137) (B := 2 ^ 64) (by positivity) hmod

/-- Rescaling preserves the threshold `2 ^ 137 - 2 ^ 64`: if `(a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`,
then `(a * (v / d)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` where `d = gcd(v, 1 + (a * v) / 2 ^ 137)`. -/
theorem two_pow_sub_le_mul_ediv_gcd_emod {a v : ℤ}
    (hmod : (a * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) :
    2 ^ 137 - 2 ^ 64 ≤
      (a * (v / (Int.gcd v (1 + (a * v) / 2 ^ 137) : ℤ))) % 2 ^ 137 :=
  sub_le_mul_ediv_gcd_emod_of_ge (M := 2 ^ 137) (B := 2 ^ 64) (by positivity) (by positivity) hmod

end Int

namespace GenContFract

/-- General equivalence between the existence of `0 < v < B` with `(t * v) % M ≥ M - B` and a
simplified continued-fraction convergent `p' / q'` of `(t : ℚ) / M` with `0 < q' < B` and
`(t * q') % M ≥ M - B`, whenever `2 * v * B < M` holds for all `0 < v < B`. -/
theorem exists_pos_lt_emod_ge_iff (t : ℤ) {B M : ℤ} (hM : 0 < M) (hB : 0 ≤ B)
    (hBM : ∀ v : ℤ, 0 < v → v < B → 2 * v * B < M) :
    (∃ v : ℤ, 0 < v ∧ v < B ∧ (t * v) % M ≥ M - B) ↔
      ∃ p' q' : ℤ,
        (∃ k : ℕ, (GenContFract.of ((t : ℚ) / M)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < B ∧ (t * q') % M ≥ M - B := by
  constructor
  · rintro ⟨v, hv_pos, hv_lt, hmod⟩
    obtain ⟨k, hk⟩ := exists_convs_of_emod_ge hv_pos hv_lt.le (hBM v hv_pos hv_lt) hmod
    set n : ℤ := 1 + (t * v) / M
    set dNat : ℕ := Int.gcd v n
    set d : ℤ := (dNat : ℤ)
    have hd_pos : 0 < d := Int.gcd_one_add_ediv_pos M t v
    have hdv : d ∣ v := Int.gcd_dvd_left v n
    have hdn : d ∣ n := Int.gcd_dvd_right v n
    set p' : ℤ := n / d
    set q' : ℤ := v / d
    have hv_eq : d * q' = v := Int.mul_ediv_cancel' hdv
    have hq'_pos : 0 < q' := by nlinarith
    have hq'_lt : q' < B := (show q' ≤ v by nlinarith).trans_lt hv_lt
    have hgcd : Int.gcd p' q' = 1 := by
      rw [Int.gcd_comm]
      have hdNat_pos : 0 < Int.gcd v n := Int.natCast_pos.mp hd_pos
      have hp' : p' = n / Int.gcd v n := rfl
      have hq' : q' = v / Int.gcd v n := rfl
      rw [hq', hp']
      exact Int.gcd_ediv_gcd_ediv_gcd hdNat_pos
    have hconv : (GenContFract.of ((t : ℚ) / M)).convs k = (p' : ℚ) / q' := by
      rw [hk]
      have hn_eq : (n : ℚ) = (d : ℚ) * p' := by
        exact_mod_cast (Int.mul_ediv_cancel' hdn).symm
      have hv_eqQ : (v : ℚ) = (d : ℚ) * q' := by
        exact_mod_cast hv_eq.symm
      have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_pos.ne'
      rw [hn_eq, hv_eqQ, mul_div_mul_left _ _ hdQ]
    exact ⟨p', q', ⟨k, hconv⟩, hgcd, hq'_pos, hq'_lt,
      Int.sub_le_mul_ediv_gcd_emod_of_ge hM hB hmod⟩
  · rintro ⟨_, q', _, _, hq'_pos, hq'_lt, hmod⟩
    exact ⟨q', hq'_pos, hq'_lt, hmod⟩

/-- General convergent-denominator characterization: there exists `0 < v < B` with
`(t * v) % M ≥ M - B` if and only if some convergent of `GenContFract.of ((t : ℚ) / M)` has
reduced denominator `q' < B` satisfying `(t * q') % M ≥ M - B`, whenever `2 * v * B < M` for all
`0 < v < B`. -/
theorem exists_pos_lt_emod_ge_iff_convs_den (t : ℤ) {B M : ℤ} (hM : 0 < M) (hB : 0 ≤ B)
    (hBM : ∀ v : ℤ, 0 < v → v < B → 2 * v * B < M) :
    (∃ v : ℤ, 0 < v ∧ v < B ∧ (t * v) % M ≥ M - B) ↔
      ∃ k : ℕ,
        (((GenContFract.of ((t : ℚ) / M)).convs k).den : ℤ) < B ∧
        (t * ((GenContFract.of ((t : ℚ) / M)).convs k).den) % M ≥ M - B := by
  rw [exists_pos_lt_emod_ge_iff t hM hB hBM]
  constructor
  · rintro ⟨p', q', ⟨k, hk⟩, hgcd, hq'_pos, hq'_lt, hmod⟩
    have hcop : Nat.Coprime p'.natAbs q'.natAbs := hgcd
    have hden_cast : (((GenContFract.of ((t : ℚ) / M)).convs k).den : ℤ) = q' := by
      rw [hk]
      exact Rat.den_div_eq_of_coprime hq'_pos hcop
    refine ⟨k, ?_, ?_⟩
    · exact_mod_cast hden_cast ▸ hq'_lt
    · simpa [hden_cast] using hmod
  · rintro ⟨k, hden_lt, hmod⟩
    set r : ℚ := (GenContFract.of ((t : ℚ) / M)).convs k
    refine ⟨r.num, r.den, ⟨k, ?_⟩, ?_, Nat.cast_pos.mpr r.pos, ?_, hmod⟩
    · simp [r, Rat.num_div_den]
    · exact r.reduced
    · exact_mod_cast hden_lt

/-- There exists `0 < v < 2 ^ 64` with `(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` if and only if
there is a simplified continued-fraction convergent `p' / q'` of `(t : ℚ) / 2 ^ 137` with
`0 < q' < 2 ^ 64` and `(t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem exists_pos_lt_two_pow_emod_ge_iff (t : ℤ) :
    (∃ v : ℤ, 0 < v ∧ v < 2 ^ 64 ∧ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) ↔
      ∃ p' q' : ℤ,
        (∃ k : ℕ, (GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < 2 ^ 64 ∧ (t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 :=
  exists_pos_lt_emod_ge_iff t (B := 2 ^ 64) (M := 2 ^ 137)
    (by positivity) (by positivity) (fun _ _ hv ↦ by linarith)

/-- Convergent-denominator characterization: there exists `0 < v < 2 ^ 64` with
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` if and only if some convergent of
`GenContFract.of ((t : ℚ) / 2 ^ 137)` has reduced denominator `q' < 2 ^ 64` satisfying
`(t * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64`. -/
theorem exists_pos_lt_two_pow_emod_ge_iff_convs_den (t : ℤ) :
    (∃ v : ℤ, 0 < v ∧ v < 2 ^ 64 ∧ (t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64) ↔
      ∃ k : ℕ,
        ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den < 2 ^ 64 ∧
        (t * ((GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k).den) % 2 ^ 137 ≥
          2 ^ 137 - 2 ^ 64 := by
  have h := exists_pos_lt_emod_ge_iff_convs_den t (B := 2 ^ 64) (M := 2 ^ 137)
    (by positivity) (by positivity) (fun _ _ hv ↦ by linarith)
  have hcastQ : (((2 ^ 137 : ℤ) : ℚ)) = (2 : ℚ) ^ 137 := by norm_num
  have hcastB (m : ℕ) : ((m : ℤ) < (2 ^ 64 : ℤ)) ↔ m < 2 ^ 64 := by
    have h64 : ((2 ^ 64 : ℤ)) = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    rw [h64, Int.ofNat_lt]
  simpa only [hcastQ, hcastB] using h

/-- Non-vacuity and nontrivial gcd rescaling witness for `exists_pos_lt_two_pow_emod_ge_iff`:
at `t = (2 ^ 130 : ℤ) / 5` and `v = 5 * 2 ^ 61`, we have `0 < v < 2 ^ 64`,
`(t * v) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64` with nontrivial common factor
`gcd(v, 1 + (t * v) / 2 ^ 137) = 2 ^ 54`, and a simplified convergent of `t / 2 ^ 137` with
denominator `< 2 ^ 64` realizing the residue bound. -/
theorem exists_pos_lt_two_pow_emod_ge_witness :
    (0 : ℤ) < 5 * 2 ^ 61 ∧ (5 * 2 ^ 61 : ℤ) < 2 ^ 64 ∧
      (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 ∧
      Int.gcd (5 * 2 ^ 61) (1 + (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) / 2 ^ 137) = 2 ^ 54 ∧
      ∃ k : ℕ,
        (((GenContFract.of ((((2 ^ 130 : ℤ) / 5 : ℤ) : ℚ) / 2 ^ 137)).convs k).den : ℤ) <
          2 ^ 64 ∧
        (((2 ^ 130 : ℤ) / 5) *
          ((GenContFract.of ((((2 ^ 130 : ℤ) / 5 : ℤ) : ℚ) / 2 ^ 137)).convs k).den) %
            2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
  have htv : ((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61) = 2 ^ 191 - 2 ^ 63 := by norm_num
  have hmod : (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 = 2 ^ 137 - 2 ^ 63 := by
    rw [htv]
    norm_num
  have hdiv : (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) / 2 ^ 137 = 2 ^ 54 - 1 := by
    rw [htv]
    norm_num
  have hge : (((2 ^ 130 : ℤ) / 5) * (5 * 2 ^ 61)) % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
    rw [hmod]
    norm_num
  refine ⟨by norm_num, by norm_num, hge, ?_, ?_⟩
  · rw [hdiv]
    norm_num
  · obtain ⟨k, hk_den, hk_mod⟩ :=
      (exists_pos_lt_two_pow_emod_ge_iff_convs_den ((2 ^ 130 : ℤ) / 5)).mp
        ⟨5 * 2 ^ 61, by norm_num, by norm_num, hge⟩
    exact ⟨k, by exact_mod_cast hk_den, hk_mod⟩

end GenContFract
