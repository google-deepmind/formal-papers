module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Power Constraints and Second-Order Cone Representations

Reusable optimization infrastructure for representing rational power inequalities `z ^ a ≤ w ^ b`
and `1 ≤ w ^ b * z ^ a` on nonnegative real variables via logarithmic-size systems of
three-dimensional hyperbolic (rotated second-order cone) inequalities `x ^ 2 ≤ u * v`.

## Main declarations

- **Hyperbolic inequalities and SOC equivalence**: `PaperLib.Optimization.IsHyperbolic`,
  `PaperLib.Optimization.isHyperbolic_def`, `PaperLib.Optimization.isHyperbolic_iff`,
  `PaperLib.Optimization.isHyperbolic_iff_mem_rotatedSecondOrderCone`,
  `PaperLib.Optimization.isHyperbolic_iff_mem_secondOrderCone`.
- **Integer-exponent equivalence for rational $\alpha$-fairness powers**:
  `PaperLib.Optimization.le_rpow_iff_pow_le_pow`,
  `PaperLib.Optimization.rpow_le_iff_one_le_mul_pow`,
  `PaperLib.Optimization.not_pow_le_pow_of_super_unit_alpha`.
- **Recursive logarithmic-size hyperbolic SOC representations**:
  `PaperLib.Optimization.HyperbolicPowerRep`, `PaperLib.Optimization.hyperbolicPowerRepCount`,
  `PaperLib.Optimization.hyperbolicPowerRep_iff`,
  `PaperLib.Optimization.hyperbolicPowerRepCount_zero_right_le`,
  `PaperLib.Optimization.hyperbolicPowerRepCount_zero_left_le`,
  `PaperLib.Optimization.hyperbolicPowerRepCount_le`,
  `PaperLib.Optimization.hyperbolicPowerRepCount_le_two_mul_sub_one`,
  `PaperLib.Optimization.pow_le_pow_iff_hyperbolicPowerRep`,
  `PaperLib.Optimization.one_le_mul_pow_iff_hyperbolicPowerRep`.
- **Private concrete witnesses**: positive and negative witnesses for `α = 1 / 2`, `α = 1 / 3`,
  and `α = 2`.

## References

* Víctor Blanco, Ricardo Gázquez, *Fairness in Maximal Covering Location Problems*,
  arXiv:2204.06446 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

/-! ### Hyperbolic cone inequalities and SOC equivalence -/

section HyperbolicCone

/-- A triple `(u, v, x)` of real numbers satisfies the hyperbolic cone inequality if `0 ≤ u`,
`0 ≤ v`, and `x ^ 2 ≤ u * v`. -/
@[expose] def IsHyperbolic (u v x : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ x ^ 2 ≤ u * v

/-- Definitional equality for `PaperLib.Optimization.IsHyperbolic`. -/
lemma isHyperbolic_def (u v x : ℝ) :
    IsHyperbolic u v x = (0 ≤ u ∧ 0 ≤ v ∧ x ^ 2 ≤ u * v) := rfl

/-- Characterization of `PaperLib.Optimization.IsHyperbolic`. -/
@[grind =] lemma isHyperbolic_iff (u v x : ℝ) :
    IsHyperbolic u v x ↔ 0 ≤ u ∧ 0 ≤ v ∧ x ^ 2 ≤ u * v := Iff.rfl

/-- Symmetry of the hyperbolic inequality in the two nonnegative coordinates `u` and `v`. -/
theorem IsHyperbolic.symm {u v x : ℝ} (h : IsHyperbolic u v x) : IsHyperbolic v u x := by
  rcases h with ⟨hu, hv, hsq⟩
  exact ⟨hv, hu, by linarith⟩

/-- Negating the middle variable `x` preserves `PaperLib.Optimization.IsHyperbolic`. -/
theorem IsHyperbolic.neg {u v x : ℝ} (h : IsHyperbolic u v x) : IsHyperbolic u v (-x) := by
  rcases h with ⟨hu, hv, hsq⟩
  exact ⟨hu, hv, by simpa only [neg_sq] using hsq⟩

/-- Exact equivalence between the hyperbolic inequality `x ^ 2 ≤ u * v` (`u, v ≥ 0`) and membership
of `((u, v), √2 * x)` in the canonical rotated second-order cone
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem isHyperbolic_iff_mem_rotatedSecondOrderCone (u v x : ℝ) :
    IsHyperbolic u v x ↔
      WithLp.toLp 2 (WithLp.toLp 2 (u, v), Real.sqrt 2 * x) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  rw [isHyperbolic_iff, ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt zero_le_two]
  constructor
  · rintro ⟨hu, hv, hsq⟩
    exact ⟨hu, hv, by linarith⟩
  · rintro ⟨hu, hv, hsq⟩
    exact ⟨hu, hv, by linarith⟩

/-- Exact equivalence between the hyperbolic inequality `x ^ 2 ≤ u * v` (`u, v ≥ 0`) and membership
of `((u + v) / 2, ((u - v) / 2, x))` in the canonical Lorentz second-order cone
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem isHyperbolic_iff_mem_secondOrderCone (u v x : ℝ) :
    IsHyperbolic u v x ↔
      WithLp.toLp 2 ((u + v) / 2, WithLp.toLp 2 ((u - v) / 2, x)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isHyperbolic_iff, ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hnorm_sq : ‖WithLp.toLp 2 ((u - v) / 2, x)‖ ^ 2 = ((u - v) / 2) ^ 2 + x ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨hu, hv, hsq⟩
    have hnonneg : 0 ≤ (u + v) / 2 := by linarith
    refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
    rw [hnorm_sq]
    nlinarith
  · intro hle
    have hfst : |(u - v) / 2| ≤ (u + v) / 2 := by
      have h1 := (WithLp.norm_fst_le ℝ (WithLp.toLp 2 ((u - v) / 2, x))).trans hle
      simpa only [WithLp.toLp_fst, Real.norm_eq_abs] using h1
    rw [abs_le] at hfst
    have hsq : ‖WithLp.toLp 2 ((u - v) / 2, x)‖ ^ 2 ≤ ((u + v) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hnorm_sq] at hsq
    exact ⟨by linarith, by linarith, by nlinarith⟩

end HyperbolicCone

/-! ### Integer-exponent equivalence for rational $\alpha$-fairness powers -/

section AlphaFairnessPowers

/-- **Sub-unit rational $\alpha$-fairness power equivalence**: for a positive integer `a ≥ 1` and
`b : ℕ` with `1 - α = b / a` and nonnegative reals `w, z ≥ 0`, `z ≤ w ^ (1 - α)` holds if and
only if `z ^ a ≤ w ^ b`. -/
theorem le_rpow_iff_pow_le_pow {a b : ℕ} {α w z : ℝ} (ha : 1 ≤ a)
    (hα : 1 - α = (b : ℝ) / (a : ℝ)) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    z ≤ w ^ (1 - α) ↔ z ^ a ≤ w ^ b := by
  have ha_ne : a ≠ 0 := by omega
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha_ne)
  have hpow_eq : (w ^ (1 - α)) ^ a = w ^ b := by
    rw [hα, ← Real.rpow_natCast (w ^ ((b : ℝ) / (a : ℝ))) a, ← Real.rpow_mul hw,
      div_mul_cancel₀ _ ha_pos.ne', Real.rpow_natCast]
  have hrpow_nonneg : 0 ≤ w ^ (1 - α) := Real.rpow_nonneg hw (1 - α)
  constructor
  · intro h
    calc
      z ^ a ≤ (w ^ (1 - α)) ^ a := pow_le_pow_left₀ hz h a
      _ = w ^ b := hpow_eq
  · intro h
    have hle : z ^ a ≤ (w ^ (1 - α)) ^ a := by rw [hpow_eq]; exact h
    exact le_of_pow_le_pow_left₀ ha_ne hrpow_nonneg hle

/-- **Super-unit rational $\alpha$-fairness power equivalence**: for a positive integer `a ≥ 1` and
`b : ℕ` with `α - 1 = b / a` and strictly positive reals `w, z > 0`, `w ^ (1 - α) ≤ z` holds if
and only if `1 ≤ w ^ b * z ^ a`. -/
theorem rpow_le_iff_one_le_mul_pow {a b : ℕ} {α w z : ℝ} (ha : 1 ≤ a)
    (hα : α - 1 = (b : ℝ) / (a : ℝ)) (hw : 0 < w) (hz : 0 < z) :
    w ^ (1 - α) ≤ z ↔ 1 ≤ w ^ b * z ^ a := by
  have ha_ne : a ≠ 0 := by omega
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha_ne)
  have hneg : 1 - α = -((b : ℝ) / (a : ℝ)) := by linarith
  have hwb_pos : 0 < w ^ ((b : ℝ) / (a : ℝ)) := Real.rpow_pos_of_pos hw _
  have hpow_eq : (w ^ ((b : ℝ) / (a : ℝ)) * z) ^ a = w ^ b * z ^ a := by
    rw [mul_pow, ← Real.rpow_natCast (w ^ ((b : ℝ) / (a : ℝ))) a, ← Real.rpow_mul hw.le,
      div_mul_cancel₀ _ ha_pos.ne', Real.rpow_natCast]
  have h1 : w ^ (1 - α) ≤ z ↔ 1 ≤ w ^ ((b : ℝ) / (a : ℝ)) * z := by
    rw [hneg, Real.rpow_neg hw.le, inv_le_iff_one_le_mul₀ hwb_pos, mul_comm]
  rw [h1]
  constructor
  · intro h
    calc
      (1 : ℝ) = 1 ^ a := (one_pow a).symm
      _ ≤ (w ^ ((b : ℝ) / (a : ℝ)) * z) ^ a := pow_le_pow_left₀ zero_le_one h a
      _ = w ^ b * z ^ a := hpow_eq
  · intro h
    have hle : (1 : ℝ) ^ a ≤ (w ^ ((b : ℝ) / (a : ℝ)) * z) ^ a := by
      rw [one_pow, hpow_eq]
      exact h
    exact le_of_pow_le_pow_left₀ ha_ne (by positivity) hle

/-- Sharpness witness for the super-unit regime `α > 1`: for `α = 2`, `a = 1`, `b = 1`,
`w = 1 / 2`, and `z = 2`, the super-unit power bound `w ^ (1 - α) ≤ z` holds whereas the sub-unit
integer-power inequality `z ^ a ≤ w ^ b` fails. -/
theorem not_pow_le_pow_of_super_unit_alpha :
    (1 / 2 : ℝ) ^ (1 - (2 : ℝ)) ≤ 2 ∧ ¬ ((2 : ℝ) ^ 1 ≤ (1 / 2 : ℝ) ^ 1) := by
  constructor
  · have h : (1 - (2 : ℝ)) = -1 := by norm_num
    rw [h, Real.rpow_neg_one]
    norm_num
  · norm_num

end AlphaFairnessPowers

/-! ### Recursive logarithmic-size hyperbolic SOC representation -/

section RecursiveRepresentation

/-- Recursive predicate expressing that `(w, z, t)` satisfies a logarithmic-size system of
nonnegative linear bounds and three-variable hyperbolic inequalities `y ^ 2 ≤ u * v` representing
the dyadic power constraint `t ^ (2 ^ l) ≤ w ^ b * z ^ c`. -/
@[expose] def HyperbolicPowerRep : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → Prop
  | 0, b, c, w, z, t =>
      if 1 ≤ b then 0 ≤ t ∧ t ≤ w
      else if 1 ≤ c then 0 ≤ t ∧ t ≤ z
      else 0 ≤ t ∧ t ≤ 1
  | l + 1, b, c, w, z, t =>
      if b = 0 ∧ c = 0 then 0 ≤ t ∧ t ≤ 1
      else if 2 ^ l ≤ b then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic w v t ∧ HyperbolicPowerRep l (b - 2 ^ l) c w z v
      else if 2 ^ l ≤ c then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic z v t ∧ HyperbolicPowerRep l b (c - 2 ^ l) w z v
      else if c = 0 then
        ∃ u : ℝ, 0 ≤ u ∧ IsHyperbolic u 1 t ∧ HyperbolicPowerRep l b 0 w z u
      else if b = 0 then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic 1 v t ∧ HyperbolicPowerRep l 0 c w z v
      else
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ IsHyperbolic u v t ∧
          HyperbolicPowerRep l b 0 w z u ∧ HyperbolicPowerRep l 0 c w z v

/-- Definitional base-case unfolding of `PaperLib.Optimization.HyperbolicPowerRep`. -/
@[grind =] lemma hyperbolicPowerRep_zero_iff (b c : ℕ) (w z t : ℝ) :
    HyperbolicPowerRep 0 b c w z t ↔
      if 1 ≤ b then 0 ≤ t ∧ t ≤ w
      else if 1 ≤ c then 0 ≤ t ∧ t ≤ z
      else 0 ≤ t ∧ t ≤ 1 := Iff.rfl

/-- Definitional inductive-step unfolding of `PaperLib.Optimization.HyperbolicPowerRep`. -/
lemma hyperbolicPowerRep_succ_iff (l b c : ℕ) (w z t : ℝ) :
    HyperbolicPowerRep (l + 1) b c w z t ↔
      if b = 0 ∧ c = 0 then 0 ≤ t ∧ t ≤ 1
      else if 2 ^ l ≤ b then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic w v t ∧ HyperbolicPowerRep l (b - 2 ^ l) c w z v
      else if 2 ^ l ≤ c then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic z v t ∧ HyperbolicPowerRep l b (c - 2 ^ l) w z v
      else if c = 0 then
        ∃ u : ℝ, 0 ≤ u ∧ IsHyperbolic u 1 t ∧ HyperbolicPowerRep l b 0 w z u
      else if b = 0 then
        ∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic 1 v t ∧ HyperbolicPowerRep l 0 c w z v
      else
        ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ IsHyperbolic u v t ∧
          HyperbolicPowerRep l b 0 w z u ∧ HyperbolicPowerRep l 0 c w z v := Iff.rfl

/-- Exact number of `PaperLib.Optimization.IsHyperbolic` inequalities instantiated by
`PaperLib.Optimization.HyperbolicPowerRep l b c w z t`. -/
@[expose] def hyperbolicPowerRepCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | l + 1, b, c =>
      if b = 0 ∧ c = 0 then 0
      else if 2 ^ l ≤ b then 1 + hyperbolicPowerRepCount l (b - 2 ^ l) c
      else if 2 ^ l ≤ c then 1 + hyperbolicPowerRepCount l b (c - 2 ^ l)
      else if c = 0 then 1 + hyperbolicPowerRepCount l b 0
      else if b = 0 then 1 + hyperbolicPowerRepCount l 0 c
      else 1 + hyperbolicPowerRepCount l b 0 + hyperbolicPowerRepCount l 0 c

/-- Base-case evaluation of `PaperLib.Optimization.hyperbolicPowerRepCount`. -/
@[simp, grind =] lemma hyperbolicPowerRepCount_zero (b c : ℕ) :
    hyperbolicPowerRepCount 0 b c = 0 := rfl

/-- Inductive-step evaluation of `PaperLib.Optimization.hyperbolicPowerRepCount`. -/
lemma hyperbolicPowerRepCount_succ (l b c : ℕ) :
    hyperbolicPowerRepCount (l + 1) b c =
      if b = 0 ∧ c = 0 then 0
      else if 2 ^ l ≤ b then 1 + hyperbolicPowerRepCount l (b - 2 ^ l) c
      else if 2 ^ l ≤ c then 1 + hyperbolicPowerRepCount l b (c - 2 ^ l)
      else if c = 0 then 1 + hyperbolicPowerRepCount l b 0
      else if b = 0 then 1 + hyperbolicPowerRepCount l 0 c
      else 1 + hyperbolicPowerRepCount l b 0 + hyperbolicPowerRepCount l 0 c := rfl

/-- When both exponents vanish, zero hyperbolic inequalities are needed. -/
@[simp, grind =] lemma hyperbolicPowerRepCount_zero_zero (l : ℕ) :
    hyperbolicPowerRepCount l 0 0 = 0 := by
  cases l with
  | zero => rfl
  | succ l => simp [hyperbolicPowerRepCount_succ]

private lemma rpow_inv_two_pow_pow {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    (x ^ (((2 ^ l : ℕ) : ℝ)⁻¹)) ^ (2 ^ l) = x := by
  have hpos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_natCast (x ^ (((2 ^ l : ℕ) : ℝ)⁻¹)) (2 ^ l), ← Real.rpow_mul hx,
    inv_mul_cancel₀ hpos.ne', Real.rpow_one]

private lemma exists_hyperbolic_step_iff {l : ℕ} {a b_pow t : ℝ} {P : ℝ → Prop}
    (ha : 0 ≤ a) (hb : 0 ≤ b_pow)
    (hP : ∀ v, 0 ≤ v → (P v ↔ v ^ (2 ^ l) ≤ b_pow)) :
    (∃ v : ℝ, 0 ≤ v ∧ IsHyperbolic a v t ∧ P v) ↔
      t ^ (2 ^ (l + 1)) ≤ a ^ (2 ^ l) * b_pow := by
  have hpow2 : (2 : ℕ) ^ (l + 1) = 2 * 2 ^ l := by ring
  have hpow_ne : (2 : ℕ) ^ l ≠ 0 := by positivity
  constructor
  · rintro ⟨v, hv, hhyp, hPv⟩
    have hv_pow : v ^ (2 ^ l) ≤ b_pow := (hP v hv).mp hPv
    have hsq : t ^ 2 ≤ a * v := (isHyperbolic_iff a v t).mp hhyp |>.2.2
    calc
      t ^ (2 ^ (l + 1)) = (t ^ 2) ^ (2 ^ l) := by rw [hpow2, pow_mul]
      _ ≤ (a * v) ^ (2 ^ l) := pow_le_pow_left₀ (sq_nonneg t) hsq (2 ^ l)
      _ = a ^ (2 ^ l) * v ^ (2 ^ l) := mul_pow a v (2 ^ l)
      _ ≤ a ^ (2 ^ l) * b_pow := mul_le_mul_of_nonneg_left hv_pow (pow_nonneg ha _)
  · intro htle
    let v : ℝ := b_pow ^ (((2 ^ l : ℕ) : ℝ)⁻¹)
    have hv_nonneg : 0 ≤ v := Real.rpow_nonneg hb _
    have hv_pow : v ^ (2 ^ l) = b_pow := rpow_inv_two_pow_pow hb l
    refine ⟨v, hv_nonneg, ⟨ha, hv_nonneg, ?_⟩, (hP v hv_nonneg).mpr hv_pow.le⟩
    have hle_pow : (t ^ 2) ^ (2 ^ l) ≤ (a * v) ^ (2 ^ l) := by
      rw [← pow_mul, ← hpow2, mul_pow, hv_pow]
      exact htle
    exact le_of_pow_le_pow_left₀ hpow_ne (mul_nonneg ha hv_nonneg) hle_pow

/-- **Exact equivalence of the recursive hyperbolic representation**: for `b + c ≤ 2 ^ l` and
nonnegative `w, z, t ≥ 0`, `HyperbolicPowerRep l b c w z t` holds if and only if
`t ^ (2 ^ l) ≤ w ^ b * z ^ c`. -/
theorem hyperbolicPowerRep_iff (l b c : ℕ) (hbc : b + c ≤ 2 ^ l) {w z t : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    HyperbolicPowerRep l b c w z t ↔ t ^ (2 ^ l) ≤ w ^ b * z ^ c := by
  induction l generalizing b c t with
  | zero =>
    rw [hyperbolicPowerRep_zero_iff]
    simp only [pow_zero, pow_one] at hbc ⊢
    split_ifs with hb hc
    · have hb1 : b = 1 := by omega
      have hc0 : c = 0 := by omega
      subst hb1; subst hc0
      simp [ht]
    · have hb0 : b = 0 := by omega
      have hc1 : c = 1 := by omega
      subst hb0; subst hc1
      simp [ht]
    · have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hb0; subst hc0
      simp [ht]
  | succ l ih =>
    rw [hyperbolicPowerRep_succ_iff]
    have hpow2 : (2 : ℕ) ^ (l + 1) = 2 * 2 ^ l := by ring
    have hpow_ne : (2 : ℕ) ^ l ≠ 0 := by positivity
    split_ifs with h0 hb hc hc0 hb0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [pow_zero, mul_one]
      constructor
      · rintro ⟨_, ht1⟩
        exact pow_le_one₀ ht ht1
      · intro htle
        refine ⟨ht, ?_⟩
        have hpow_succ_ne : (2 : ℕ) ^ (l + 1) ≠ 0 := by positivity
        exact le_of_pow_le_pow_left₀ hpow_succ_ne zero_le_one (by simpa only [one_pow] using htle)
    · have hbc' : (b - 2 ^ l) + c ≤ 2 ^ l := by omega
      have hwb : w ^ b * z ^ c = w ^ (2 ^ l) * (w ^ (b - 2 ^ l) * z ^ c) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hb]
      rw [hwb]
      exact exists_hyperbolic_step_iff hw (by positivity) (fun v hv ↦ ih (b - 2 ^ l) c hbc' hv)
    · have hbc' : b + (c - 2 ^ l) ≤ 2 ^ l := by omega
      have hzc : w ^ b * z ^ c = z ^ (2 ^ l) * (w ^ b * z ^ (c - 2 ^ l)) := by
        have h : z ^ c = z ^ (2 ^ l) * z ^ (c - 2 ^ l) := by
          rw [← pow_add, Nat.add_sub_of_le hc]
        rw [h]; ring
      rw [hzc]
      exact exists_hyperbolic_step_iff hz (by positivity) (fun v hv ↦ ih b (c - 2 ^ l) hbc' hv)
    · subst hc0
      have hb' : b + 0 ≤ 2 ^ l := by omega
      have hsymm : (∃ u : ℝ, 0 ≤ u ∧ IsHyperbolic u 1 t ∧ HyperbolicPowerRep l b 0 w z u) ↔
          (∃ u : ℝ, 0 ≤ u ∧ IsHyperbolic 1 u t ∧ HyperbolicPowerRep l b 0 w z u) := by
        constructor <;> rintro ⟨u, hu, hhyp, hrep⟩ <;> exact ⟨u, hu, hhyp.symm, hrep⟩
      rw [hsymm, exists_hyperbolic_step_iff zero_le_one (by positivity) (fun u hu ↦ ih b 0 hb' hu),
        one_pow, one_mul]
    · subst hb0
      have hc' : 0 + c ≤ 2 ^ l := by omega
      rw [exists_hyperbolic_step_iff zero_le_one (by positivity) (fun v hv ↦ ih 0 c hc' hv),
        one_pow, one_mul]
    · have hb' : b + 0 ≤ 2 ^ l := by omega
      have hc' : 0 + c ≤ 2 ^ l := by omega
      constructor
      · rintro ⟨u, v, hu, hv, hhyp, hrepu, hrepv⟩
        have hu_pow : u ^ (2 ^ l) ≤ w ^ b := by
          simpa only [pow_zero, mul_one] using (ih b 0 hb' hu).mp hrepu
        have hv_pow : v ^ (2 ^ l) ≤ z ^ c := by
          simpa only [pow_zero, one_mul] using (ih 0 c hc' hv).mp hrepv
        have hsq : t ^ 2 ≤ u * v := (isHyperbolic_iff u v t).mp hhyp |>.2.2
        calc
          t ^ (2 ^ (l + 1)) = (t ^ 2) ^ (2 ^ l) := by rw [hpow2, pow_mul]
          _ ≤ (u * v) ^ (2 ^ l) := pow_le_pow_left₀ (sq_nonneg t) hsq (2 ^ l)
          _ = u ^ (2 ^ l) * v ^ (2 ^ l) := mul_pow u v (2 ^ l)
          _ ≤ w ^ b * z ^ c := mul_le_mul hu_pow hv_pow (pow_nonneg hv _) (pow_nonneg hw _)
      · intro htle
        let u : ℝ := (w ^ b) ^ (((2 ^ l : ℕ) : ℝ)⁻¹)
        let v : ℝ := (z ^ c) ^ (((2 ^ l : ℕ) : ℝ)⁻¹)
        have hu_nonneg : 0 ≤ u := Real.rpow_nonneg (pow_nonneg hw b) _
        have hv_nonneg : 0 ≤ v := Real.rpow_nonneg (pow_nonneg hz c) _
        have hu_pow : u ^ (2 ^ l) = w ^ b := rpow_inv_two_pow_pow (pow_nonneg hw b) l
        have hv_pow : v ^ (2 ^ l) = z ^ c := rpow_inv_two_pow_pow (pow_nonneg hz c) l
        refine ⟨u, v, hu_nonneg, hv_nonneg, ⟨hu_nonneg, hv_nonneg, ?_⟩,
          (ih b 0 hb' hu_nonneg).mpr (by simpa only [pow_zero, mul_one] using hu_pow.le),
          (ih 0 c hc' hv_nonneg).mpr (by simpa only [pow_zero, one_mul] using hv_pow.le)⟩
        have hle_pow : (t ^ 2) ^ (2 ^ l) ≤ (u * v) ^ (2 ^ l) := by
          rw [← pow_mul, ← hpow2, mul_pow, hu_pow, hv_pow]
          exact htle
        exact le_of_pow_le_pow_left₀ hpow_ne (mul_nonneg hu_nonneg hv_nonneg) hle_pow

/-- Single-variable hyperbolic constraint count (`c = 0`): at most `l` hyperbolic inequalities. -/
theorem hyperbolicPowerRepCount_zero_right_le (l b : ℕ) :
    hyperbolicPowerRepCount l b 0 ≤ l := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    rw [hyperbolicPowerRepCount_succ]
    have hpow_pos : 0 < 2 ^ l := by positivity
    split_ifs with h0 hb hc hc0 hb0
    · omega
    · have := ih (b - 2 ^ l)
      omega
    · omega
    · have := ih b
      omega
    · exact absurd rfl hc0
    · exact absurd rfl hc0

/-- Single-variable hyperbolic constraint count (`b = 0`): at most `l` hyperbolic inequalities. -/
theorem hyperbolicPowerRepCount_zero_left_le (l c : ℕ) :
    hyperbolicPowerRepCount l 0 c ≤ l := by
  induction l generalizing c with
  | zero => simp
  | succ l ih =>
    rw [hyperbolicPowerRepCount_succ]
    have hpow_pos : 0 < 2 ^ l := by positivity
    split_ifs with h0 hb hc hc0 hb0
    · omega
    · omega
    · have := ih (c - 2 ^ l)
      omega
    · exact absurd ⟨rfl, hc0⟩ h0
    · have := ih c
      omega
    · exact absurd rfl hb0

/-- **Logarithmic constraint count (sharp positive-depth bound)**: for `l ≥ 1`,
`HyperbolicPowerRep l b c w z t` uses at most `2 * l - 1` hyperbolic inequalities. -/
theorem hyperbolicPowerRepCount_le_two_mul_sub_one (l b c : ℕ) (hl : 1 ≤ l) :
    hyperbolicPowerRepCount l b c ≤ 2 * l - 1 := by
  induction l generalizing b c with
  | zero => omega
  | succ l ih =>
    rw [hyperbolicPowerRepCount_succ]
    split_ifs with h0 hb hc hc0 hb0
    · omega
    · cases l with
      | zero =>
        simp
      | succ l' =>
        have := ih (b - 2 ^ (l' + 1)) c (by omega)
        omega
    · cases l with
      | zero =>
        simp
      | succ l' =>
        have := ih b (c - 2 ^ (l' + 1)) (by omega)
        omega
    · have := hyperbolicPowerRepCount_zero_right_le l b
      omega
    · have := hyperbolicPowerRepCount_zero_left_le l c
      omega
    · have hb_le := hyperbolicPowerRepCount_zero_right_le l b
      have hc_le := hyperbolicPowerRepCount_zero_left_le l c
      omega

/-- **Logarithmic constraint count**: for all `l, b, c : ℕ`, `HyperbolicPowerRep l b c w z t`
instantiates at most `2 * l` hyperbolic inequalities. -/
theorem hyperbolicPowerRepCount_le (l b c : ℕ) :
    hyperbolicPowerRepCount l b c ≤ 2 * l := by
  cases l with
  | zero => simp
  | succ l =>
    have h := hyperbolicPowerRepCount_le_two_mul_sub_one (l + 1) b c (by omega)
    omega

/-- **Sub-unit rational power cone representation**: for `1 ≤ a`, `b ≤ a`, `a ≤ 2 ^ l`, and
`w, z ≥ 0`, `z ^ a ≤ w ^ b` is equivalent to `HyperbolicPowerRep l b (2 ^ l - a) w z z`. -/
theorem pow_le_pow_iff_hyperbolicPowerRep {l a b : ℕ} {w z : ℝ}
    (ha : 1 ≤ a) (hba : b ≤ a) (hal : a ≤ 2 ^ l) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    z ^ a ≤ w ^ b ↔ HyperbolicPowerRep l b (2 ^ l - a) w z z := by
  have hbc : b + (2 ^ l - a) ≤ 2 ^ l := by omega
  rw [hyperbolicPowerRep_iff l b (2 ^ l - a) hbc hw hz hz]
  have hsplit : z ^ (2 ^ l) = z ^ a * z ^ (2 ^ l - a) := by
    rw [← pow_add, Nat.add_sub_of_le hal]
  rw [hsplit]
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · have ha_ne : a ≠ 0 := by omega
    rw [zero_pow ha_ne, zero_mul]
    exact ⟨fun _ ↦ by positivity, fun _ ↦ pow_nonneg hw b⟩
  · have hz_pow_pos : 0 < z ^ (2 ^ l - a) := pow_pos hz_pos _
    exact (mul_le_mul_iff_left₀ hz_pow_pos).symm

/-- **Super-unit rational power cone representation**: for `a + b ≤ 2 ^ l` and `w, z ≥ 0`,
`1 ≤ w ^ b * z ^ a` is equivalent to `HyperbolicPowerRep l b a w z 1`. -/
theorem one_le_mul_pow_iff_hyperbolicPowerRep {l a b : ℕ} {w z : ℝ}
    (hab : a + b ≤ 2 ^ l) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    1 ≤ w ^ b * z ^ a ↔ HyperbolicPowerRep l b a w z 1 := by
  have hba : b + a ≤ 2 ^ l := by omega
  rw [hyperbolicPowerRep_iff l b a hba hw hz zero_le_one, one_pow]

end RecursiveRepresentation

/-! ### Concrete witnesses and sharpness checks -/

section Witnesses

/-- Concrete positive witness (`α = 1 / 2`, `l = 1`, `a = 2`, `b = 1`): `z ^ 2 ≤ w` is satisfied
at `(w, z) = (4, 2)` and represented by `HyperbolicPowerRep 1 1 0 4 2 2` with `1` hyperbolic
inequality. -/
private theorem witness_half_alpha_pos :
    HyperbolicPowerRep 1 1 0 4 2 2 ∧ hyperbolicPowerRepCount 1 1 0 = 1 := by
  refine ⟨?_, by decide⟩
  exact (pow_le_pow_iff_hyperbolicPowerRep (l := 1) (a := 2) (b := 1) (by omega) (by omega)
    (by omega) (by norm_num) (by norm_num)).mp (by norm_num)

/-- Concrete negative witness (`α = 1 / 2`, `l = 1`, `a = 2`, `b = 1`): `(w, z) = (3, 2)` violates
`z ^ 2 ≤ w` and therefore does not satisfy `HyperbolicPowerRep 1 1 0 3 2 2`. -/
private theorem witness_half_alpha_neg : ¬ HyperbolicPowerRep 1 1 0 3 2 2 := by
  intro h
  have hle : (2 : ℝ) ^ 2 ≤ 3 ^ 1 :=
    (pow_le_pow_iff_hyperbolicPowerRep (l := 1) (a := 2) (b := 1) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num)).mpr h
  norm_num at hle

/-- Concrete positive witness (`α = 1 / 3`, `l = 2`, `a = 3`, `b = 2`): `z ^ 3 ≤ w ^ 2` holds at
`(w, z) = (8, 4)` and is represented by `HyperbolicPowerRep 2 2 1 8 4 4` using `2` hyperbolic
inequalities. -/
private theorem witness_third_alpha_pos :
    HyperbolicPowerRep 2 2 1 8 4 4 ∧ hyperbolicPowerRepCount 2 2 1 = 2 := by
  refine ⟨?_, by decide⟩
  exact (pow_le_pow_iff_hyperbolicPowerRep (l := 2) (a := 3) (b := 2) (by omega) (by omega)
    (by omega) (by norm_num) (by norm_num)).mp (by norm_num)

/-- Concrete negative witness (`α = 1 / 3`, `l = 2`, `a = 3`, `b = 2`): `(w, z) = (7, 4)` violates
`z ^ 3 ≤ w ^ 2` and therefore fails `HyperbolicPowerRep 2 2 1 7 4 4`. -/
private theorem witness_third_alpha_neg : ¬ HyperbolicPowerRep 2 2 1 7 4 4 := by
  intro h
  have hle : (4 : ℝ) ^ 3 ≤ 7 ^ 2 :=
    (pow_le_pow_iff_hyperbolicPowerRep (l := 2) (a := 3) (b := 2) (by omega) (by omega)
      (by omega) (by norm_num) (by norm_num)).mpr h
  norm_num at hle

/-- Concrete positive witness (`α = 2`, `l = 1`, `a = 1`, `b = 1`): `1 ≤ w * z` holds at
`(w, z) = (1 / 2, 2)` and is represented by `HyperbolicPowerRep 1 1 1 (1 / 2) 2 1` using `1`
hyperbolic inequality. -/
private theorem witness_two_alpha_pos :
    HyperbolicPowerRep 1 1 1 (1 / 2) 2 1 ∧ hyperbolicPowerRepCount 1 1 1 = 1 := by
  refine ⟨?_, by decide⟩
  exact (one_le_mul_pow_iff_hyperbolicPowerRep (l := 1) (a := 1) (b := 1) (by omega)
    (by norm_num) (by norm_num)).mp (by norm_num)

/-- Concrete negative witness (`α = 2`, `l = 1`, `a = 1`, `b = 1`): `(w, z) = (1 / 3, 2)` violates
`1 ≤ w * z` and therefore fails `HyperbolicPowerRep 1 1 1 (1 / 3) 2 1`. -/
private theorem witness_two_alpha_neg : ¬ HyperbolicPowerRep 1 1 1 (1 / 3) 2 1 := by
  intro h
  have hle : (1 : ℝ) ≤ (1 / 3) ^ 1 * 2 ^ 1 :=
    (one_le_mul_pow_iff_hyperbolicPowerRep (l := 1) (a := 1) (b := 1) (by omega)
      (by norm_num) (by norm_num)).mpr h
  norm_num at hle

/-- Concrete hyperbolic SOC membership witness: `(u, v, x) = (4, 1, 2)` satisfies
`PaperLib.Optimization.IsHyperbolic`, while `(4, 1, 3)` does not. -/
private theorem witness_isHyperbolic_pos_neg :
    IsHyperbolic 4 1 2 ∧ ¬ IsHyperbolic 4 1 3 := by
  simp only [isHyperbolic_iff]
  norm_num

end Witnesses

end PaperLib.Optimization
