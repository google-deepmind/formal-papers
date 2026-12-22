module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkArtinHasse

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Dwork's Overconvergent Splitting Function and Additive Characters

Constructs Dwork's overconvergent splitting power series `θ(X) = exp(π (X - X ^ p)) ∈ ℂ_[p]⟦X⟧`
and its level-`a` product `θ_a(X) = ∏_{i < a} θ(X ^ (p ^ i))`, proves their overconvergence decay
bounds at radius `R_a = p ^ ((p - 1) / (p * p ^ a)) > 1` (hence restrictedness on the closed unit
disc), shows that `ζ_p := θ(1) ∈ ℂ_[p]` is a primitive `p`-th root of unity, establishes Dwork's
splitting identities on Teichmüller lifts of finite-field elements, and derives the orthogonality
relations for the resulting nontrivial additive characters `ψ_r : ResField p → ℂ_[p]`.

## Main definitions

* `AlgebraicGeometry.Dwork.dworkTheta`: Dwork's splitting power series `θ(X) = exp(π (X - X ^ p))`
* `AlgebraicGeometry.Dwork.dworkRadius`: overconvergence radius `R_a = p ^ ((p - 1) / (p * p ^ a))`
* `AlgebraicGeometry.Dwork.dworkZeta`: primitive `p`-th root of unity `ζ_p = θ(1) ∈ ℂ_[p]`
* `AlgebraicGeometry.Dwork.dworkThetaPow`: level-`a` splitting series `θ_a(X)`
* `AlgebraicGeometry.Dwork.dworkChar`: `ℂ_[p]`-valued additive character
  `ψ_r(y) = ζ_p ^ (Tr_{𝔽_{p^r}/𝔽_p}(y))`

## Main results

* `AlgebraicGeometry.Dwork.one_lt_dworkRadius`, `AlgebraicGeometry.Dwork.dworkRadius_pos`
* `AlgebraicGeometry.Dwork.dworkTheta_decay`, `AlgebraicGeometry.Dwork.isRestricted_dworkTheta`
* `AlgebraicGeometry.Dwork.dworkZeta_pow_p`, `AlgebraicGeometry.Dwork.dworkZeta_ne_one`,
  `AlgebraicGeometry.Dwork.dworkZeta_pow_ne_one`
* `AlgebraicGeometry.Dwork.prod_dworkTheta_teichLift_eq`,
  `AlgebraicGeometry.Dwork.dworkThetaPow_decay`,
  `AlgebraicGeometry.Dwork.isRestricted_dworkThetaPow`,
  `AlgebraicGeometry.Dwork.evalAt_dworkThetaPow`,
  `AlgebraicGeometry.Dwork.prod_dworkThetaPow_teichLift_eq`
* `AlgebraicGeometry.Dwork.dworkChar_zero`, `AlgebraicGeometry.Dwork.dworkChar_add`,
  `AlgebraicGeometry.Dwork.dworkChar_sum`, `AlgebraicGeometry.Dwork.sum_dworkChar_finFieldRoots`,
  `AlgebraicGeometry.Dwork.sum_dworkChar_mul_units_zero`,
  `AlgebraicGeometry.Dwork.sum_dworkChar_mul_units_ne_zero`
* `AlgebraicGeometry.Dwork.dworkSplitting_prime_two_witness`
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace AlgebraicGeometry.Dwork

/-- Dwork's splitting power series `θ(X) = exp(π (X - X ^ p)) ∈ ℂ_[p]⟦X⟧`. -/
noncomputable def dworkTheta (p : ℕ) [Fact p.Prime] : ℂ_[p]⟦X⟧ :=
  (PowerSeries.exp ℂ_[p]).subst (PowerSeries.C (dworkPi p) * (PowerSeries.X - PowerSeries.X ^ p))

/-- The overconvergence radius `R_a = p ^ ((p - 1) / (p * p ^ a))` for the level-`a` Dwork
splitting series (strictly greater than `1` when `p` is prime). -/
noncomputable def dworkRadius (p a : ℕ) : ℝ :=
  (p : ℝ) ^ (((p - 1 : ℕ) : ℝ) / ((p * p ^ a : ℕ) : ℝ))

/-- For prime `p` and any level `a`, the Dwork overconvergence radius satisfies `1 < R_a`. -/
theorem one_lt_dworkRadius {p : ℕ} [hp : Fact p.Prime] (a : ℕ) : 1 < dworkRadius p a := by
  dsimp only [dworkRadius]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hexp : 0 < ((p - 1 : ℕ) : ℝ) / ((p * p ^ a : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt))
      (Nat.cast_pos.mpr (Nat.mul_pos hp.out.pos (pow_pos hp.out.pos a)))
  exact Real.one_lt_rpow hp1 hexp

/-- For prime `p` and any level `a`, the Dwork overconvergence radius `R_a` is positive. -/
theorem dworkRadius_pos {p : ℕ} [Fact p.Prime] (a : ℕ) : 0 < dworkRadius p a :=
  zero_lt_one.trans (one_lt_dworkRadius a)

private noncomputable def dworkTailLog (p : ℕ) [Fact p.Prime] : ℂ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    @ite _ (∃ k : ℕ, 2 ≤ k ∧ n = p ^ k) (Classical.propDecidable _)
      (-((dworkPi p) ^ n / (n : ℂ_[p]))) 0

private lemma constantCoeff_dworkTailLog (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (dworkTailLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dworkTailLog, PowerSeries.coeff_mk]
  have h0 : ¬ ∃ k : ℕ, 2 ≤ k ∧ (0 : ℕ) = p ^ k :=
    fun ⟨k, _, hk⟩ ↦ pow_ne_zero k hp.out.ne_zero hk.symm
  simp [h0]

private lemma dworkTheta_eq_mul_tail (p : ℕ) [hp : Fact p.Prime] :
    dworkTheta p =
      PowerSeries.rescale (dworkPi p) (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasse p)) *
        (PowerSeries.exp ℂ_[p]).subst (dworkTailLog p) := by
  have hlog0 : PowerSeries.constantCoeff (artinHasseLog p) = 0 := constantCoeff_artinHasseLog p
  have hmap : PowerSeries.rescale (dworkPi p)
        (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasse p)) =
      (PowerSeries.exp ℂ_[p]).subst
        (PowerSeries.rescale (dworkPi p)
          (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasseLog p))) := by
    rw [artinHasse_def, map_subst_exp (Rat.castHom ℂ_[p]) (artinHasseLog p) hlog0]
    have hmap0 : PowerSeries.constantCoeff
        (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasseLog p)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hlog0, map_zero]
    exact rescale_subst (dworkPi p) (PowerSeries.exp ℂ_[p]) _ hmap0
  have h10 : PowerSeries.constantCoeff
      (PowerSeries.rescale (dworkPi p)
        (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasseLog p))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hlog0,
      map_zero]
  rw [hmap, ← subst_exp_add h10 (constantCoeff_dworkTailLog p)]
  dsimp only [dworkTheta]
  congr 1
  ext n
  rw [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_map, artinHasseLog_def,
    dworkTailLog, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : ∃ k : ℕ, 1 = p ^ k := ⟨0, by simp⟩
    have hnot2 : ¬ ∃ k : ℕ, 2 ≤ k ∧ 1 = p ^ k := fun ⟨k, hk, heq⟩ ↦ by
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
      have h2 := hp.out.two_le
      nlinarith
    have hne : (1 : ℕ) ≠ p := hp.out.ne_one.symm
    simp [h1, hnot2, hne]
  · by_cases hnp : n = p
    · rw [hnp]
      have hex1 : ∃ k : ℕ, p = p ^ k := ⟨1, by simp⟩
      have hnot2 : ¬ ∃ k : ℕ, 2 ≤ k ∧ p = p ^ k := fun ⟨k, hk, heq⟩ ↦ by
        have hlt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        rw [pow_one] at hlt
        omega
      have hne1 : p ≠ 1 := hp.out.ne_one
      simp only [hne1, ↓reduceIte, zero_sub, mul_neg, mul_one, hex1, hnot2, add_zero,
        map_inv₀, map_natCast]
      have hsplit : (dworkPi p) ^ p = dworkPi p * (dworkPi p) ^ (p - 1) := by
        rw [← pow_succ', show p - 1 + 1 = p by have := hp.out.pos; omega]
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [hsplit, dworkPi_pow, mul_neg, neg_mul, mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
    · simp only [hn1, hnp, ↓reduceIte, sub_self, mul_zero]
      by_cases hex2 : ∃ k : ℕ, 2 ≤ k ∧ n = p ^ k
      · rcases hex2 with ⟨k, hk, rfl⟩
        have hex : ∃ j : ℕ, p ^ k = p ^ j := ⟨k, rfl⟩
        have hex2' : ∃ j : ℕ, 2 ≤ j ∧ p ^ k = p ^ j := ⟨k, hk, rfl⟩
        simp only [hex, hex2', ↓reduceIte, map_inv₀, map_natCast, div_eq_mul_inv,
          add_neg_cancel]
      · have hnot : ¬ ∃ k : ℕ, n = p ^ k := by
          rintro ⟨k, rfl⟩
          rcases k with _ | _ | k
          · exact hn1 (by simp)
          · exact hnp (by simp)
          · exact hex2 ⟨k + 2, by omega, rfl⟩
        simp [hnot, hex2]

private lemma dwork_tail_exponent_ineq {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    k * (p - 1) + 1 ≤ (2 * p - 1) * p ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 := hp.out.two_le
    simp only [Nat.sub_self, pow_zero, mul_one]
    omega
  | succ k hk ih =>
    have h2 := hp.out.two_le
    have hpow : p ^ (k + 1 - 2) = p ^ (k - 2) * p := by
      rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
    have hpos : 1 ≤ p ^ (k - 2) := Nat.one_le_pow _ _ hp.out.pos
    rw [hpow]
    calc
      (k + 1) * (p - 1) + 1 = (k * (p - 1) + 1) + (p - 1) := by ring
      _ ≤ (2 * p - 1) * p ^ (k - 2) + (p - 1) := Nat.add_le_add_right ih _
      _ ≤ (2 * p - 1) * p ^ (k - 2) + (2 * p - 1) * p ^ (k - 2) := by nlinarith
      _ = (2 * p - 1) * p ^ (k - 2) * 2 := by ring
      _ ≤ (2 * p - 1) * p ^ (k - 2) * p := Nat.mul_le_mul_left _ h2
      _ = (2 * p - 1) * (p ^ (k - 2) * p) := by ring

private lemma norm_dworkTailLog_mul_pow_le {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖PowerSeries.coeff n (dworkTailLog p)‖ * (dworkRadius p 1) ^ n ≤ ‖dworkPi p‖ := by
  dsimp only [dworkTailLog]
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · rcases h with ⟨k, hk, rfl⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.out.one_lt.le
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt)
    have hnorm_pk : ‖((p ^ k : ℕ) : ℂ_[p])‖ = (p : ℝ) ^ (-(k : ℝ)) := by
      rw [Nat.cast_pow, norm_pow, show (p : ℂ_[p]) = ((p : ℚ) : ℂ_[p]) by simp,
        norm_ratCast_cp, Rat.cast_natCast, Padic.norm_p, ← Real.rpow_neg_one,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, neg_one_mul]
    rw [norm_neg, norm_div, norm_pow, norm_dworkPi, hnorm_pk]
    dsimp only [dworkRadius]
    rw [pow_one, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_sub hp_pos, ← Real.rpow_add hp_pos]
    refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
    have hineq : ((k * (p - 1) + 1 : ℕ) : ℝ) ≤ (((2 * p - 1) * p ^ (k - 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (dwork_tail_exponent_ineq hk)
    have hpk_split : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ 2 * ((p ^ (k - 2) : ℕ) : ℝ) := by
      have : p ^ k = p ^ 2 * p ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      exact_mod_cast this
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    have h2pm1_eq : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hp.out.two_le; omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
    have hpp_eq : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
    rw [hpp_eq, hpk_split]
    have hmul_pos : 0 < (p : ℝ) - 1 := by linarith [hpm1_eq]
    have key : (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2 * ((p ^ (k - 2) : ℕ) : ℝ)) -
        -(k : ℝ) + ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 *
          ((p : ℝ) ^ 2 * ((p ^ (k - 2) : ℕ) : ℝ))) *
        ((p : ℝ) - 1) ≤ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((p : ℝ) - 1) := by
      rw [hpm1_eq, Nat.cast_pow]
      field_simp [hp_ne, hmul_pos.ne']
      push_cast [hpm1_eq, h2pm1_eq] at hineq
      linarith
    exact le_of_mul_le_mul_right key hmul_pos
  · simp [norm_nonneg]

private lemma norm_exp_dworkTailLog_mul_pow_le {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    ‖PowerSeries.coeff n ((PowerSeries.exp ℂ_[p]).subst (dworkTailLog p))‖ *
      (dworkRadius p 1) ^ n ≤ ‖dworkPi p‖ := by
  rw [coeff_subst_eq_sum _ _ (constantCoeff_dworkTailLog p) n]
  have hRn_pos : 0 < (dworkRadius p 1) ^ n := pow_pos (dworkRadius_pos 1) n
  have hsum_le : ‖∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff j (PowerSeries.exp ℂ_[p]) *
        PowerSeries.coeff n ((dworkTailLog p) ^ j)‖ ≤
      ‖dworkPi p‖ / (dworkRadius p 1) ^ n := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (norm_nonneg _) hRn_pos.le) fun j _ ↦ ?_
    rcases j with _ | j
    · simp only [pow_zero, PowerSeries.coeff_one, show n ≠ 0 by omega, ↓reduceIte, mul_zero,
        norm_zero]
      exact div_nonneg (norm_nonneg _) hRn_pos.le
    · rw [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, one_div,
        norm_mul, le_div_iff₀ hRn_pos, mul_assoc]
      have hpow := norm_coeff_mul_pow_pow_le (dworkRadius_pos 1).le (norm_nonneg _)
        (norm_dworkTailLog_mul_pow_le (p := p)) (j + 1) n
      calc
        ‖((j + 1).factorial : ℂ_[p])⁻¹‖ *
            (‖PowerSeries.coeff n ((dworkTailLog p) ^ (j + 1))‖ * (dworkRadius p 1) ^ n)
            ≤ ‖((j + 1).factorial : ℂ_[p])⁻¹‖ * ‖dworkPi p‖ ^ (j + 1) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖dworkPi p‖ := norm_factorial_inv_mul_dworkPi_pow_le (by omega)
  exact (le_div_iff₀ hRn_pos).mp hsum_le

private lemma norm_dworkPi_mul_dworkRadius_one_lt_one (p : ℕ) [hp : Fact p.Prime] :
    ‖dworkPi p‖ * dworkRadius p 1 < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [norm_dworkPi]
  dsimp only [dworkRadius]
  rw [pow_one, ← Real.rpow_add hp_pos]
  refine Real.rpow_lt_one_of_one_lt_of_neg hp1 ?_
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt)
  have hpp_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hp.out.pos hp.out.pos)
  rw [div_add_div _ _ hpm1_pos.ne' hpp_pos.ne']
  refine div_neg_of_neg_of_pos ?_ (mul_pos hpm1_pos hpp_pos)
  have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hpp_eq : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ 2 := by push_cast; ring
  rw [hpm1_eq, hpp_eq]
  nlinarith

/-- Overconvergence decay bound `‖coeff_n(θ)‖ * R_1 ^ n ≤ 1` for Dwork's splitting power series
`dworkTheta p`. -/
theorem dworkTheta_decay (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ‖PowerSeries.coeff n (dworkTheta p)‖ * (dworkRadius p 1) ^ n ≤ 1 := by
  rw [dworkTheta_eq_mul_tail]
  have hE : ∀ k, ‖PowerSeries.coeff k
      (PowerSeries.rescale (dworkPi p) (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasse p)))‖ *
      (dworkRadius p 1) ^ k ≤ 1 := fun k ↦ by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, norm_mul, norm_pow,
      show (Rat.castHom ℂ_[p]) (PowerSeries.coeff k (artinHasse p)) =
        ((PowerSeries.coeff k (artinHasse p) : ℚ) : ℂ_[p]) from rfl, norm_ratCast_cp]
    calc
      ‖dworkPi p‖ ^ k * ‖((PowerSeries.coeff k (artinHasse p) : ℚ) : ℚ_[p])‖ *
          (dworkRadius p 1) ^ k
          ≤ ‖dworkPi p‖ ^ k * 1 * (dworkRadius p 1) ^ k := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_coeff_artinHasse_le_one (p := p) k)
                (pow_nonneg (norm_nonneg _) k))
              (pow_nonneg (dworkRadius_pos 1).le k)
      _ = (‖dworkPi p‖ * dworkRadius p 1) ^ k := by rw [mul_one, mul_pow]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (norm_nonneg _) (dworkRadius_pos 1).le)
            (norm_dworkPi_mul_dworkRadius_one_lt_one p).le
  have hF : ∀ k, ‖PowerSeries.coeff k ((PowerSeries.exp ℂ_[p]).subst (dworkTailLog p))‖ *
      (dworkRadius p 1) ^ k ≤ 1 := fun k ↦ by
    rcases k with _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_subst_exp (constantCoeff_dworkTailLog p)]
      simp
    · exact (norm_exp_dworkTailLog_mul_pow_le (by omega)).trans (norm_dworkPi_lt_one p).le
  simpa only [mul_one] using
    norm_coeff_mul_pow_mul_le (dworkRadius_pos 1).le zero_le_one zero_le_one hE hF n

/-- Dwork's splitting power series `dworkTheta p` is restricted on the closed unit disc. -/
theorem isRestricted_dworkTheta (p : ℕ) [Fact p.Prime] :
    (dworkTheta p).IsRestricted 1 :=
  isRestricted_one_of_decay (one_lt_dworkRadius 1) (dworkTheta_decay p)

/-- The primitive `p`-th root of unity `ζ_p := θ(1) ∈ ℂ_[p]`. -/
noncomputable def dworkZeta (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  (dworkTheta p).evalAt 1

private lemma evalAt_one_exp_C_mul_X_sub_X_pow {p : ℕ} [hp : Fact p.Prime] {c : ℂ_[p]}
    (hc : ‖c‖ < ‖dworkPi p‖) :
    PowerSeries.IsRestricted 1
        ((PowerSeries.exp ℂ_[p]).subst
          (PowerSeries.C c * (PowerSeries.X - PowerSeries.X ^ p))) ∧
      PowerSeries.evalAt
        ((PowerSeries.exp ℂ_[p]).subst
          (PowerSeries.C c * (PowerSeries.X - PowerSeries.X ^ p)))
        (1 : ℂ_[p]) = 1 := by
  have hres_exp : ∀ a : ℂ_[p], ‖a‖ < ‖dworkPi p‖ →
      PowerSeries.IsRestricted 1
        ((PowerSeries.exp ℂ_[p]).subst (PowerSeries.C a * PowerSeries.X)) := by
    intro a ha
    have hresc : (PowerSeries.exp ℂ_[p]).subst (PowerSeries.C a * PowerSeries.X) =
        PowerSeries.rescale a (PowerSeries.exp ℂ_[p]) := by
      have hsub := rescale_subst a (PowerSeries.exp ℂ_[p]) PowerSeries.X (by simp)
      rw [PowerSeries.X_subst] at hsub
      have hrX : PowerSeries.rescale a (PowerSeries.X : ℂ_[p]⟦X⟧) =
          PowerSeries.C a * PowerSeries.X := by
        ext j; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        split_ifs with h <;> simp [h]
      rw [hrX] at hsub; exact hsub.symm
    rw [hresc, PowerSeries.isRestricted_iff']
    have hq_nonneg : 0 ≤ ‖a‖ / ‖dworkPi p‖ :=
      div_nonneg (norm_nonneg a) (norm_dworkPi_pos p).le
    have hq_lt : ‖a‖ / ‖dworkPi p‖ < 1 := (div_lt_one (norm_dworkPi_pos p)).mpr ha
    have htend : Filter.Tendsto (fun n : ℕ ↦ ‖dworkPi p‖ * (‖a‖ / ‖dworkPi p‖) ^ n)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul ‖dworkPi p‖
    refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_ htend
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [one_pow, mul_one, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_one, map_natCast, one_div, norm_mul, norm_pow, div_pow]
    have hpi_ne : ‖dworkPi p‖ ^ n ≠ 0 := pow_ne_zero n (norm_dworkPi_pos p).ne'
    have hstep := norm_factorial_inv_mul_dworkPi_pow_le (p := p) hn
    calc
      ‖a‖ ^ n * ‖(n.factorial : ℂ_[p])⁻¹‖
          = (‖(n.factorial : ℂ_[p])⁻¹‖ * ‖dworkPi p‖ ^ n) *
              (‖a‖ ^ n / ‖dworkPi p‖ ^ n) := by
            field_simp [hpi_ne]
      _ ≤ ‖dworkPi p‖ * (‖a‖ ^ n / ‖dworkPi p‖ ^ n) :=
            mul_le_mul_of_nonneg_right hstep (div_nonneg (pow_nonneg (norm_nonneg a) n)
              (pow_nonneg (norm_nonneg _) n))
  let E₁ : ℂ_[p]⟦X⟧ := (PowerSeries.exp ℂ_[p]).subst (PowerSeries.C c * PowerSeries.X)
  let E₃ : ℂ_[p]⟦X⟧ := (PowerSeries.exp ℂ_[p]).subst (PowerSeries.C (-c) * PowerSeries.X)
  let E₂ : ℂ_[p]⟦X⟧ := E₃.subst (PowerSeries.X ^ p : ℂ_[p]⟦X⟧)
  have hE₁ : E₁.IsRestricted 1 := hres_exp c hc
  have hE₃ : E₃.IsRestricted 1 := hres_exp (-c) (by simpa using hc)
  have hE₂ : E₂.IsRestricted 1 := isRestricted_subst_X_pow hE₃ hp.out.pos
  have hE₂_eq :
      E₂ = (PowerSeries.exp ℂ_[p]).subst (-(PowerSeries.C c * PowerSeries.X ^ p)) := by
    dsimp only [E₂, E₃]
    have hsub1 : PowerSeries.HasSubst (PowerSeries.C (-c) * PowerSeries.X : ℂ_[p]⟦X⟧) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hsub2 : PowerSeries.HasSubst (PowerSeries.X ^ p : ℂ_[p]⟦X⟧) :=
      PowerSeries.HasSubst.X_pow hp.out.ne_zero
    rw [PowerSeries.subst_comp_subst_apply hsub1 hsub2 (PowerSeries.exp ℂ_[p])]
    congr 1
    rw [PowerSeries.subst_mul hsub2, PowerSeries.subst_C, PowerSeries.subst_X hsub2,
      map_neg, neg_mul]
    rfl
  have hfac : (PowerSeries.exp ℂ_[p]).subst
      (PowerSeries.C c * (PowerSeries.X - PowerSeries.X ^ p)) = E₁ * E₂ := by
    rw [hE₂_eq, ← subst_exp_add (by simp) (by simp [hp.out.ne_zero])]
    congr 1; ring
  refine ⟨hfac ▸ MvPowerSeries.IsRestricted.mul hE₁ hE₂, ?_⟩
  have hE₂_ev : E₂.evalAt (1 : ℂ_[p]) = E₃.evalAt (1 : ℂ_[p]) := by
    simpa only [one_pow] using evalAt_subst_X_pow hE₃ hp.out.pos (x := (1 : ℂ_[p])) (by simp)
  have hE₁₃ : E₁ * E₃ = 1 := by
    dsimp only [E₁, E₃]
    rw [← subst_exp_add (by simp) (by simp)]
    have hsum : PowerSeries.C c * PowerSeries.X + PowerSeries.C (-c) * PowerSeries.X = 0 := by
      rw [map_neg, neg_mul, add_neg_cancel]
    rw [hsum, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
      map_one, map_one]
  rw [hfac, hE₁.evalAt_mul hE₂ (b := (1 : ℂ_[p])) (by simp), hE₂_ev,
    ← hE₁.evalAt_mul hE₃ (b := (1 : ℂ_[p])) (by simp), hE₁₃, PowerSeries.evalAt_one]

/-- The element `dworkZeta p = θ(1)` is a `p`-th root of unity in `ℂ_[p]`. -/
@[simp, grind =]
theorem dworkZeta_pow_p (p : ℕ) [hp : Fact p.Prime] : (dworkZeta p) ^ p = 1 := by
  have hpow_ser : (dworkTheta p) ^ p =
      (PowerSeries.exp ℂ_[p]).subst
        (PowerSeries.C ((p : ℂ_[p]) * dworkPi p) * (PowerSeries.X - PowerSeries.X ^ p)) := by
    dsimp only [dworkTheta]
    rw [← subst_exp_nsmul (by simp [hp.out.ne_zero]) p]
    congr 1
    rw [nsmul_eq_mul, ← map_natCast (PowerSeries.C (R := ℂ_[p])) p, ← mul_assoc, ← map_mul]
  have hc_lt : ‖(p : ℂ_[p]) * dworkPi p‖ < ‖dworkPi p‖ := by
    rw [norm_mul, show (p : ℂ_[p]) = ((p : ℚ) : ℂ_[p]) by simp,
      norm_ratCast_cp, Rat.cast_natCast, Padic.norm_p]
    exact mul_lt_of_lt_one_left (norm_dworkPi_pos p)
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt))
  have hev := (evalAt_one_exp_C_mul_X_sub_X_pow hc_lt).2
  rw [← hpow_ser, (evalAt_pow_of_isRestricted (isRestricted_dworkTheta p) p
    (x := (1 : ℂ_[p])) (by simp)).2] at hev
  exact hev

/-- The `p`-th root of unity `dworkZeta p = θ(1)` is nontrivial (`dworkZeta p ≠ 1`). -/
theorem dworkZeta_ne_one (p : ℕ) [hp : Fact p.Prime] : dworkZeta p ≠ 1 := by
  let Eπ : ℂ_[p]⟦X⟧ :=
    PowerSeries.rescale (dworkPi p) (PowerSeries.map (Rat.castHom ℂ_[p]) (artinHasse p))
  let F₂ : ℂ_[p]⟦X⟧ := (PowerSeries.exp ℂ_[p]).subst (dworkTailLog p)
  have hfac : dworkTheta p = Eπ * F₂ := dworkTheta_eq_mul_tail p
  have hE_norm : ∀ i, ‖PowerSeries.coeff i Eπ‖ ≤ ‖dworkPi p‖ ^ i := fun i ↦ by
    dsimp only [Eπ]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, norm_mul, norm_pow,
      show (Rat.castHom ℂ_[p]) (PowerSeries.coeff i (artinHasse p)) =
        ((PowerSeries.coeff i (artinHasse p) : ℚ) : ℂ_[p]) from rfl, norm_ratCast_cp]
    calc
      ‖dworkPi p‖ ^ i * ‖((PowerSeries.coeff i (artinHasse p) : ℚ) : ℚ_[p])‖
          ≤ ‖dworkPi p‖ ^ i * 1 :=
            mul_le_mul_of_nonneg_left (norm_coeff_artinHasse_le_one i)
              (pow_nonneg (norm_nonneg _) i)
      _ = ‖dworkPi p‖ ^ i := mul_one _
  have hF_norm : ∀ j, 1 ≤ j →
      ‖PowerSeries.coeff j F₂‖ ≤ ‖dworkPi p‖ * (dworkRadius p 1)⁻¹ := fun j hj ↦ by
    have hRj_pos : 0 < (dworkRadius p 1) ^ j := pow_pos (dworkRadius_pos 1) j
    have hR1_le : dworkRadius p 1 ≤ (dworkRadius p 1) ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ (one_lt_dworkRadius 1).le hj
    calc
      ‖PowerSeries.coeff j F₂‖ ≤ ‖dworkPi p‖ / (dworkRadius p 1) ^ j :=
        (le_div_iff₀ hRj_pos).mpr (norm_exp_dworkTailLog_mul_pow_le hj)
      _ ≤ ‖dworkPi p‖ / dworkRadius p 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (dworkRadius_pos 1) hR1_le
      _ = ‖dworkPi p‖ * (dworkRadius p 1)⁻¹ := div_eq_mul_inv _ _
  have hcoeff0 : PowerSeries.coeff 0 (dworkTheta p) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.constantCoeff_subst_exp (by simp [hp.out.ne_zero])
  have hcoeff1 : PowerSeries.coeff 1 (dworkTheta p) = dworkPi p := by
    dsimp only [dworkTheta]
    rw [coeff_subst_eq_sum _ _ (by simp [hp.out.ne_zero]) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hne : (1 : ℕ) ≠ p := hp.out.ne_one.symm
    simp [PowerSeries.coeff_exp, hne]
  let B : ℝ := max (‖dworkPi p‖ ^ 2) (‖dworkPi p‖ * (dworkRadius p 1)⁻¹)
  have hB_nonneg : 0 ≤ B := le_trans (sq_nonneg _) (le_max_left _ _)
  have hB_lt : B < ‖dworkPi p‖ := by
    refine max_lt ?_ ?_
    · rw [sq]
      exact mul_lt_of_lt_one_left (norm_dworkPi_pos p) (norm_dworkPi_lt_one p)
    · exact mul_lt_of_lt_one_right (norm_dworkPi_pos p)
        (inv_lt_one_of_one_lt₀ (one_lt_dworkRadius 1))
  have hge2 : ∀ n, 2 ≤ n → ‖PowerSeries.coeff n (dworkTheta p)‖ ≤ B := fun n hn ↦ by
    rw [hfac, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nonneg fun x hx ↦ ?_
    rcases x with ⟨a, b⟩
    have hsum : a + b = n := Finset.mem_antidiagonal.mp hx
    rw [norm_mul]
    rcases b with _ | j
    · have ha2 : 2 ≤ a := by omega
      have hF0 : PowerSeries.coeff 0 F₂ = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact PowerSeries.constantCoeff_subst_exp (constantCoeff_dworkTailLog p)
      rw [hF0, norm_one, mul_one]
      calc
        ‖PowerSeries.coeff a Eπ‖ ≤ ‖dworkPi p‖ ^ a := hE_norm a
        _ ≤ ‖dworkPi p‖ ^ 2 :=
              pow_le_pow_of_le_one (norm_nonneg _) (norm_dworkPi_lt_one p).le ha2
        _ ≤ B := le_max_left _ _
    · calc
        ‖PowerSeries.coeff a Eπ‖ * ‖PowerSeries.coeff (j + 1) F₂‖
            ≤ 1 * (‖dworkPi p‖ * (dworkRadius p 1)⁻¹) := by
              refine mul_le_mul ?_ (hF_norm (j + 1) (by omega)) (norm_nonneg _) zero_le_one
              exact (hE_norm a).trans (pow_le_one₀ (norm_nonneg _) (norm_dworkPi_lt_one p).le)
        _ = ‖dworkPi p‖ * (dworkRadius p 1)⁻¹ := one_mul _
        _ ≤ B := le_max_right _ _
  have hsum : HasSum (fun n ↦ PowerSeries.coeff n (dworkTheta p)) (dworkZeta p) := by
    have h := (isRestricted_dworkTheta p).hasSum_evalAt (b := (1 : ℂ_[p])) (by simp)
    simp only [one_pow, smul_eq_mul, mul_one] at h
    exact h
  have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ_[p]) else 0) 1 := hasSum_ite_eq 0 1
  have h1 : HasSum (fun n : ℕ ↦ if n = 1 then dworkPi p else 0) (dworkPi p) :=
    hasSum_ite_eq 1 (dworkPi p)
  have hrem := (hsum.sub h0).sub h1
  have hrem_norm : ‖dworkZeta p - 1 - dworkPi p‖ ≤ B := by
    refine norm_le_of_hasSum_norm_le hB_nonneg hrem fun n ↦ ?_
    rcases n with _ | _ | n
    · simp [hcoeff0, hB_nonneg]
    · simp [hcoeff1, hB_nonneg]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
        show n + 2 ≠ 1 by omega]
      exact hge2 (n + 2) (by omega)
  intro hzeta1
  rw [hzeta1, sub_self, zero_sub, norm_neg] at hrem_norm
  linarith

/-- No positive power `(dworkZeta p) ^ k` with `0 < k < p` equals `1`, so `dworkZeta p` has exact
multiplicative order `p`. -/
theorem dworkZeta_pow_ne_one {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    (dworkZeta p) ^ k ≠ 1 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  intro h1
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
    have hle : p ≤ k := Nat.le_of_dvd hk0 hdvd
    omega
  set u : ℕ := ((k : ZMod p)⁻¹).val
  have hku_zmod : ((k * u : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hk_ne]
  have hku_mod : (k * u) % p = 1 := by
    have hval := congrArg ZMod.val hku_zmod
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hmod_pow : ∀ n : ℕ, (dworkZeta p) ^ (n % p) = (dworkZeta p) ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, dworkZeta_pow_p, one_pow, one_mul]
  have hzeta1 : dworkZeta p = 1 := by
    calc
      dworkZeta p = (dworkZeta p) ^ 1 := (pow_one _).symm
      _ = (dworkZeta p) ^ ((k * u) % p) := by rw [hku_mod]
      _ = (dworkZeta p) ^ (k * u) := hmod_pow (k * u)
      _ = ((dworkZeta p) ^ k) ^ u := pow_mul _ k u
      _ = 1 ^ u := by rw [h1]
      _ = 1 := one_pow u
  exact dworkZeta_ne_one p hzeta1

private lemma norm_add_pow_p_sub_le_cp {p : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ ≤ (p : ℝ)⁻¹ := by
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hdiff : (x + y) ^ p - (x ^ p + y ^ p) =
      ∑ i ∈ (Finset.range p).erase 0, x ^ i * y ^ (p - i) * (p.choose i : ℂ_[p]) := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, mul_one,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.out.pos)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [hdiff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hinv_nonneg fun i hi ↦ ?_
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hilt : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    ‖x‖ ^ i * ‖y‖ ^ (p - i) * ‖(p.choose i : ℂ_[p])‖
        ≤ 1 * 1 * (p : ℝ)⁻¹ := by
          refine mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) hx)
            (pow_le_one₀ (norm_nonneg _) hy) (pow_nonneg (norm_nonneg _) _) zero_le_one)
            (norm_natCast_le_inv_p_of_dvd (hp.out.dvd_choose_self hi0 hilt))
            (norm_nonneg _) (by norm_num)
    _ = (p : ℝ)⁻¹ := by ring

private lemma norm_sum_pow_p_sub_le_cp {p : ℕ} [hp : Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∑ i ∈ s, f i) ^ p - ∑ i ∈ s, (f i) ^ p‖ ≤ (p : ℝ)⁻¹ := by
  classical
  have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  induction s using Finset.induction with
  | empty => simp [zero_pow hp.out.ne_zero, hinv_nonneg]
  | insert a s ha ih =>
    have ha1 : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ‖∑ i ∈ s, f i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsplit : (f a + ∑ i ∈ s, f i) ^ p - ((f a) ^ p + ∑ i ∈ s, (f i) ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - ((f a) ^ p + (∑ i ∈ s, f i) ^ p)) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, (f i) ^ p) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_add_pow_p_sub_le_cp ha1 hs1)
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_le_inv_p_of_norm_pow_p_sub_le {p : ℕ} [hp : Fact p.Prime] {z : ℂ_[p]}
    (hz1 : ‖z‖ < 1) (hzp : ‖z ^ p - z‖ ≤ (p : ℝ)⁻¹) :
    ‖z‖ ≤ (p : ℝ)⁻¹ := by
  by_contra hgt
  push Not at hgt
  have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) hgt
  have hzp_lt : ‖z ^ p‖ < ‖z‖ := by
    rw [norm_pow]
    have hsplit : ‖z‖ ^ p = ‖z‖ * ‖z‖ ^ (p - 1) := by
      rw [← pow_succ', show p - 1 + 1 = p by have := hp.out.pos; omega]
    rw [hsplit]
    exact mul_lt_of_lt_one_right hz_pos
      (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.sub_pos_of_lt hp.out.one_lt).ne')
  have hle : ‖z‖ ≤ max ‖z ^ p - z‖ ‖z ^ p‖ := by
    have hEq : z = -(z ^ p - z) + z ^ p := by ring
    conv_lhs => rw [hEq]
    simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max (-(z ^ p - z)) (z ^ p)
  have hmax_lt : max ‖z ^ p - z‖ ‖z ^ p‖ < ‖z‖ := max_lt (lt_of_le_of_lt hzp hgt) hzp_lt
  linarith

/-- Level-`1` Dwork splitting identity: for `1 ≤ r` and `y ∈ 𝔽_{p^r}`, the Frobenius orbit product
`∏_{i < r} θ(τ(y) ^ (p ^ i))` equals `ζ_p ^ (Tr_{𝔽_{p^r}/𝔽_p}(y))`. -/
theorem prod_dworkTheta_teichLift_eq {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    {y : ResField p} (hy : y ∈ finFieldRoots p r) :
    ∏ i ∈ Finset.range r, (dworkTheta p).evalAt ((teichLift p y : ℂ_[p]) ^ (p ^ i)) =
      (dworkZeta p) ^ (traceZMod p r y).val := by
  set t : ℂ_[p] := (teichLift p y : ℂ_[p])
  set m : ℕ := (traceZMod p r y).val
  have ht_le : ‖t‖ ≤ 1 := norm_teichLift_le_one y
  have ht_pow : t ^ (p ^ r) = t := congrArg Subtype.val (teichLift_pow_eq hr hy)
  set S : ℂ_[p] := ∑ i ∈ Finset.range r, t ^ (p ^ i)
  have hS_shift : ∑ i ∈ Finset.range r, (t ^ (p ^ i)) ^ p = S := by
    have h1 :
        ∑ i ∈ Finset.range r, (t ^ (p ^ i)) ^ p = ∑ i ∈ Finset.range r, t ^ (p ^ (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ]
    rw [h1]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    dsimp only [S]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, ht_pow, add_comm]
  set z : ℂ_[p] := S - (m : ℂ_[p])
  have hz_lt1 : ‖z‖ < 1 := by
    let zO : 𝓞_ℂ_[p] :=
      (∑ i ∈ Finset.range r, (teichLift p y) ^ (p ^ i)) - (m : 𝓞_ℂ_[p])
    have hzO_val : (zO : ℂ_[p]) = z := by
      change (algebraMap 𝓞_ℂ_[p] ℂ_[p]) zO = z
      simp only [zO, map_sub, map_sum, map_pow, map_natCast, z, S, t]
      rfl
    rw [← hzO_val, ← resMap_eq_zero_iff]
    simp only [zO, map_sub, map_sum, map_pow, map_natCast, resMap_teichLift hr hy]
    change frobSum p r y - ((traceZMod p r y).val : ResField p) = 0
    rw [cast_traceZMod hr hy, sub_self]
  have hzp_le : ‖z ^ p - z‖ ≤ (p : ℝ)⁻¹ := by
    have hS_norm : ‖S‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le
    have hm_norm : ‖(-(m : ℂ_[p]))‖ ≤ 1 := by
      rw [norm_neg]; simpa using norm_intCast_le_one_cp p (m : ℤ)
    have hS_p : ‖S ^ p - S‖ ≤ (p : ℝ)⁻¹ := by
      have h := norm_sum_pow_p_sub_le_cp (Finset.range r) (fun i ↦ t ^ (p ^ i)) fun i _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le
      rwa [hS_shift] at h
    have hm_p : ‖(-(m : ℂ_[p])) ^ p - (-(m : ℂ_[p]))‖ ≤ (p : ℝ)⁻¹ := by
      have hzmod : (((-(m : ℤ)) ^ p - (-(m : ℤ)) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_pow]
        set a : ZMod p := ((-(m : ℤ) : ℤ) : ZMod p)
        by_cases ha : a = 0
        · rw [ha, zero_pow hp.out.ne_zero, sub_self]
        · have h1 := ZMod.pow_card_sub_one_eq_one ha
          have hap : a ^ p = a := calc
            a ^ p = a ^ (p - 1 + 1) := congrArg (a ^ ·) (Nat.sub_add_cancel hp.out.pos).symm
            _ = a * a ^ (p - 1) := pow_succ' a (p - 1)
            _ = a := by rw [h1, mul_one]
          rw [hap, sub_self]
      have hdvd : (p : ℤ) ∣ (-(m : ℤ)) ^ p - (-(m : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzmod
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using
        norm_intCast_le_inv_p_of_dvd hdvd
    have hsplit : z ^ p - z =
        ((S + -(m : ℂ_[p])) ^ p - (S ^ p + (-(m : ℂ_[p])) ^ p)) +
          ((S ^ p - S) + ((-(m : ℂ_[p])) ^ p - (-(m : ℂ_[p])))) := by
      dsimp only [z]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_add_pow_p_sub_le_cp hS_norm hm_norm)
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hS_p hm_p)))
  have hz_le : ‖z‖ ≤ (p : ℝ)⁻¹ := norm_le_inv_p_of_norm_pow_p_sub_le hz_lt1 hzp_le
  have hc_lt : ‖dworkPi p * z‖ < ‖dworkPi p‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_dworkPi_pos p)
      (hz_le.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)))
  have hser : ∏ i ∈ Finset.range r, PowerSeries.rescale (t ^ (p ^ i)) (dworkTheta p) =
      (dworkTheta p) ^ m *
        (PowerSeries.exp ℂ_[p]).subst
          (PowerSeries.C (dworkPi p * z) * (PowerSeries.X - PowerSeries.X ^ p)) := by
    have hresc_each : ∀ i ∈ Finset.range r,
        PowerSeries.rescale (t ^ (p ^ i)) (dworkTheta p) =
          (PowerSeries.exp ℂ_[p]).subst
            (PowerSeries.C (dworkPi p) *
              (PowerSeries.C (t ^ (p ^ i)) * PowerSeries.X -
                PowerSeries.C ((t ^ (p ^ i)) ^ p) * PowerSeries.X ^ p)) := fun i _ ↦ by
      dsimp only [dworkTheta]
      rw [rescale_subst (t ^ (p ^ i)) (PowerSeries.exp ℂ_[p]) _ (by simp [hp.out.ne_zero])]
      congr 1
      ext k
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      rcases eq_or_ne k 1 with rfl | hk1
      · have hne : (1 : ℕ) ≠ p := hp.out.ne_one.symm
        simp only [↓reduceIte, hne, sub_zero, pow_one, mul_one, mul_zero]
        ring
      · rcases eq_or_ne k p with rfl | hkp
        · simp only [hk1, ↓reduceIte, zero_sub, mul_neg, mul_one, mul_zero]
          ring
        · simp only [hk1, hkp, ↓reduceIte, sub_self, mul_zero]
    rw [Finset.prod_congr rfl hresc_each,
      ← subst_exp_sum _ _ (fun _ _ ↦ by simp [hp.out.ne_zero])]
    have hsum_arg : ∑ i ∈ Finset.range r,
        PowerSeries.C (dworkPi p) *
          (PowerSeries.C (t ^ (p ^ i)) * PowerSeries.X -
            PowerSeries.C ((t ^ (p ^ i)) ^ p) * PowerSeries.X ^ p) =
        PowerSeries.C (dworkPi p * S) * (PowerSeries.X - PowerSeries.X ^ p) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← map_sum, ← map_sum, hS_shift, ← mul_sub, ← mul_assoc, ← map_mul]
    rw [hsum_arg]
    dsimp only [dworkTheta]
    rw [← subst_exp_nsmul (by simp [hp.out.ne_zero]) m,
      ← subst_exp_add (by simp [hp.out.ne_zero]) (by simp [hp.out.ne_zero])]
    congr 1
    rw [nsmul_eq_mul, ← map_natCast (PowerSeries.C (R := ℂ_[p])) m, ← mul_assoc, ← map_mul,
      ← add_mul, ← map_add]
    congr 2
    dsimp only [z]; ring
  have hres_each : ∀ i ∈ Finset.range r,
      (PowerSeries.rescale (t ^ (p ^ i)) (dworkTheta p)).IsRestricted 1 := fun i _ ↦ by
    have hnorm : ‖t ^ (p ^ i)‖ * 1 ≤ 1 := by
      rw [mul_one, norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le
    refine (TauCeti.PowerSeries.isRestricted_of_abs_le (isRestricted_dworkTheta p) ?_).rescale
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) zero_le_one), abs_one]
    exact hnorm
  have hLHS := (evalAt_prod_of_isRestricted (Finset.range r)
    (fun i ↦ PowerSeries.rescale (t ^ (p ^ i)) (dworkTheta p)) hres_each (x := (1 : ℂ_[p]))
    (by simp)).2
  have hLHS' :
      (∏ i ∈ Finset.range r, PowerSeries.rescale (t ^ (p ^ i)) (dworkTheta p)).evalAt
          (1 : ℂ_[p]) =
        ∏ i ∈ Finset.range r, (dworkTheta p).evalAt (t ^ (p ^ i)) := by
    rw [hLHS]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.evalAt_rescale, smul_eq_mul, mul_one]
  have hpow_res := evalAt_pow_of_isRestricted (isRestricted_dworkTheta p) m (x := (1 : ℂ_[p]))
    (by simp)
  have hcor := evalAt_one_exp_C_mul_X_sub_X_pow hc_lt
  have hRHS := hpow_res.1.evalAt_mul hcor.1 (b := (1 : ℂ_[p])) (by simp)
  rw [hpow_res.2, hcor.2, mul_one] at hRHS
  rw [← hLHS', hser, hRHS]
  rfl

/-- Level-`a` Dwork splitting series `θ_a(X) = ∏_{i < a} θ(X ^ (p ^ i)) ∈ ℂ_[p]⟦X⟧`. -/
noncomputable def dworkThetaPow (p a : ℕ) [Fact p.Prime] : ℂ_[p]⟦X⟧ :=
  ∏ i ∈ Finset.range a, (dworkTheta p).subst (PowerSeries.X ^ (p ^ i) : ℂ_[p]⟦X⟧)

/-- Overconvergence decay bound `‖coeff_n(θ_a)‖ * R_a ^ n ≤ 1` for the level-`a` Dwork splitting
series `dworkThetaPow p a`. -/
theorem dworkThetaPow_decay {p a : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖PowerSeries.coeff n (dworkThetaPow p a)‖ * (dworkRadius p a) ^ n ≤ 1 := by
  dsimp only [dworkThetaPow]
  refine norm_coeff_mul_pow_prod_le (Finset.range a) _ (dworkRadius_pos a).le (fun i hi k ↦ ?_) n
  rw [Finset.mem_range] at hi
  rw [PowerSeries.coeff_subst_X_pow (pow_ne_zero i hp.out.ne_zero)]
  split_ifs with hdvd
  · have hrad_le : (dworkRadius p a) ^ (p ^ i) ≤ dworkRadius p 1 := by
      dsimp only [dworkRadius]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.out.one_lt.le
      rw [pow_one, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have hle_nat : p ^ (i + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.out.pos (by omega)
      have hle_r : ((p ^ i : ℕ) : ℝ) * (p : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
        exact_mod_cast (by rwa [← pow_succ])
      have hden1_pos : (0 : ℝ) < ((p * p ^ a : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hp.out.pos (pow_pos hp.out.pos a))
      have hden2_pos : (0 : ℝ) < ((p * p : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hp.out.pos hp.out.pos)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden1_pos hden2_pos]
      have hpm1_nn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have heq1 : ((p * p : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
      have heq2 : ((p * p ^ a : ℕ) : ℝ) = (p : ℝ) * ((p ^ a : ℕ) : ℝ) := by
        push_cast; ring
      rw [heq1, heq2]
      calc
        ((p - 1 : ℕ) : ℝ) * ((p ^ i : ℕ) : ℝ) * ((p : ℝ) * (p : ℝ))
            = (((p - 1 : ℕ) : ℝ) * (p : ℝ)) * (((p ^ i : ℕ) : ℝ) * (p : ℝ)) := by ring
        _ ≤ (((p - 1 : ℕ) : ℝ) * (p : ℝ)) * ((p ^ a : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hle_r (mul_nonneg hpm1_nn hp_pos.le)
        _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ) * ((p ^ a : ℕ) : ℝ)) := by ring
    have hpow_eq : (dworkRadius p a) ^ k = ((dworkRadius p a) ^ (p ^ i)) ^ (k / p ^ i) := by
      rw [← pow_mul, Nat.mul_div_cancel' hdvd]
    rw [Algebra.algebraMap_self, RingHom.id_apply, hpow_eq]
    calc
      ‖PowerSeries.coeff (k / p ^ i) (dworkTheta p)‖ *
          ((dworkRadius p a) ^ (p ^ i)) ^ (k / p ^ i)
          ≤ ‖PowerSeries.coeff (k / p ^ i) (dworkTheta p)‖ *
              (dworkRadius p 1) ^ (k / p ^ i) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (pow_nonneg (dworkRadius_pos a).le _) hrad_le _) (norm_nonneg _)
      _ ≤ 1 := dworkTheta_decay p (k / p ^ i)
  · simp

/-- The level-`a` Dwork splitting series `dworkThetaPow p a` is restricted on the closed unit
disc. -/
theorem isRestricted_dworkThetaPow (p a : ℕ) [Fact p.Prime] :
    (dworkThetaPow p a).IsRestricted 1 :=
  isRestricted_one_of_decay (one_lt_dworkRadius a) dworkThetaPow_decay

/-- Evaluation of `dworkThetaPow p a` at any `x ∈ ℂ_[p]` with `‖x‖ ≤ 1` factors as the product
`∏_{i < a} θ(x ^ (p ^ i))`. -/
theorem evalAt_dworkThetaPow {p a : ℕ} [hp : Fact p.Prime] {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    (dworkThetaPow p a).evalAt x =
      ∏ i ∈ Finset.range a, (dworkTheta p).evalAt (x ^ (p ^ i)) := by
  have hres : ∀ i ∈ Finset.range a,
      PowerSeries.IsRestricted 1
        ((dworkTheta p).subst (PowerSeries.X ^ (p ^ i) : ℂ_[p]⟦X⟧)) := fun i _ ↦
    isRestricted_subst_X_pow (isRestricted_dworkTheta p) (Nat.one_le_pow i p hp.out.pos)
  rw [dworkThetaPow, (evalAt_prod_of_isRestricted (Finset.range a) _ hres hx).2]
  exact Finset.prod_congr rfl fun i _ ↦
    evalAt_subst_X_pow (isRestricted_dworkTheta p) (Nat.one_le_pow i p hp.out.pos) hx

/-- Level-`a` Dwork splitting identity: for `1 ≤ a`, `1 ≤ m`, and `y ∈ 𝔽_{p^(a*m)}`, the
`q`-Frobenius orbit product `∏_{j < m} θ_a(τ(y) ^ (q ^ j))` (`q = p ^ a`) equals
`ζ_p ^ (Tr_{𝔽_{p^(a*m)}/𝔽_p}(y))`. -/
theorem prod_dworkThetaPow_teichLift_eq {p a m : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hm : 1 ≤ m) {y : ResField p} (hy : y ∈ finFieldRoots p (a * m)) :
    ∏ j ∈ Finset.range m,
        (dworkThetaPow p a).evalAt ((teichLift p y : ℂ_[p]) ^ ((p ^ a) ^ j)) =
      (dworkZeta p) ^ (traceZMod p (a * m) y).val := by
  set t : ℂ_[p] := (teichLift p y : ℂ_[p])
  have ht_le : ‖t‖ ≤ 1 := norm_teichLift_le_one y
  have hstep : ∀ j ∈ Finset.range m,
      (dworkThetaPow p a).evalAt (t ^ ((p ^ a) ^ j)) =
        ∏ i ∈ Finset.range a, (dworkTheta p).evalAt (t ^ (p ^ (a * j + i))) := fun j _ ↦ by
    have hj_le : ‖t ^ ((p ^ a) ^ j)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht_le
    rw [evalAt_dworkThetaPow hj_le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
  rw [Finset.prod_congr rfl hstep]
  have hprod_eq :
      (∏ j ∈ Finset.range m,
          ∏ i ∈ Finset.range a, (dworkTheta p).evalAt (t ^ (p ^ (a * j + i)))) =
        ∏ k ∈ Finset.range (a * m), (dworkTheta p).evalAt (t ^ (p ^ k)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ ↦ a * x.1 + x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_range]
      nlinarith
    · intro x hx y hy heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx hy
      have h1 : x.1 = y.1 := by
        have hx' := congrArg (· / a) heq
        have hda : (a * x.1 + x.2) / a = x.1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx.2, add_zero]
        have hdb : (a * y.1 + y.2) / a = y.1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy.2, add_zero]
        rwa [hda, hdb] at hx'
      have h2 : x.2 = y.2 := by rw [h1] at heq; omega
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨k / a, k % a⟩, ?_, Nat.div_add_mod k a⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hk),
        Nat.mod_lt k (by omega)⟩
    · intro _ _; rfl
  rw [hprod_eq]
  exact prod_dworkTheta_teichLift_eq (Nat.mul_pos ha hm) hy

/-- The `ℂ_[p]`-valued additive character `ψ_r(y) = ζ_p ^ (Tr_{𝔽_{p^r}/𝔽_p}(y))` on `ResField p`
(nontrivial on `finFieldRoots p r` for `1 ≤ r`). -/
noncomputable def dworkChar (p r : ℕ) [Fact p.Prime] (y : ResField p) : ℂ_[p] :=
  (dworkZeta p) ^ (traceZMod p r y).val

/-- For `1 ≤ r`, the Dwork additive character satisfies `ψ_r(0) = 1`. -/
@[simp, grind =]
theorem dworkChar_zero {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) : dworkChar p r 0 = 1 := by
  rw [dworkChar, traceZMod_zero hr, ZMod.val_zero, pow_zero]

/-- For `1 ≤ r`, the Dwork character `dworkChar p r` is multiplicative on sums in
`finFieldRoots p r`. -/
theorem dworkChar_add {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) {x y : ResField p}
    (hx : x ∈ finFieldRoots p r) (hy : y ∈ finFieldRoots p r) :
    dworkChar p r (x + y) = dworkChar p r x * dworkChar p r y := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  rw [dworkChar, dworkChar, dworkChar, traceZMod_add hr hx hy, ZMod.val_add, ← pow_add]
  have hmod_pow : ∀ n : ℕ, (dworkZeta p) ^ (n % p) = (dworkZeta p) ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, dworkZeta_pow_p, one_pow, one_mul]
  exact hmod_pow _

/-- For `1 ≤ r`, the Dwork character `dworkChar p r` sends finite sums in `finFieldRoots p r` to
products. -/
theorem dworkChar_sum {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {ι : Type*} (s : Finset ι)
    (f : ι → ResField p) (hf : ∀ i ∈ s, f i ∈ finFieldRoots p r) :
    dworkChar p r (∑ i ∈ s, f i) = ∏ i ∈ s, dworkChar p r (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dworkChar_zero hr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      dworkChar_add hr (hf a (Finset.mem_insert_self a s))
        (sum_mem_finFieldRoots hr s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Orthogonality of the nontrivial additive character `dworkChar p r`: its sum over
`finFieldRoots p r` vanishes for every `1 ≤ r`. -/
theorem sum_dworkChar_finFieldRoots {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r) :
    ∑ y ∈ finFieldRoots p r, dworkChar p r y = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨y₀, hy₀, htr₀⟩ := exists_traceZMod_ne_zero (p := p) hr
  have hval_pos : 0 < (traceZMod p r y₀).val := by
    by_contra h0
    have hv0 : (traceZMod p r y₀).val = 0 := by omega
    exact htr₀ (ZMod.val_injective p (by simpa using hv0))
  have hchar_ne : dworkChar p r y₀ ≠ 1 :=
    dworkZeta_pow_ne_one hval_pos (traceZMod p r y₀).val_lt
  set S : ℂ_[p] := ∑ y ∈ finFieldRoots p r, dworkChar p r y
  have hmul : dworkChar p r y₀ * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have h1 : ∑ y ∈ finFieldRoots p r, dworkChar p r y₀ * dworkChar p r y =
        ∑ y ∈ finFieldRoots p r, dworkChar p r (y₀ + y) :=
      Finset.sum_congr rfl fun y hy ↦ (dworkChar_add hr hy₀ hy).symm
    rw [h1]
    refine Finset.sum_bij (fun y _ ↦ y₀ + y) ?_ ?_ ?_ ?_
    · intro y hy; exact add_mem_finFieldRoots hr hy₀ hy
    · intro a _ b _ hab; exact add_left_cancel hab
    · intro y hy
      refine ⟨y + (-y₀), add_mem_finFieldRoots hr hy (neg_mem_finFieldRoots hr hy₀), ?_⟩
      ring
    · intro _ _; rfl
  have hsub : (dworkChar p r y₀ - 1) * S = 0 := by rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hchar_ne)

/-- For `1 ≤ r`, summing `dworkChar p r (x * 0)` over `x ∈ finFieldUnits p r` yields `p ^ r - 1`. -/
theorem sum_dworkChar_mul_units_zero {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    ∑ x ∈ finFieldUnits p r, dworkChar p r (x * 0) = ((p ^ r - 1 : ℕ) : ℂ_[p]) := by
  simp only [mul_zero, dworkChar_zero hr, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_finFieldUnits hr]

/-- For `1 ≤ r` and nonzero `a ∈ finFieldRoots p r`, summing `dworkChar p r (x * a)` over
`x ∈ finFieldUnits p r` equals `-1`. -/
theorem sum_dworkChar_mul_units_ne_zero {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    {a : ResField p} (ha : a ∈ finFieldRoots p r) (ha0 : a ≠ 0) :
    ∑ x ∈ finFieldUnits p r, dworkChar p r (x * a) = -1 := by
  classical
  have h0 : (0 : ResField p) ∈ finFieldRoots p r := zero_mem_finFieldRoots hr
  have hfull : ∑ x ∈ finFieldRoots p r, dworkChar p r (x * a) = 0 := by
    have ha_inv : a⁻¹ ∈ finFieldRoots p r :=
      finFieldUnits_subset_roots (inv_mem_finFieldUnits hr
        (Finset.mem_erase.mpr ⟨ha0, ha⟩))
    rw [← sum_dworkChar_finFieldRoots (p := p) hr]
    refine Finset.sum_bij (fun x _ ↦ x * a) ?_ ?_ ?_ ?_
    · intro x hx; exact mul_mem_finFieldRoots hr hx ha
    · intro x₁ _ x₂ _ h; exact mul_right_cancel₀ ha0 h
    · intro y hy
      refine ⟨y * a⁻¹, mul_mem_finFieldRoots hr hy ha_inv, ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    · intro _ _; rfl
  have hsplit : ∑ x ∈ finFieldRoots p r, dworkChar p r (x * a) =
      dworkChar p r (0 * a) + ∑ x ∈ finFieldUnits p r, dworkChar p r (x * a) :=
    (Finset.add_sum_erase _ _ h0).symm
  rw [hfull, zero_mul, dworkChar_zero hr] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit.symm

/-- Concrete (under standard Lean axioms) nontriviality witness at `p = 2`: the level-`1`
overconvergence radius is
`2 ^ (1 / 4) > 1`, `dworkZeta 2 = -1`, and `dworkChar 2 1` takes both values `1` and `-1`. -/
theorem dworkSplitting_prime_two_witness :
    dworkRadius 2 1 = (2 : ℝ) ^ ((1 : ℝ) / 4) ∧ 1 < dworkRadius 2 1 ∧
      dworkZeta 2 = -1 ∧ dworkChar 2 1 0 = 1 ∧ dworkChar 2 1 1 = -1 := by
  have hzeta : dworkZeta 2 = -1 :=
    (sq_eq_one_iff.mp (dworkZeta_pow_p 2)).resolve_left (dworkZeta_ne_one 2)
  have h1_unit : (1 : ResField 2) ∈ finFieldUnits 2 1 :=
    mem_finFieldUnits_iff_ne_zero.mpr ⟨one_ne_zero, one_mem_finFieldRoots le_rfl⟩
  have hunits : finFieldUnits 2 1 = {1} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (card_finFieldUnits (p := 2) (r := 1) le_rfl)
    rw [hx] at h1_unit ⊢
    rw [Finset.mem_singleton.mp h1_unit]
  have hchar1 : dworkChar 2 1 1 = -1 := by
    have hsum := sum_dworkChar_mul_units_ne_zero (p := 2) (r := 1) le_rfl
      (one_mem_finFieldRoots le_rfl) one_ne_zero
    rwa [hunits, Finset.sum_singleton, mul_one] at hsum
  exact ⟨by dsimp only [dworkRadius]; norm_num, one_lt_dworkRadius 1, hzeta,
    dworkChar_zero le_rfl, hchar1⟩

end AlgebraicGeometry.Dwork
