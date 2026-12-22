module

public import PaperLib.NumberTheory.Denumerant.Binner

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Popoviciu's Two-Variable Denumerant Theorem and Coprime Modular Residue Sums

This module proves **Popoviciu's theorem** giving the closed-form evaluation of the two-variable
denumerant `Nat.denumerant ![a, b] (n : ℤ)` in both rational modular-residue form
(`Nat.denumerant_pair_eq_popoviciu_rat`) and real fractional-part form
(`Nat.denumerant_pair_eq_popoviciu`), together with the non-divisibility vanishing criterion
(`Nat.denumerant_pair_eq_zero_of_not_dvd`), complete and partial coprime modular residue sum
identities (`Int.sum_emod_coprime_period`, `Int.sum_emod_coprime_period_rat`,
`Int.sum_emod_coprime_partial_bounds`), and concrete numerical evaluations.

## Main declarations

- `Nat.denumerant_pair_eq_zero_of_not_dvd`: if `¬ Nat.gcd a b ∣ n`, then
  `Nat.denumerant ![a, b] (n : ℤ) = 0`.
- `Nat.denumerant_pair_eq_popoviciu_rat`: rational modular-residue form of Popoviciu's theorem
  for `Nat.denumerant ![a, b] (n : ℤ)` when `Nat.gcd a b ∣ n`.
- `Nat.denumerant_pair_eq_popoviciu`: real fractional-part form of Popoviciu's theorem.
- `Nat.exists_popoviciu_inverses`: Bézout existence of the modular inverses `β` and `α`.
- `Int.sum_emod_coprime_period`, `Int.sum_emod_coprime_period_rat`: exact full-period sums
  `∑ i ∈ Finset.range m, ((k + i * s) % m)` when `IsCoprime s (m : ℤ)` and `0 < m`.
- `Int.sum_emod_coprime_partial_bounds`: tight rational lower and upper bounds on partial sums
  `∑ i ∈ Finset.range (r + 1), ((k + i * s) % m)` for `r < m`.
- `Nat.denumerant_two_three_five`, `Nat.denumerant_two_four_three`,
  `Nat.denumerant_six_ten_fifteen_thirty`, `Nat.denumerant_six_ten_fifteen_twenty_nine`:
  concrete numerical evaluations.

## References

* Max Aldrich, Daniel Gulbrandsen, Clara Keddy, *Enumerating Integral Points on Triangles in
  $\mathbb{R}^3$*, arXiv:2610.20899 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Popoviciu's two-variable denumerant theorem -/

namespace Nat

/-- Non-divisibility criterion: if `¬ Nat.gcd a b ∣ n`, then
`Nat.denumerant ![a, b] (n : ℤ) = 0` (without positivity assumptions on `a` or `b`). -/
theorem denumerant_pair_eq_zero_of_not_dvd {a b n : ℕ}
    (hnd : ¬ Nat.gcd a b ∣ n) : Nat.denumerant ![a, b] (n : ℤ) = 0 := by
  rw [denumerant_eq_natCard]
  have hempty : IsEmpty {x : Fin 2 → ℕ // ∑ i, (![a, b] i : ℤ) * (x i : ℤ) = (n : ℤ)} :=
    ⟨fun ⟨x, hx⟩ ↦ by
      have hx_z : (a : ℤ) * x 0 + (b : ℤ) * x 1 = n := by
        simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hx
      have hx' : a * x 0 + b * x 1 = n := by exact_mod_cast hx_z
      exact hnd (hx' ▸ dvd_add ((Nat.gcd_dvd_left a b).mul_right (x 0))
        ((Nat.gcd_dvd_right a b).mul_right (x 1)))⟩
  exact @Nat.card_of_isEmpty _ hempty

private lemma popoviciu_coord_mod {u v : ℕ} (hv : 0 < v) {u' : ℤ}
    (hu' : u' * (u : ℤ) ≡ 1 [ZMOD (v : ℤ)]) {x y n : ℕ}
    (hxy : (u : ℤ) * x + (v : ℤ) * y = n) :
    (v : ℤ) ∣ ((x : ℤ) - (u' * (n : ℤ)) % (v : ℤ)) ∧
      0 ≤ (x : ℤ) - (u' * (n : ℤ)) % (v : ℤ) := by
  have hv_pos : (0 : ℤ) < v := by exact_mod_cast hv
  have hcong : (u : ℤ) * x ≡ (n : ℤ) [ZMOD (v : ℤ)] := Int.modEq_iff_dvd.mpr <| by
    have : (n : ℤ) - (u : ℤ) * x = (v : ℤ) * y := by linarith
    rw [this]
    exact dvd_mul_right (v : ℤ) (y : ℤ)
  have hx_cong : (x : ℤ) ≡ (u' * (n : ℤ)) % (v : ℤ) [ZMOD (v : ℤ)] := by
    have h1 : (x : ℤ) = 1 * (x : ℤ) := (one_mul _).symm
    have h2 : (1 : ℤ) * (x : ℤ) ≡ (u' * (u : ℤ)) * (x : ℤ) [ZMOD (v : ℤ)] :=
      Int.ModEq.mul_right _ hu'.symm
    have h3 : (u' * (u : ℤ)) * (x : ℤ) = u' * ((u : ℤ) * x) := by ring
    have h4 : u' * ((u : ℤ) * x) ≡ u' * (n : ℤ) [ZMOD (v : ℤ)] := Int.ModEq.mul_left _ hcong
    have h5 : u' * (n : ℤ) ≡ (u' * (n : ℤ)) % (v : ℤ) [ZMOD (v : ℤ)] := (Int.mod_modEq _ _).symm
    rw [h1]
    exact h2.trans (h3 ▸ h4.trans h5)
  have hdvd : (v : ℤ) ∣ (x : ℤ) - (u' * (n : ℤ)) % (v : ℤ) := Int.modEq_iff_dvd.mp hx_cong.symm
  have hmod_lt : (u' * (n : ℤ)) % (v : ℤ) < v := Int.emod_lt_of_pos _ hv_pos
  have hnonneg : 0 ≤ (x : ℤ) - (u' * (n : ℤ)) % (v : ℤ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq⟩ := hdvd
    have hq_neg : q ≤ -1 := by nlinarith
    have hge : (x : ℤ) - (u' * (n : ℤ)) % (v : ℤ) ≤ -v := by nlinarith
    linarith [Int.natCast_nonneg x]
  exact ⟨hdvd, hnonneg⟩

private lemma popoviciu_coprime_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (n : ℕ) {β α : ℤ}
    (hβ : β * (b : ℤ) ≡ 1 [ZMOD (a : ℤ)]) (hα : α * (a : ℤ) ≡ 1 [ZMOD (b : ℤ)]) :
    (Nat.denumerant ![a, b] (n : ℤ) : ℚ) =
      (n : ℚ) / ((a * b : ℕ) : ℚ) -
        (((β * (n : ℤ)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) -
        (((α * (n : ℤ)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) + 1 := by
  have ha_pos : (0 : ℤ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℤ) < b := by exact_mod_cast hb
  have hab_pos : (0 : ℤ) < (a * b : ℕ) := by exact_mod_cast Nat.mul_pos ha hb
  let x₀ : ℤ := (α * (n : ℤ)) % (b : ℤ)
  let y₀ : ℤ := (β * (n : ℤ)) % (a : ℤ)
  have hx₀_ge : 0 ≤ x₀ := Int.emod_nonneg _ hb_pos.ne'
  have hx₀_lt : x₀ < b := Int.emod_lt_of_pos _ hb_pos
  have hy₀_ge : 0 ≤ y₀ := Int.emod_nonneg _ ha_pos.ne'
  have hy₀_lt : y₀ < a := Int.emod_lt_of_pos _ ha_pos
  have ha_dvd : (a : ℤ) ∣ (n : ℤ) - a * x₀ - b * y₀ := by
    have hy_mod : y₀ ≡ β * (n : ℤ) [ZMOD (a : ℤ)] := Int.mod_modEq _ _
    have hby : (b : ℤ) * y₀ ≡ (n : ℤ) [ZMOD (a : ℤ)] := by
      calc (b : ℤ) * y₀ ≡ (b : ℤ) * (β * (n : ℤ)) [ZMOD (a : ℤ)] := Int.ModEq.mul_left _ hy_mod
        _ = (β * (b : ℤ)) * (n : ℤ) := by ring
        _ ≡ 1 * (n : ℤ) [ZMOD (a : ℤ)] := Int.ModEq.mul_right _ hβ
        _ = (n : ℤ) := one_mul _
    have hsub : (a : ℤ) ∣ (n : ℤ) - (b : ℤ) * y₀ := Int.modEq_iff_dvd.mp hby
    have heq : (n : ℤ) - a * x₀ - b * y₀ = ((n : ℤ) - (b : ℤ) * y₀) - (a : ℤ) * x₀ := by ring
    rw [heq]
    exact Int.dvd_sub hsub (dvd_mul_right (a : ℤ) x₀)
  have hb_dvd : (b : ℤ) ∣ (n : ℤ) - a * x₀ - b * y₀ := by
    have hx_mod : x₀ ≡ α * (n : ℤ) [ZMOD (b : ℤ)] := Int.mod_modEq _ _
    have hax : (a : ℤ) * x₀ ≡ (n : ℤ) [ZMOD (b : ℤ)] := by
      calc (a : ℤ) * x₀ ≡ (a : ℤ) * (α * (n : ℤ)) [ZMOD (b : ℤ)] := Int.ModEq.mul_left _ hx_mod
        _ = (α * (a : ℤ)) * (n : ℤ) := by ring
        _ ≡ 1 * (n : ℤ) [ZMOD (b : ℤ)] := Int.ModEq.mul_right _ hα
        _ = (n : ℤ) := one_mul _
    have hsub : (b : ℤ) ∣ (n : ℤ) - (a : ℤ) * x₀ := Int.modEq_iff_dvd.mp hax
    have heq : (n : ℤ) - a * x₀ - b * y₀ = ((n : ℤ) - (a : ℤ) * x₀) - (b : ℤ) * y₀ := by ring
    rw [heq]
    exact Int.dvd_sub hsub (dvd_mul_right (b : ℤ) y₀)
  have hab_dvd : ((a * b : ℕ) : ℤ) ∣ (n : ℤ) - a * x₀ - b * y₀ := by
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa)).mul_dvd ha_dvd hb_dvd
  let k : ℤ := ((n : ℤ) - a * x₀ - b * y₀) / ((a * b : ℕ) : ℤ)
  have hk_mul : ((a * b : ℕ) : ℤ) * k = (n : ℤ) - a * x₀ - b * y₀ := Int.mul_ediv_cancel' hab_dvd
  have hk_ge : -1 ≤ k := by
    have hbound : -2 * ((a * b : ℕ) : ℤ) < ((a * b : ℕ) : ℤ) * k := by
      rw [hk_mul]
      have hx_le : x₀ ≤ (b : ℤ) - 1 := by omega
      have hy_le : y₀ ≤ (a : ℤ) - 1 := by omega
      push_cast
      nlinarith
    have hlt : -2 < k := by nlinarith
    omega
  have hden_int : ((Nat.denumerant ![a, b] (n : ℤ) : ℕ) : ℤ) = k + 1 := by
    by_cases hk : k < 0
    · have hk_eq : k = -1 := by omega
      have hempty : IsEmpty {p : Fin 2 → ℕ // ∑ i, (![a, b] i : ℤ) * (p i : ℤ) = (n : ℤ)} :=
        ⟨fun ⟨p, hp⟩ ↦ by
          have hp_int : (a : ℤ) * p 0 + (b : ℤ) * p 1 = n := by
            simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hp
          have h1 := popoviciu_coord_mod hb hα hp_int
          have hp_int2 : (b : ℤ) * p 1 + (a : ℤ) * p 0 = n := by linarith
          have h2 := popoviciu_coord_mod ha hβ hp_int2
          let u : ℤ := ((p 0 : ℤ) - x₀) / b
          let v : ℤ := ((p 1 : ℤ) - y₀) / a
          have hu_nonneg : 0 ≤ u := Int.ediv_nonneg h1.2 hb_pos.le
          have hv_nonneg : 0 ≤ v := Int.ediv_nonneg h2.2 ha_pos.le
          have hu_mul : (b : ℤ) * u = (p 0 : ℤ) - x₀ := Int.mul_ediv_cancel' h1.1
          have hv_mul : (a : ℤ) * v = (p 1 : ℤ) - y₀ := Int.mul_ediv_cancel' h2.1
          have huv : ((a * b : ℕ) : ℤ) * (u + v) = ((a * b : ℕ) : ℤ) * k := by
            rw [hk_mul]
            calc ((a * b : ℕ) : ℤ) * (u + v)
                = (a : ℤ) * ((b : ℤ) * u) + (b : ℤ) * ((a : ℤ) * v) := by push_cast; ring
              _ = (a : ℤ) * ((p 0 : ℤ) - x₀) + (b : ℤ) * ((p 1 : ℤ) - y₀) := by rw [hu_mul, hv_mul]
              _ = (n : ℤ) - a * x₀ - b * y₀ := by linarith
          have huv_eq : u + v = k := mul_left_cancel₀ hab_pos.ne' huv
          omega⟩
      rw [denumerant_eq_natCard, @Nat.card_of_isEmpty _ hempty, Nat.cast_zero, hk_eq]
      ring
    · have hk_nonneg : 0 ≤ k := le_of_not_gt hk
      let e : {p : Fin 2 → ℕ // ∑ i, (![a, b] i : ℤ) * (p i : ℤ) = (n : ℤ)} ≃
          Fin (k.toNat + 1) :=
        { toFun := fun p ↦
            have hp_int : (a : ℤ) * p.val 0 + (b : ℤ) * p.val 1 = n := by
              simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using p.property
            have h1 := popoviciu_coord_mod hb hα hp_int
            have hp_int2 : (b : ℤ) * p.val 1 + (a : ℤ) * p.val 0 = n := by linarith
            have h2 := popoviciu_coord_mod ha hβ hp_int2
            let u : ℤ := ((p.val 0 : ℤ) - x₀) / b
            let v : ℤ := ((p.val 1 : ℤ) - y₀) / a
            have hu_nonneg : 0 ≤ u := Int.ediv_nonneg h1.2 hb_pos.le
            have hv_nonneg : 0 ≤ v := Int.ediv_nonneg h2.2 ha_pos.le
            have huv : ((a * b : ℕ) : ℤ) * (u + v) = ((a * b : ℕ) : ℤ) * k := by
              rw [hk_mul]
              calc ((a * b : ℕ) : ℤ) * (u + v)
                  = (a : ℤ) * ((b : ℤ) * u) + (b : ℤ) * ((a : ℤ) * v) := by push_cast; ring
                _ = (a : ℤ) * ((p.val 0 : ℤ) - x₀) + (b : ℤ) * ((p.val 1 : ℤ) - y₀) := by
                    rw [Int.mul_ediv_cancel' h1.1, Int.mul_ediv_cancel' h2.1]
                _ = (n : ℤ) - a * x₀ - b * y₀ := by linarith
            have huv_eq : u + v = k := mul_left_cancel₀ hab_pos.ne' huv
            ⟨u.toNat, Nat.lt_succ_of_le (by omega)⟩
          invFun := fun i ↦
            ⟨![x₀.toNat + b * i.val, y₀.toNat + a * (k.toNat - i.val)], by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
              push_cast
              rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt), Int.toNat_of_nonneg hx₀_ge,
                Int.toNat_of_nonneg hy₀_ge, Int.toNat_of_nonneg hk_nonneg]
              calc (a : ℤ) * (x₀ + b * i.val) + (b : ℤ) * (y₀ + a * (k - i.val))
                  = ((a * b : ℕ) : ℤ) * k + a * x₀ + b * y₀ := by push_cast; ring
                _ = (n : ℤ) := by linarith⟩
          left_inv := fun p ↦ by
            have hp_int : (a : ℤ) * p.val 0 + (b : ℤ) * p.val 1 = n := by
              simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using p.property
            have h1 := popoviciu_coord_mod hb hα hp_int
            have hp_int2 : (b : ℤ) * p.val 1 + (a : ℤ) * p.val 0 = n := by linarith
            have h2 := popoviciu_coord_mod ha hβ hp_int2
            have hu_nonneg : 0 ≤ ((p.val 0 : ℤ) - x₀) / b := Int.ediv_nonneg h1.2 hb_pos.le
            have hv_nonneg : 0 ≤ ((p.val 1 : ℤ) - y₀) / a := Int.ediv_nonneg h2.2 ha_pos.le
            have hx0_eq : p.val 0 = x₀.toNat + b * (((p.val 0 : ℤ) - x₀) / b).toNat := by
              zify
              rw [Int.toNat_of_nonneg hx₀_ge, Int.toNat_of_nonneg hu_nonneg,
                Int.mul_ediv_cancel' h1.1]
              ring
            have hu_le : (((p.val 0 : ℤ) - x₀) / b).toNat ≤ k.toNat := by
              have huv : ((a * b : ℕ) : ℤ) *
                  ((((p.val 0 : ℤ) - x₀) / b) + (((p.val 1 : ℤ) - y₀) / a)) =
                  ((a * b : ℕ) : ℤ) * k := by
                rw [hk_mul]
                calc ((a * b : ℕ) : ℤ) *
                      ((((p.val 0 : ℤ) - x₀) / b) + (((p.val 1 : ℤ) - y₀) / a))
                    = (a : ℤ) * ((b : ℤ) * (((p.val 0 : ℤ) - x₀) / b)) +
                      (b : ℤ) * ((a : ℤ) * (((p.val 1 : ℤ) - y₀) / a)) := by push_cast; ring
                  _ = (a : ℤ) * ((p.val 0 : ℤ) - x₀) + (b : ℤ) * ((p.val 1 : ℤ) - y₀) := by
                      rw [Int.mul_ediv_cancel' h1.1, Int.mul_ediv_cancel' h2.1]
                  _ = (n : ℤ) - a * x₀ - b * y₀ := by linarith
              have huv_eq := mul_left_cancel₀ hab_pos.ne' huv
              omega
            ext j
            fin_cases j
            · exact hx0_eq.symm
            · dsimp
              have hleft : a * (x₀.toNat + b * (((p.val 0 : ℤ) - x₀) / b).toNat) +
                  b * (y₀.toNat + a * (k.toNat - (((p.val 0 : ℤ) - x₀) / b).toNat)) = n := by
                zify [hu_le]
                rw [Int.toNat_of_nonneg hx₀_ge, Int.toNat_of_nonneg hy₀_ge,
                  Int.toNat_of_nonneg hk_nonneg, Int.toNat_of_nonneg hu_nonneg]
                calc (a : ℤ) * (x₀ + b * (((p.val 0 : ℤ) - x₀) / b)) +
                      (b : ℤ) * (y₀ + a * (k - (((p.val 0 : ℤ) - x₀) / b)))
                    = ((a * b : ℕ) : ℤ) * k + a * x₀ + b * y₀ := by push_cast; ring
                  _ = (n : ℤ) := by linarith
              rw [← hx0_eq] at hleft
              exact Nat.eq_of_mul_eq_mul_left hb (by omega)
          right_inv := fun i ↦ by
            ext
            dsimp only [Fin.val_mk, Matrix.cons_val_zero]
            have hmod_z : (((x₀.toNat + b * i.val : ℕ) : ℤ) - x₀) / b = (i.val : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hx₀_ge, add_sub_cancel_left,
                mul_comm (b : ℤ) (i.val : ℤ), Int.mul_ediv_cancel _ hb_pos.ne']
            rw [hmod_z]
            exact Int.toNat_natCast i.val }
      rw [denumerant_eq_natCard, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
      push_cast
      rw [Int.toNat_of_nonneg hk_nonneg]
  have hden_rat : (Nat.denumerant ![a, b] (n : ℤ) : ℚ) = (k : ℚ) + 1 := by exact_mod_cast hden_int
  have hk_rat : ((a * b : ℕ) : ℚ) * (k : ℚ) = (n : ℚ) - (a : ℚ) * x₀ - (b : ℚ) * y₀ := by
    exact_mod_cast hk_mul
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [hden_rat, Nat.cast_mul]
  field_simp [ha_ne, hb_ne]
  have hq : ((a : ℚ) * (b : ℚ)) * (k : ℚ) = (n : ℚ) - (a : ℚ) * x₀ - (b : ℚ) * y₀ := by
    simpa [Nat.cast_mul] using hk_rat
  linarith [hq]

/-- **Popoviciu's two-variable denumerant theorem** (rational modular-residue form): for
`0 < a, b` with `d = Nat.gcd a b ∣ n` and modular inverses `β * (b / d) ≡ 1 [ZMOD a / d]` and
`α * (a / d) ≡ 1 [ZMOD b / d]`, gives the exact rational formula for
`Nat.denumerant ![a, b] (n : ℤ)`. -/
theorem denumerant_pair_eq_popoviciu_rat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hd : Nat.gcd a b ∣ n) {β α : ℤ}
    (hβ : β * ((b / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (a / Nat.gcd a b : ℕ)])
    (hα : α * ((a / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (b / Nat.gcd a b : ℕ)]) :
    (Nat.denumerant ![a, b] (n : ℤ) : ℚ) =
      ((n * Nat.gcd a b : ℕ) : ℚ) / ((a * b : ℕ) : ℚ) -
        (((β * (n : ℤ)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) -
        (((α * (n : ℤ)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) + 1 := by
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  let a' := a / d
  let b' := b / d
  let n' := n / d
  have ha_eq : a = d * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = d * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hn_eq : n = d * n' := (Nat.mul_div_cancel' hd).symm
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hd_pos
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hd_pos
  have hcop : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hden_eq : Nat.denumerant ![a, b] (n : ℤ) = Nat.denumerant ![a', b'] (n' : ℤ) := by
    rw [denumerant_eq_natCard, denumerant_eq_natCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha_z : (a : ℤ) = (d : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq
    have hb_z : (b : ℤ) = (d : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq
    have hn_z : (n : ℤ) = (d : ℤ) * (n' : ℤ) := by exact_mod_cast hn_eq
    have hd_zpos : (0 : ℤ) < d := by exact_mod_cast hd_pos
    constructor
    · intro h
      apply mul_left_cancel₀ hd_zpos.ne'
      calc (d : ℤ) * ((a' : ℤ) * x 0 + (b' : ℤ) * x 1)
          = ((d : ℤ) * a') * x 0 + ((d : ℤ) * b') * x 1 := by ring
        _ = (a : ℤ) * x 0 + (b : ℤ) * x 1 := by rw [← ha_z, ← hb_z]
        _ = (n : ℤ) := h
        _ = (d : ℤ) * (n' : ℤ) := hn_z
    · intro h
      calc (a : ℤ) * x 0 + (b : ℤ) * x 1
          = (d : ℤ) * ((a' : ℤ) * x 0 + (b' : ℤ) * x 1) := by rw [ha_z, hb_z]; ring
        _ = (d : ℤ) * (n' : ℤ) := by rw [h]
        _ = (n : ℤ) := hn_z.symm
  rw [hden_eq, popoviciu_coprime_rat ha'_pos hb'_pos hcop n' hβ hα]
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have ha'_ne : (a' : ℚ) ≠ 0 := by exact_mod_cast ha'_pos.ne'
  have hb'_ne : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'_pos.ne'
  have hterm1 : ((n * d : ℕ) : ℚ) / ((a * b : ℕ) : ℚ) = (n' : ℚ) / ((a' * b' : ℕ) : ℚ) := by
    have hmul : n * d = (d * d) * n' := by rw [hn_eq]; ring
    have hab_mul : a * b = (d * d) * (a' * b') := by rw [ha_eq, hb_eq]; ring
    push_cast [hmul, hab_mul]
    field_simp [hd_ne, ha'_ne, hb'_ne]
  have hmod_a : (β * (n : ℤ)) % (a : ℤ) = (d : ℤ) * ((β * (n' : ℤ)) % (a' : ℤ)) := by
    have h1 : β * (n : ℤ) = (d : ℤ) * (β * (n' : ℤ)) := by
      have : (n : ℤ) = (d : ℤ) * (n' : ℤ) := by exact_mod_cast hn_eq
      rw [this]; ring
    have h2 : (a : ℤ) = (d : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq
    rw [h1, h2, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hd_pos)]
  have hmod_b : (α * (n : ℤ)) % (b : ℤ) = (d : ℤ) * ((α * (n' : ℤ)) % (b' : ℤ)) := by
    have h1 : α * (n : ℤ) = (d : ℤ) * (α * (n' : ℤ)) := by
      have : (n : ℤ) = (d : ℤ) * (n' : ℤ) := by exact_mod_cast hn_eq
      rw [this]; ring
    have h2 : (b : ℤ) = (d : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq
    rw [h1, h2, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hd_pos)]
  have hterm2 : (((β * (n : ℤ)) % (a : ℤ) : ℤ) : ℚ) / (a : ℚ) =
      (((β * (n' : ℤ)) % (a' : ℤ) : ℤ) : ℚ) / (a' : ℚ) := by
    rw [hmod_a]
    have ha_q : (a : ℚ) = (d : ℚ) * (a' : ℚ) := by exact_mod_cast ha_eq
    push_cast
    rw [ha_q]
    field_simp [hd_ne, ha'_ne]
  have hterm3 : (((α * (n : ℤ)) % (b : ℤ) : ℤ) : ℚ) / (b : ℚ) =
      (((α * (n' : ℤ)) % (b' : ℤ) : ℤ) : ℚ) / (b' : ℚ) := by
    rw [hmod_b]
    have hb_q : (b : ℚ) = (d : ℚ) * (b' : ℚ) := by exact_mod_cast hb_eq
    push_cast
    rw [hb_q]
    field_simp [hd_ne, hb'_ne]
  rw [← hterm1, ← hterm2, ← hterm3]

/-- **Popoviciu's two-variable denumerant theorem** (real fractional-part form): for `0 < a, b`
with `d = Nat.gcd a b ∣ n` and modular inverses `β * (b / d) ≡ 1 [ZMOD a / d]` and
`α * (a / d) ≡ 1 [ZMOD b / d]`, expresses `(Nat.denumerant ![a, b] (n : ℤ) : ℝ)` via
`Int.fract`. -/
theorem denumerant_pair_eq_popoviciu {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {n : ℕ}
    (hd : Nat.gcd a b ∣ n) {β α : ℤ}
    (hβ : β * ((b / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (a / Nat.gcd a b : ℕ)])
    (hα : α * ((a / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (b / Nat.gcd a b : ℕ)]) :
    (Nat.denumerant ![a, b] (n : ℤ) : ℝ) =
      ((n * Nat.gcd a b : ℕ) : ℝ) / ((a * b : ℕ) : ℝ) -
        Int.fract ((β : ℝ) * n / a) - Int.fract ((α : ℝ) * n / b) + 1 := by
  have hrat := congrArg (Rat.cast : ℚ → ℝ) (denumerant_pair_eq_popoviciu_rat ha hb hd hβ hα)
  push_cast at hrat
  have hf1 : Int.fract ((β : ℝ) * n / a) = (((β * (n : ℤ)) % (a : ℤ) : ℤ) : ℝ) / (a : ℝ) := by
    have : (β : ℝ) * (n : ℝ) / (a : ℝ) = (((β * (n : ℤ) : ℤ) : ℝ) / a) := by push_cast; rfl
    rw [this, Int.fract_intCast_div_eq_emod _ ha]
  have hf2 : Int.fract ((α : ℝ) * n / b) = (((α * (n : ℤ)) % (b : ℤ) : ℤ) : ℝ) / (b : ℝ) := by
    have : (α : ℝ) * (n : ℝ) / (b : ℝ) = (((α * (n : ℤ) : ℤ) : ℝ) / b) := by push_cast; rfl
    rw [this, Int.fract_intCast_div_eq_emod _ hb]
  rw [hf1, hf2]
  push_cast at hrat ⊢
  exact hrat

/-- Existence of the modular inverses `β` and `α` required in Popoviciu's theorem
(under the sharp non-degeneracy hypothesis `0 < a ∨ 0 < b`). -/
theorem exists_popoviciu_inverses {a b : ℕ} (hpos : 0 < a ∨ 0 < b) :
    ∃ β α : ℤ,
      β * ((b / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (a / Nat.gcd a b : ℕ)] ∧
      α * ((a / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (b / Nat.gcd a b : ℕ)] := by
  have hd_pos : 0 < Nat.gcd a b :=
    hpos.elim (Nat.gcd_pos_of_pos_left b) (Nat.gcd_pos_of_pos_right a)
  have hcop : (a / Nat.gcd a b).Coprime (b / Nat.gcd a b) :=
    Nat.coprime_div_gcd_div_gcd hd_pos
  have hba : (b / Nat.gcd a b).gcd (a / Nat.gcd a b) = 1 := hcop.symm
  have hab : (a / Nat.gcd a b).gcd (b / Nat.gcd a b) = 1 := hcop
  refine ⟨Nat.gcdA (b / Nat.gcd a b) (a / Nat.gcd a b),
    Nat.gcdA (a / Nat.gcd a b) (b / Nat.gcd a b), ?_, ?_⟩
  · have h := Nat.gcd_eq_gcd_ab (b / Nat.gcd a b) (a / Nat.gcd a b)
    rw [hba, Nat.cast_one] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB (b / Nat.gcd a b) (a / Nat.gcd a b), by linarith⟩
  · have h := Nat.gcd_eq_gcd_ab (a / Nat.gcd a b) (b / Nat.gcd a b)
    rw [hab, Nat.cast_one] at h
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB (a / Nat.gcd a b) (b / Nat.gcd a b), by linarith⟩

end Nat

/-! ### Coprime modular residue sum identities -/

namespace Int

private lemma emod_coprime_injOn {m : ℕ} (hm : 0 < m) (k s : ℤ) (hcop : IsCoprime s (m : ℤ)) :
    Set.InjOn (fun i : ℕ ↦ ((k + (i : ℤ) * s) % (m : ℤ)).toNat) (Finset.range m : Set ℕ) := by
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  intro i hi j hj hij
  have hi' : i < m := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < m := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  have hmod_i : 0 ≤ (k + (i : ℤ) * s) % (m : ℤ) := Int.emod_nonneg _ hm_pos.ne'
  have hmod_j : 0 ≤ (k + (j : ℤ) * s) % (m : ℤ) := Int.emod_nonneg _ hm_pos.ne'
  have heq : (k + (i : ℤ) * s) % (m : ℤ) = (k + (j : ℤ) * s) % (m : ℤ) := by
    change ((k + (i : ℤ) * s) % (m : ℤ)).toNat = ((k + (j : ℤ) * s) % (m : ℤ)).toNat at hij
    have h := congrArg (Nat.cast : ℕ → ℤ) hij
    rwa [Int.toNat_of_nonneg hmod_i, Int.toNat_of_nonneg hmod_j] at h
  have hdvd : (m : ℤ) ∣ ((i : ℤ) - j) * s := by
    have hdiff : (m : ℤ) ∣ (k + (i : ℤ) * s) - (k + (j : ℤ) * s) :=
      Int.modEq_iff_dvd.mp (Int.ModEq.symm heq)
    simpa [sub_mul] using hdiff
  have hdvd_ij : (m : ℤ) ∣ (i : ℤ) - j := hcop.symm.dvd_of_dvd_mul_right hdvd
  obtain ⟨q, hq⟩ := hdvd_ij
  have hq0 : q = 0 := by nlinarith
  have hij_int : (i : ℤ) = j := by
    have hsub : (i : ℤ) - j = 0 := by rw [hq, hq0, mul_zero]
    linarith
  exact_mod_cast hij_int

private lemma sum_range_card_le_sum (T : Finset ℕ) :
    ∑ j ∈ Finset.range T.card, j ≤ ∑ t ∈ T, t := by
  let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  have he_le : ∀ j : Fin T.card, (j : ℕ) ≤ e j := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj' : j < T.card := Nat.lt_of_succ_lt hj
      have hlt : e ⟨j, hj'⟩ < e ⟨j + 1, hj⟩ := e.strictMono (by simp)
      have h1 : j ≤ e ⟨j, hj'⟩ := ih hj'
      dsimp only
      omega
  have hsum_T : ∑ t ∈ T, t = ∑ j : Fin T.card, e j := by
    calc ∑ t ∈ T, t
        = ∑ t ∈ Finset.map (T.orderEmbOfFin rfl).toEmbedding Finset.univ, t := by
            rw [Finset.map_orderEmbOfFin_univ]
      _ = ∑ j : Fin T.card, e j := by rw [Finset.sum_map]; rfl
  rw [hsum_T, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦ he_le j

private lemma two_mul_sum_range_nat (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

/-- Full-period sum of modular residues along a coprime arithmetic progression:
`2 * ∑ i ∈ Finset.range m, ((k + i * s) % m) = m * (m - 1)`. -/
theorem sum_emod_coprime_period {m : ℕ} (hm : 0 < m) (k s : ℤ) (hcop : IsCoprime s (m : ℤ)) :
    2 * ∑ i ∈ Finset.range m, ((k + (i : ℤ) * s) % (m : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  let f : ℕ → ℕ := fun i ↦ ((k + (i : ℤ) * s) % (m : ℤ)).toNat
  have hinj : Set.InjOn f (Finset.range m : Set ℕ) := emod_coprime_injOn hm k s hcop
  have hmaps : Set.MapsTo f (Finset.range m : Set ℕ) (Finset.range m : Set ℕ) := by
    intro i _
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
      have hlt := Int.emod_lt_of_pos (k + (i : ℤ) * s) hm_pos
      have hnn := Int.emod_nonneg (k + (i : ℤ) * s) hm_pos.ne'
      dsimp only [f]
      omega))
  have himg : (Finset.range m).image f = Finset.range m :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi ↦ Finset.mem_coe.mp (hmaps hi))
      (by rw [Finset.card_image_of_injOn hinj])
  have hnat_sum : ∑ i ∈ Finset.range m, f i = ∑ j ∈ Finset.range m, j := by
    nth_rw 2 [← himg]
    exact (Finset.sum_image (f := id) (fun i hi j hj hij ↦ hinj hi hj hij)).symm
  have hsum_cast : (∑ i ∈ Finset.range m, ((k + (i : ℤ) * s) % (m : ℤ))) =
      ((∑ i ∈ Finset.range m, f i : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')).symm
  rw [hsum_cast, hnat_sum]
  have h2 := congrArg (Int.ofNat) (two_mul_sum_range_nat m)
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
  simpa [Nat.cast_mul, hm1] using h2

/-- Rational full-period sum of modular residues along a coprime arithmetic progression. -/
theorem sum_emod_coprime_period_rat {m : ℕ} (hm : 0 < m) (k s : ℤ) (hcop : IsCoprime s (m : ℤ)) :
    ∑ i ∈ Finset.range m, (((k + (i : ℤ) * s) % (m : ℤ) : ℤ) : ℚ) =
      (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (sum_emod_coprime_period hm k s hcop)
  push_cast at h
  linarith

/-- Sharp lower and upper bounds on partial sums `∑ i ∈ Finset.range (r + 1), ((k + i * s) % m)`
for `r < m` and `IsCoprime s (m : ℤ)`. -/
theorem sum_emod_coprime_partial_bounds (m r : ℕ) (hr : r < m) (k s : ℤ)
    (hcop : IsCoprime s (m : ℤ)) :
    ((r * (r + 1) : ℕ) : ℚ) / 2 ≤
        ∑ i ∈ Finset.range (r + 1), (((k + (i : ℤ) * s) % (m : ℤ) : ℤ) : ℚ) ∧
      ∑ i ∈ Finset.range (r + 1), (((k + (i : ℤ) * s) % (m : ℤ) : ℤ) : ℚ) ≤
        (((r + 1 : ℤ) * (2 * (m : ℤ) - (r : ℤ) - 2)) : ℚ) / 2 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le r) hr
  have hm_pos : (0 : ℤ) < m := by exact_mod_cast hm
  let f : ℕ → ℕ := fun i ↦ ((k + (i : ℤ) * s) % (m : ℤ)).toNat
  have hinj : Set.InjOn f (Finset.range m : Set ℕ) := emod_coprime_injOn hm k s hcop
  have hinj_r : Set.InjOn f (Finset.range (r + 1) : Set ℕ) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.range_mono hr))
  let T : Finset ℕ := (Finset.range (r + 1)).image f
  have hT_sub : T ⊆ Finset.range m := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (by
      have hlt := Int.emod_lt_of_pos (k + (i : ℤ) * s) hm_pos
      have hnn := Int.emod_nonneg (k + (i : ℤ) * s) hm_pos.ne'
      dsimp only [f]
      omega)
  have hT_card : T.card = r + 1 := by
    rw [Finset.card_image_of_injOn hinj_r, Finset.card_range]
  have hsum_eq : ∑ i ∈ Finset.range (r + 1), f i = ∑ t ∈ T, t :=
    (Finset.sum_image (f := id) (fun i hi j hj hij ↦ hinj_r hi hj hij)).symm
  have hsum_cast : ∑ i ∈ Finset.range (r + 1), (((k + (i : ℤ) * s) % (m : ℤ) : ℤ) : ℚ) =
      ((∑ t ∈ T, t : ℕ) : ℚ) := by
    rw [← hsum_eq]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')).symm
  have hlo_nat : r * (r + 1) ≤ 2 * ∑ t ∈ T, t := by
    have h1 := sum_range_card_le_sum T
    rw [hT_card] at h1
    have h2 := two_mul_sum_range_nat (r + 1)
    simp only [Nat.add_sub_cancel] at h2
    calc r * (r + 1) = (r + 1) * r := mul_comm _ _
      _ = 2 * ∑ j ∈ Finset.range (r + 1), j := h2.symm
      _ ≤ 2 * ∑ t ∈ T, t := Nat.mul_le_mul_left 2 h1
  let T' : Finset ℕ := Finset.range m \ T
  have hT'_card : T'.card = m - (r + 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, Finset.card_range, hT_card]
  have hsplit : ∑ t ∈ T, t + ∑ t ∈ T', t = ∑ t ∈ Finset.range m, t := by
    rw [add_comm]
    exact Finset.sum_sdiff hT_sub
  have hlo_comp : (m - (r + 1)) * (m - (r + 1) - 1) ≤ 2 * ∑ t ∈ T', t := by
    have h1 := sum_range_card_le_sum T'
    rw [hT'_card] at h1
    have h2 := two_mul_sum_range_nat (m - (r + 1))
    calc (m - (r + 1)) * (m - (r + 1) - 1) = 2 * ∑ j ∈ Finset.range (m - (r + 1)), j := h2.symm
      _ ≤ 2 * ∑ t ∈ T', t := Nat.mul_le_mul_left 2 h1
  have hfull : 2 * ∑ t ∈ Finset.range m, t = m * (m - 1) := two_mul_sum_range_nat m
  rw [hsum_cast]
  constructor
  · have hlo_rat : ((r * (r + 1) : ℕ) : ℚ) ≤ 2 * ((∑ t ∈ T, t : ℕ) : ℚ) := by
      exact_mod_cast hlo_nat
    linarith
  · have hsum_int : ((∑ t ∈ T, t : ℕ) : ℤ) + ((∑ t ∈ T', t : ℕ) : ℤ) =
        ((∑ t ∈ Finset.range m, t : ℕ) : ℤ) := by exact_mod_cast hsplit
    have hfull_int : 2 * ((∑ t ∈ Finset.range m, t : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      have h := congrArg Int.ofNat hfull
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
      simpa [Nat.cast_mul, hm1] using h
    have hcomp_int : ((m : ℤ) - (r : ℤ) - 1) * ((m : ℤ) - (r : ℤ) - 2) ≤
        2 * ((∑ t ∈ T', t : ℕ) : ℤ) := by
      have hm_r : r + 1 ≤ m := hr
      have hm_r1 : ((m - (r + 1) : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) - 1 := by omega
      have h1 : ((m - (r + 1) : ℕ) : ℤ) * ((m - (r + 1) - 1 : ℕ) : ℤ) ≤
          2 * ((∑ t ∈ T', t : ℕ) : ℤ) := by exact_mod_cast hlo_comp
      rcases eq_or_lt_of_le hm_r with heq | hlt
      · subst heq; simp at h1 ⊢; linarith
      · have hm_r2 : ((m - (r + 1) - 1 : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) - 2 := by omega
        rwa [hm_r1, hm_r2] at h1
    have hup_int : 2 * ((∑ t ∈ T, t : ℕ) : ℤ) ≤
        ((r : ℤ) + 1) * (2 * (m : ℤ) - (r : ℤ) - 2) := by linarith
    have hup_rat : 2 * ((∑ t ∈ T, t : ℕ) : ℚ) ≤
        (((r + 1 : ℤ) * (2 * (m : ℤ) - (r : ℤ) - 2)) : ℚ) := by
      exact_mod_cast hup_int
    linarith

end Int

/-! ### Concrete numerical evaluations -/

namespace Nat

/-- Concrete evaluation via Popoviciu's theorem: `Nat.denumerant ![2, 3] 5 = 1`. -/
theorem denumerant_two_three_five : Nat.denumerant ![2, 3] 5 = 1 := by
  have h := denumerant_pair_eq_popoviciu_rat (a := 2) (b := 3) (n := 5)
    (by decide) (by decide) (by decide) (β := 1) (α := 2) (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Concrete non-divisibility evaluation: `Nat.denumerant ![2, 4] 3 = 0`. -/
theorem denumerant_two_four_three : Nat.denumerant ![2, 4] 3 = 0 :=
  denumerant_pair_eq_zero_of_not_dvd (by decide)

/-- Concrete evaluation via Binner's reduction and recursion:
`Nat.denumerant ![6, 10, 15] 30 = 3`. -/
theorem denumerant_six_ten_fifteen_thirty : Nat.denumerant ![6, 10, 15] 30 = 3 := by
  have h := denumerant_binner_reduction (a := 6) (b := 10) (c := 15) (by decide) (by decide)
    (by decide) (by decide) (a' := 1) (b' := 1) (c' := 1) (by decide) (by decide) (by decide) 30
  norm_num at h
  rw [h]
  change Nat.denumerant ![1, 1, 1] ((1 : ℕ) : ℤ) = 3
  rw [denumerant_fin_three_eq_sum 1 1 (by decide) 1]
  simp only [Nat.div_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : Nat.denumerant ![1, 1] 1 = 2 := by
    have hp := denumerant_pair_eq_popoviciu_rat (a := 1) (b := 1) (n := 1)
      (by decide) (by decide) (by decide) (β := 0) (α := 0) (by decide) (by decide)
    norm_num at hp
    exact_mod_cast hp
  have h1 : Nat.denumerant ![1, 1] 0 = 1 := denumerant_zero (by decide)
  simp [h0, h1]

/-- Concrete evaluation of Binner's reduction with negative reduced target (`N = -1`):
`Nat.denumerant ![6, 10, 15] 29 = 0`. -/
theorem denumerant_six_ten_fifteen_twenty_nine : Nat.denumerant ![6, 10, 15] 29 = 0 := by
  have h := denumerant_binner_reduction (a := 6) (b := 10) (c := 15) (by decide) (by decide)
    (by decide) (by decide) (a' := 1) (b' := 1) (c' := 1) (by decide) (by decide) (by decide) 29
  norm_num at h
  exact h

end Nat
