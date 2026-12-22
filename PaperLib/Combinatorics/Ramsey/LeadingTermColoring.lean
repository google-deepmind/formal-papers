module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Height.Rat

/-!
# Leading-Term Color Dependence for Rational Colorings

This module develops multiplicative height bounds on `ℚ` and **leading-term color dependence** for
finite colorings `c : ℚ → κ` (`Combinatorics.DependsOnlyOnLeading`). Combining Northcott finiteness
and factorial common denominators on `ℚ` with the quantitative multidimensional Bergelson–Leibman
theorem (`Combinatorics.exists_mono_poly_addCommGroup`), we prove a uniform power-shift reduction
(`Combinatorics.exists_dependsOnlyOnLeading_pow_shift`) and iterate it across base-`(E + 1)`
monomial weights to construct strictly increasing positive rational tuples with super-monomial
growth and bounded-exponent leading-term color dependence
(`Combinatorics.exists_strictMono_pos_dependsOnlyOnLeading_boundedExp`).

## Main declarations

- `Rat.totalWeight_eq_one`, `Rat.mulHeight₁_add_le`, `Rat.mulHeight₁_div_le`,
  `Rat.mulHeight₁_intCast_div_natCast_le`, `Rat.finite_setOf_mulHeight₁_le`,
  `Rat.den_dvd_factorial_of_mulHeight₁_le`,
  `Rat.exists_int_abs_le_mul_inv_factorial_of_mulHeight₁_le`.
- `Combinatorics.DependsOnlyOnLeading` (`mono_height`, `eval_one_add`, `comp_injective`, `rescale`,
  `add_sum_trailing`, `rescale_add_sum`), `Combinatorics.exists_dependsOnlyOnLeading_pow_shift`,
  `Combinatorics.exists_strictMono_pos_dependsOnlyOnLeading_boundedExp`.
- `Combinatorics.floorParityColoring`, `Combinatorics.surjective_floorParityColoring`,
  `Combinatorics.dependsOnlyOnLeading_floorParityColoring_half`,
  `Combinatorics.exists_strictMono_pos_dependsOnlyOnLeading_floorParityColoring`,
  `Combinatorics.not_dependsOnlyOnLeading_at_zero_floorParityColoring`,
  `Combinatorics.not_exists_dependsOnlyOnLeading_pow_shift_id`.

## References

* Rongzhong Xiao, *Monochromatic quotients, products and polynomial sums in the rationals*,
  arXiv:2212.09244 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Multiplicative height bounds and factorial denominators on `ℚ` -/

namespace Rat

open Height

/-- The total archimedean weight of `ℚ` equals `1`. -/
theorem totalWeight_eq_one : Height.totalWeight ℚ = 1 := by
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]

/-- On `ℚ`, the multiplicative height of `a + b` is at most `2 * mulHeight₁ a * mulHeight₁ b`. -/
theorem mulHeight₁_add_le (a b : ℚ) : mulHeight₁ (a + b) ≤ 2 * mulHeight₁ a * mulHeight₁ b := by
  simpa [totalWeight_eq_one] using Height.mulHeight₁_add_le a b

/-- On `ℚ`, the multiplicative height of `a / b` is at most `mulHeight₁ a * mulHeight₁ b`. -/
theorem mulHeight₁_div_le (a b : ℚ) : mulHeight₁ (a / b) ≤ mulHeight₁ a * mulHeight₁ b := by
  rw [div_eq_mul_inv, ← Height.mulHeight₁_inv b]; exact Height.mulHeight₁_mul_le a b⁻¹

/-- For `z : ℤ` (`|z| ≤ B`) and `D : ℕ` (`1 ≤ D`), `mulHeight₁ (z / D) ≤ max B D`. -/
theorem mulHeight₁_intCast_div_natCast_le {z : ℤ} {B D : ℕ} (hz : |z| ≤ (B : ℤ)) (hD : 1 ≤ D) :
    mulHeight₁ ((z : ℚ) / (D : ℚ)) ≤ (max B D : ℕ) := by
  have hDz : (D : ℤ) ≠ 0 := by omega
  have hz' : |(z : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hz
  have hD' : |((D : ℤ) : ℝ)| ≤ (D : ℝ) := by simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
  rw [show ((z : ℚ) / (D : ℚ)) = (z : ℚ) / ((D : ℤ) : ℚ) by simp]
  exact (Rat.mulHeight₁_intCast_div_le z hDz).trans ((max_le_max hz' hD').trans_eq (by simp))

/-- **Northcott finiteness on `ℚ`**: `{q : ℚ | mulHeight₁ q ≤ M}` is finite for every `M : ℝ`. -/
theorem finite_setOf_mulHeight₁_le (M : ℝ) : {q : ℚ | mulHeight₁ q ≤ M}.Finite := by
  by_cases hM : M < 0
  · exact Set.Finite.subset Set.finite_empty fun q hq ↦
      absurd (hq.trans_lt hM) (not_lt_of_ge (Height.mulHeight₁_nonneg q))
  push Not at hM; let B : ℕ := ⌊M⌋₊
  let box : Finset (ℤ × ℕ) := Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc 1 B
  refine (box.image fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ)).finite_toSet.subset fun q hq ↦ ?_
  have hleB : max q.num.natAbs q.den ≤ B := Nat.le_floor (by
    exact_mod_cast (show (max q.num.natAbs q.den : ℝ) ≤ M by
      simpa [Rat.mulHeight₁_eq_max] using hq))
  have habs : |q.num| ≤ (B : ℤ) := by
    simpa [Int.natCast_natAbs] using
      (show (q.num.natAbs : ℤ) ≤ B by exact_mod_cast (le_max_left _ _).trans hleB)
  rw [Finset.coe_image, Set.mem_image]; refine ⟨(q.num, q.den), ?_, q.num_div_den⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨neg_le_of_abs_le habs, le_of_abs_le habs⟩,
    ⟨Nat.succ_le_of_lt q.pos, (le_max_right _ _).trans hleB⟩⟩

/-- If `q : ℚ` has multiplicative height at most `M : ℕ`, then `q.den` divides `M!`. -/
theorem den_dvd_factorial_of_mulHeight₁_le {q : ℚ} {M : ℕ} (hq : mulHeight₁ q ≤ (M : ℝ)) :
    q.den ∣ M.factorial :=
  Nat.dvd_factorial q.pos (by exact_mod_cast (Rat.den_le_mulHeight₁ q).trans hq)

/-- Every `q : ℚ` with `mulHeight₁ q ≤ M` equals `z * (M!)⁻¹` for `z : ℤ` with `|z| ≤ M * M!`. -/
theorem exists_int_abs_le_mul_inv_factorial_of_mulHeight₁_le {q : ℚ} {M : ℕ}
    (hq : mulHeight₁ q ≤ (M : ℝ)) :
    ∃ z : ℤ, |z| ≤ (M * M.factorial : ℕ) ∧ q = (z : ℚ) * ((M.factorial : ℚ)⁻¹) := by
  obtain ⟨m, hm⟩ := den_dvd_factorial_of_mulHeight₁_le hq
  have hm_ne : m ≠ 0 := by rintro rfl; simp [Nat.factorial_ne_zero] at hm
  have hm_le : m ≤ M.factorial := hm ▸ Nat.le_mul_of_pos_left m q.pos
  have hmax : max q.num.natAbs q.den ≤ M := by
    exact_mod_cast (show (max q.num.natAbs q.den : ℝ) ≤ M by simpa [Rat.mulHeight₁_eq_max] using hq)
  refine ⟨q.num * (m : ℤ), ?_, ?_⟩
  · have h1 : |q.num| ≤ (M : ℤ) := by
      simpa [Int.natCast_natAbs] using
        (show (q.num.natAbs : ℤ) ≤ M by exact_mod_cast (le_max_left _ _).trans hmax)
    have h2 : |(m : ℤ)| ≤ (M.factorial : ℤ) := by
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]; exact_mod_cast hm_le
    rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  · have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hfac_q : (M.factorial : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    exact q.num_div_den.symm.trans (by rw [hfac_q]; push_cast; field_simp)

end Rat

/-! ### 2. Leading-term color dependence and stability operations -/

namespace Combinatorics

/-- A coloring `c : ℚ → κ` depends only on the leading term at height bound `M : ℝ` for `x₀ : ℚ`
against `x : ι → ℚ` if `c (a₀ * x₀ + ∑ i, a i * x i) = c (a₀ * x₀)` whenever `a₀ ≠ 0` and all
coefficients have `Height.mulHeight₁ ≤ M`. -/
def DependsOnlyOnLeading {κ ι : Type*} [Fintype ι] (c : ℚ → κ) (M : ℝ)
    (x₀ : ℚ) (x : ι → ℚ) : Prop :=
  ∀ (a₀ : ℚ) (a : ι → ℚ), a₀ ≠ 0 → Height.mulHeight₁ a₀ ≤ M →
    (∀ i : ι, Height.mulHeight₁ (a i) ≤ M) → c (a₀ * x₀ + ∑ i : ι, a i * x i) = c (a₀ * x₀)

theorem dependsOnlyOnLeading_def {κ ι : Type*} [Fintype ι] (c : ℚ → κ) (M : ℝ)
    (x₀ : ℚ) (x : ι → ℚ) : DependsOnlyOnLeading c M x₀ x =
      ∀ (a₀ : ℚ) (a : ι → ℚ), a₀ ≠ 0 → Height.mulHeight₁ a₀ ≤ M →
        (∀ i : ι, Height.mulHeight₁ (a i) ≤ M) →
        c (a₀ * x₀ + ∑ i : ι, a i * x i) = c (a₀ * x₀) := by rfl

@[simp, grind =] theorem dependsOnlyOnLeading_iff {κ ι : Type*} [Fintype ι] (c : ℚ → κ) (M : ℝ)
    (x₀ : ℚ) (x : ι → ℚ) : DependsOnlyOnLeading c M x₀ x ↔
      ∀ (a₀ : ℚ) (a : ι → ℚ), a₀ ≠ 0 → Height.mulHeight₁ a₀ ≤ M →
        (∀ i : ι, Height.mulHeight₁ (a i) ≤ M) →
        c (a₀ * x₀ + ∑ i : ι, a i * x i) = c (a₀ * x₀) := by rfl

/-- Leading-term color dependence is antitone in the height bound `M`. -/
theorem DependsOnlyOnLeading.mono_height {κ ι : Type*} [Fintype ι] {c : ℚ → κ} {M₁ M₂ : ℝ}
    {x₀ : ℚ} {x : ι → ℚ} (hM : M₁ ≤ M₂) (h : DependsOnlyOnLeading c M₂ x₀ x) :
    DependsOnlyOnLeading c M₁ x₀ x :=
  fun a₀ a ha₀ h0 ha ↦ h a₀ a ha₀ (h0.trans hM) fun i ↦ (ha i).trans hM

/-- Specializing `a₀ = 1` when `1 ≤ M` gives `c (x₀ + ∑ i, a i * x i) = c x₀`. -/
theorem DependsOnlyOnLeading.eval_one_add {κ ι : Type*} [Fintype ι] {c : ℚ → κ} {M : ℝ}
    {x₀ : ℚ} {x : ι → ℚ} (h : DependsOnlyOnLeading c M x₀ x) (hM : 1 ≤ M)
    {a : ι → ℚ} (ha : ∀ i : ι, Height.mulHeight₁ (a i) ≤ M) :
    c (x₀ + ∑ i : ι, a i * x i) = c x₀ := by
  simpa using h 1 a one_ne_zero (by simpa [Height.mulHeight₁_one] using hM) ha

private lemma sum_comp_injective_of_zero {ι ι' : Type*} [Fintype ι] [Fintype ι'] (f : ι' → ι)
    (hf : Function.Injective f) (g : ι → ℚ) (hzero : ∀ i : ι, (¬ ∃ j : ι', f j = i) → g i = 0) :
    ∑ i : ι, g i = ∑ j : ι', g (f j) := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) fun _ _ _ _ hfj ↦ hf hfj]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    hzero i (by simpa [Finset.mem_image] using hi)).symm

/-- Restricting the trailing tuple along an injective map preserves `DependsOnlyOnLeading`. -/
theorem DependsOnlyOnLeading.comp_injective {κ ι ι' : Type*} [Fintype ι] [Fintype ι']
    {c : ℚ → κ} {M : ℝ} {x₀ : ℚ} {x : ι → ℚ} {y : ι' → ℚ} (f : ι' → ι)
    (hf : Function.Injective f) (hy : ∀ j : ι', y j = x (f j))
    (h : DependsOnlyOnLeading c M x₀ x) : DependsOnlyOnLeading c M x₀ y := by
  classical
  intro a₀ a' ha₀ ha₀M ha'
  have h1M : 1 ≤ M := (Height.one_le_mulHeight₁ a₀).trans ha₀M
  let a : ι → ℚ := fun i ↦ if hi : ∃ j : ι', f j = i then a' hi.choose else 0
  have haM : ∀ i : ι, Height.mulHeight₁ (a i) ≤ M := fun i ↦ by
    dsimp only [a]; split_ifs with hi
    · exact ha' hi.choose
    · simpa [Height.mulHeight₁_zero] using h1M
  have hsum : ∑ i : ι, a i * x i = ∑ j : ι', a' j * y j := by
    rw [sum_comp_injective_of_zero f hf (fun i ↦ a i * x i) fun i hi ↦ by simp [a, hi]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hex : ∃ j' : ι', f j' = f j := ⟨j, rfl⟩
      simp [a, hex, hf hex.choose_spec, hy j]
  rw [← hsum]; exact h a₀ a ha₀ ha₀M haM

/-- Multiplicatively rescaling `x₀` by `s₀ ≠ 0` and `x i` by `s i` (`Height ≤ S`) transfers
`DependsOnlyOnLeading` from height `M * S` to `M`. -/
theorem DependsOnlyOnLeading.rescale {κ ι : Type*} [Fintype ι] {c : ℚ → κ} {M S : ℝ}
    {x₀ : ℚ} {x : ι → ℚ} {s₀ : ℚ} {s : ι → ℚ} (hs₀_ne : s₀ ≠ 0)
    (hs₀ : Height.mulHeight₁ s₀ ≤ S) (hs : ∀ i : ι, Height.mulHeight₁ (s i) ≤ S)
    (h : DependsOnlyOnLeading c (M * S) x₀ x) :
    DependsOnlyOnLeading c M (s₀ * x₀) (fun i ↦ s i * x i) := by
  intro a₀ a ha₀ ha₀M ha
  have hM0 : 0 ≤ M := (Height.mulHeight₁_nonneg a₀).trans ha₀M
  have h0' : Height.mulHeight₁ (a₀ * s₀) ≤ M * S :=
    (Height.mulHeight₁_mul_le a₀ s₀).trans (mul_le_mul ha₀M hs₀ (Height.mulHeight₁_nonneg s₀) hM0)
  have ha' : ∀ i : ι, Height.mulHeight₁ (a i * s i) ≤ M * S := fun i ↦
    (Height.mulHeight₁_mul_le (a i) (s i)).trans
      (mul_le_mul (ha i) (hs i) (Height.mulHeight₁_nonneg (s i)) hM0)
  rw [show a₀ * (s₀ * x₀) + ∑ i : ι, a i * (s i * x i) =
      (a₀ * s₀) * x₀ + ∑ i : ι, (a i * s i) * x i by simp only [mul_assoc], ← mul_assoc a₀ s₀ x₀]
  exact h (a₀ * s₀) (fun i ↦ a i * s i) (mul_ne_zero ha₀ hs₀_ne) h0' ha'

/-- Shifting `x₀` by `∑ i, d i * x i` (`Height ≤ B`, `1 ≤ B`) transfers `DependsOnlyOnLeading`
from height `2 * M ^ 2 * B` to `M`. -/
theorem DependsOnlyOnLeading.add_sum_trailing {κ ι : Type*} [Fintype ι] {c : ℚ → κ} {M B : ℝ}
    {x₀ : ℚ} {x d : ι → ℚ} (hB : 1 ≤ B) (hd : ∀ i : ι, Height.mulHeight₁ (d i) ≤ B)
    (h : DependsOnlyOnLeading c (2 * M ^ 2 * B) x₀ x) :
    DependsOnlyOnLeading c M (x₀ + ∑ i : ι, d i * x i) x := by
  intro a₀ a ha₀ ha₀M ha
  have h1M : 1 ≤ M := (Height.one_le_mulHeight₁ a₀).trans ha₀M
  have hM0 : 0 ≤ M := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hMB_le : M * B ≤ 2 * M ^ 2 * B := (one_mul (M * B)).symm.trans_le
    ((mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * M) (by positivity)).trans_eq
      (by ring))
  have ha₀_big : Height.mulHeight₁ a₀ ≤ 2 * M ^ 2 * B :=
    (ha₀M.trans (le_mul_of_one_le_right hM0 hB)).trans hMB_le
  have hprod : ∀ i : ι, Height.mulHeight₁ (a₀ * d i) ≤ M * B := fun i ↦
    (Height.mulHeight₁_mul_le a₀ (d i)).trans
      (mul_le_mul ha₀M (hd i) (Height.mulHeight₁_nonneg (d i)) hM0)
  have hb₁ : ∀ i : ι, Height.mulHeight₁ (a₀ * d i + a i) ≤ 2 * M ^ 2 * B := fun i ↦
    (Rat.mulHeight₁_add_le (a₀ * d i) (a i)).trans <|
      (mul_le_mul (show 2 * Height.mulHeight₁ (a₀ * d i) ≤ 2 * (M * B) by linarith [hprod i]) (ha i)
        (Height.mulHeight₁_nonneg (a i)) (by positivity)).trans_eq (by ring)
  have hb₂ : ∀ i : ι, Height.mulHeight₁ (a₀ * d i) ≤ 2 * M ^ 2 * B := fun i ↦ (hprod i).trans hMB_le
  have hlhs : a₀ * (x₀ + ∑ i : ι, d i * x i) + ∑ i : ι, a i * x i =
      a₀ * x₀ + ∑ i : ι, (a₀ * d i + a i) * x i := by
    rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg (a₀ * x₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hrhs : a₀ * (x₀ + ∑ i : ι, d i * x i) = a₀ * x₀ + ∑ i : ι, (a₀ * d i) * x i := by
    rw [mul_add, Finset.mul_sum]
    exact congrArg (a₀ * x₀ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hlhs, hrhs, h a₀ (fun i ↦ a₀ * d i + a i) ha₀ ha₀_big hb₁,
    h a₀ (fun i ↦ a₀ * d i) ha₀ ha₀_big hb₂]

/-- Combined shift-and-rescaling propagation from height `2 * (M * S) ^ 2 * B` to `M`. -/
theorem DependsOnlyOnLeading.rescale_add_sum {κ ι : Type*} [Fintype ι] {c : ℚ → κ} {M S B : ℝ}
    {x₀ : ℚ} {x d s : ι → ℚ} {s₀ : ℚ} (hB : 1 ≤ B) (hs₀_ne : s₀ ≠ 0)
    (hs₀ : Height.mulHeight₁ s₀ ≤ S) (hs : ∀ i : ι, Height.mulHeight₁ (s i) ≤ S)
    (hd : ∀ i : ι, Height.mulHeight₁ (d i) ≤ B)
    (h : DependsOnlyOnLeading c (2 * (M * S) ^ 2 * B) x₀ x) :
    DependsOnlyOnLeading c M (s₀ * (x₀ + ∑ i : ι, d i * x i)) (fun i ↦ s i * x i) :=
  (h.add_sum_trailing hB hd).rescale hs₀_ne hs₀ hs

/-! ### 3. Power-shift reduction and bounded-exponent leading-term tuples -/

/-- **Power-shift reduction lemma**: for finite `κ`, finite `ι`, `M : ℕ`, and `1 ≤ r i`, there
exist uniform `1 ≤ B, K` such that every `c : ℚ → κ`, `x₀ : ℚ`, and `x : ι → ℚ` admit `d` of
height `≤ B` and `1 ≤ k ≤ K` making `c` depend only on `x₀ + ∑ i, d i * x i` at height `M` against
`i ↦ k ^ (r i) * x i`. -/
theorem exists_dependsOnlyOnLeading_pow_shift {κ ι : Type*} [Finite κ] [Fintype ι]
    (M : ℕ) (r : ι → ℕ) (hr : ∀ i : ι, 1 ≤ r i) :
    ∃ B K : ℕ, 1 ≤ B ∧ 1 ≤ K ∧ ∀ (c : ℚ → κ) (x₀ : ℚ) (x : ι → ℚ),
      ∃ (d : ι → ℚ) (k : ℕ), (∀ i : ι, Height.mulHeight₁ (d i) ≤ (B : ℝ)) ∧ 1 ≤ k ∧ k ≤ K ∧
        DependsOnlyOnLeading c (M : ℝ) (x₀ + ∑ i : ι, d i * x i)
          (fun i : ι ↦ ((k : ℚ) ^ r i) * x i) := by
  classical
  let M₁ : ℕ := max M 1; let M₂ : ℕ := max (M * M) 1; let D : ℕ := M₂.factorial
  have hD1 : 1 ≤ D := Nat.succ_le_of_lt (Nat.factorial_pos M₂); let N : ℕ := M₂ * D
  let H : Type := {a₀ : ℚ // a₀ ≠ 0 ∧ Height.mulHeight₁ a₀ ≤ (M₁ : ℝ)}
  let _instFiniteH : Finite H := ((Rat.finite_setOf_mulHeight₁_le (M₁ : ℝ)).subset
    (t := {a₀ : ℚ | a₀ ≠ 0 ∧ Height.mulHeight₁ a₀ ≤ (M₁ : ℝ)}) fun _ ha ↦ ha.2).to_subtype
  let polyOf : (ι → ℤ) → (ι → Polynomial ℤ) := fun b i ↦ Polynomial.C (b i) * Polynomial.X ^ r i
  let F : Finset (ι → Polynomial ℤ) :=
    (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).image polyOf
  have hF : ∀ p ∈ F, ∀ i : ι, (p i).eval 0 = 0 := by
    intro p hp i; rcases Finset.mem_image.mp hp with ⟨b, _, rfl⟩
    simp [polyOf, zero_pow (Nat.one_le_iff_ne_zero.mp (hr i))]
  obtain ⟨B₀, K, hK1, hmono⟩ := Combinatorics.exists_mono_poly_addCommGroup (κ := H → κ) F hF
  refine ⟨max B₀ D, K, le_max_of_le_right hD1, hK1, fun c x₀ x ↦ ?_⟩
  let v : ι → ℚ := fun i ↦ (D : ℚ)⁻¹ * x i
  obtain ⟨u, k, _, hu, hk1, hk2, hbase, hshift⟩ := hmono x₀ v (fun q (a₀ : H) ↦ c (a₀.val * q))
  let d : ι → ℚ := fun i ↦ (u i : ℚ) / (D : ℚ)
  refine ⟨d, k, fun i ↦ Rat.mulHeight₁_intCast_div_natCast_le (hu i) hD1, hk1, hk2, ?_⟩
  intro a₀ a ha₀ ha₀M ha
  let a₀H : H := ⟨a₀, ha₀, ha₀M.trans (by exact_mod_cast le_max_left M 1)⟩
  have hex_b : ∀ i : ι, ∃ z : ℤ, |z| ≤ (N : ℤ) ∧ a i / a₀ = (z : ℚ) * (D : ℚ)⁻¹ := fun i ↦
    Rat.exists_int_abs_le_mul_inv_factorial_of_mulHeight₁_le <|
      (Rat.mulHeight₁_div_le (a i) a₀).trans <|
        (mul_le_mul (ha i) ha₀M (Height.mulHeight₁_nonneg a₀) (by positivity)).trans
          (by exact_mod_cast le_max_left (M * M) 1)
  let b : ι → ℤ := fun i ↦ (hex_b i).choose
  have hb_abs : ∀ i : ι, |b i| ≤ (N : ℤ) := fun i ↦ (hex_b i).choose_spec.1
  have hb_eq : ∀ i : ι, a i / a₀ = (b i : ℚ) * (D : ℚ)⁻¹ := fun i ↦ (hex_b i).choose_spec.2
  have hp_mem : polyOf b ∈ F := Finset.mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Icc.mpr ⟨neg_le_of_abs_le (hb_abs i), le_of_abs_le (hb_abs i)⟩, rfl⟩
  have heq_col : c (a₀ * (x₀ + ∑ i : ι, (u i + (polyOf b i).eval (k : ℤ)) • v i)) =
      c (a₀ * (x₀ + ∑ i : ι, u i • v i)) :=
    congrFun ((hshift (polyOf b) hp_mem).trans hbase.symm) a₀H
  have hsum_base : x₀ + ∑ i : ι, u i • v i = x₀ + ∑ i : ι, d i * x i :=
    congrArg (x₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp [v, d, zsmul_eq_mul, div_eq_mul_inv, mul_assoc])
  have hsum_shift : a₀ * (x₀ + ∑ i : ι, (u i + (polyOf b i).eval (k : ℤ)) • v i) =
      a₀ * (x₀ + ∑ i : ι, d i * x i) + ∑ i : ι, a i * (((k : ℚ) ^ r i) * x i) := by
    rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (a₀ * x₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hai : a₀ * ((b i : ℚ) * (D : ℚ)⁻¹) = a i := by rw [← hb_eq i, mul_div_cancel₀ _ ha₀]
    simp only [polyOf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, v, d, zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, div_eq_mul_inv]
    linear_combination ((k : ℚ) ^ r i * x i) * hai
  rw [← hsum_shift, ← hsum_base]; exact heq_col

private def expWeight {n E : ℕ} (e : Fin n → Fin (E + 1)) : ℕ :=
  ∑ j : Fin n, (e j : ℕ) * (E + 1) ^ (j : ℕ)

private lemma expWeight_succ {n E : ℕ} (e : Fin (n + 1) → Fin (E + 1)) :
    expWeight e = (e 0 : ℕ) + (E + 1) * expWeight (fun j : Fin n ↦ e j.succ) := by
  unfold expWeight; rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  exact congrArg ((e 0 : ℕ) + ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_succ, pow_succ]; ring)

private lemma expWeight_lt {n E : ℕ} (e : Fin n → Fin (E + 1)) : expWeight e < (E + 1) ^ n := by
  induction n with
  | zero => simp [expWeight]
  | succ n ih =>
    have h0 := (e 0).isLt; have htail := ih (fun j ↦ e j.succ)
    rw [expWeight_succ, pow_succ']; nlinarith

private lemma expWeight_injective {n E : ℕ} :
    Function.Injective (expWeight (n := n) (E := E)) := by
  induction n with
  | zero => intro e₁ e₂ _; exact Subsingleton.elim e₁ e₂
  | succ n ih =>
    intro e₁ e₂ h; rw [expWeight_succ, expWeight_succ] at h
    have h1 := (e₁ 0).isLt; have h2 := (e₂ 0).isLt
    have hle1 : expWeight (fun j ↦ e₁ j.succ) ≤ expWeight (fun j ↦ e₂ j.succ) := by
      by_contra hgt; push Not at hgt; have := Nat.mul_le_mul_left (E + 1) hgt; linarith
    have hle2 : expWeight (fun j ↦ e₂ j.succ) ≤ expWeight (fun j ↦ e₁ j.succ) := by
      by_contra hgt; push Not at hgt; have := Nat.mul_le_mul_left (E + 1) hgt; linarith
    have htail_val := le_antisymm hle1 hle2
    have h0_val : (e₁ 0 : ℕ) = (e₂ 0 : ℕ) := by rw [htail_val] at h; omega
    exact funext fun j ↦ Fin.cases (Fin.ext h0_val) (fun j' ↦ congrFun (ih htail_val) j') j

private lemma one_le_expWeight_of_ne_zero {n E : ℕ} {f : Fin n → Fin (E + 1)} (hf : f ≠ 0) :
    1 ≤ expWeight f := by
  by_contra hlt; have hzero : expWeight f = 0 := by omega
  exact hf (funext fun j ↦ Fin.ext <| (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hzero j
    (Finset.mem_univ j))).resolve_right (pow_pos (Nat.succ_pos E) (j : ℕ)).ne')

private abbrev NonzeroExp (n E : ℕ) : Type := {f : Fin n → Fin (E + 1) // f ≠ 0}

private abbrev TrailingIdx (n E w : ℕ) : Type :=
  {p : (Fin n → Fin (E + 1)) × NonzeroExp n E // expWeight p.1 ≤ w}

private def ratMonomial {n E : ℕ} (u : Fin n → ℚ) (e : Fin n → Fin (E + 1)) : ℚ :=
  ∏ j : Fin n, u j ^ (e j : ℕ)

private def trailingVec {n E : ℕ} (u : Fin n → ℚ) (e : Fin n → Fin (E + 1)) (w : ℕ)
    (p : TrailingIdx n E w) : ℚ :=
  ratMonomial u e * ratMonomial u p.val.2.val / ratMonomial u p.val.1

private def scaleTuple {n : ℕ} (E k : ℕ) (u : Fin n → ℚ) (j : Fin n) : ℚ :=
  (k : ℚ) ^ ((E + 1) ^ (j : ℕ)) * u j

private lemma one_le_ratMonomial {n E : ℕ} {u : Fin n → ℚ} (hu : ∀ j : Fin n, 1 < u j)
    (e : Fin n → Fin (E + 1)) : 1 ≤ ratMonomial u e :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun j _ ↦ one_le_pow₀ (hu j).le

private lemma ratMonomial_pos {n E : ℕ} {u : Fin n → ℚ} (hu : ∀ j : Fin n, 1 < u j)
    (e : Fin n → Fin (E + 1)) : 0 < ratMonomial u e :=
  zero_lt_one.trans_le (one_le_ratMonomial hu e)

private lemma ratMonomial_scaleTuple {n E : ℕ} (k : ℕ) (u : Fin n → ℚ)
    (e : Fin n → Fin (E + 1)) :
    ratMonomial (scaleTuple E k u) e = (k : ℚ) ^ expWeight e * ratMonomial u e := by
  unfold ratMonomial scaleTuple expWeight
  have hterm : ∀ j : Fin n, ((k : ℚ) ^ ((E + 1) ^ (j : ℕ)) * u j) ^ (e j : ℕ) =
      (k : ℚ) ^ ((e j : ℕ) * (E + 1) ^ (j : ℕ)) * u j ^ (e j : ℕ) :=
    fun j ↦ by rw [mul_pow, ← pow_mul, mul_comm ((E + 1) ^ (j : ℕ)) (e j : ℕ)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma scaleTuple_comp {n : ℕ} (E k₁ k₂ : ℕ) (u : Fin n → ℚ) :
    scaleTuple E k₂ (scaleTuple E k₁ u) = scaleTuple E (k₁ * k₂) u := by
  ext j; simp only [scaleTuple, Nat.cast_mul, mul_pow]; ring

private lemma trailingVec_scaleTuple {n E : ℕ} {k : ℕ} (hk : 1 ≤ k) (u : Fin n → ℚ)
    (e : Fin n → Fin (E + 1)) (p : TrailingIdx n E (expWeight e)) :
    trailingVec (scaleTuple E k u) e (expWeight e) p =
      (k : ℚ) ^ (expWeight e + expWeight p.val.2.val - expWeight p.val.1) *
        trailingVec u e (expWeight e) p := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hp1_ne : (k : ℚ) ^ expWeight p.val.1 ≠ 0 := pow_ne_zero _ hk_ne
  have hle : expWeight p.val.1 ≤ expWeight e + expWeight p.val.2.val :=
      p.property.trans (Nat.le_add_right _ _)
  unfold trailingVec; rw [ratMonomial_scaleTuple, ratMonomial_scaleTuple, ratMonomial_scaleTuple]
  have hpow : (k : ℚ) ^ expWeight e * (k : ℚ) ^ expWeight p.val.2.val =
      (k : ℚ) ^ expWeight p.val.1 *
        (k : ℚ) ^ (expWeight e + expWeight p.val.2.val - expWeight p.val.1) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  have hnum : ((k : ℚ) ^ expWeight e * ratMonomial u e) *
      ((k : ℚ) ^ expWeight p.val.2.val * ratMonomial u p.val.2.val) =
      (k : ℚ) ^ expWeight p.val.1 * ((k : ℚ) ^ (expWeight e +
          expWeight p.val.2.val - expWeight p.val.1) *
        (ratMonomial u e * ratMonomial u p.val.2.val)) := by
    linear_combination ratMonomial u e * ratMonomial u p.val.2.val * hpow
  rw [hnum, mul_div_mul_left _ _ hp1_ne, mul_div_assoc]

private lemma abs_le_natCast_of_mulHeight₁_le {q : ℚ} {B : ℕ}
    (hq : Height.mulHeight₁ q ≤ (B : ℝ)) : |q| ≤ (B : ℚ) := by
  have hmax : max q.num.natAbs q.den ≤ B := by
    exact_mod_cast (show (max q.num.natAbs q.den : ℝ) ≤ B by simpa [Rat.mulHeight₁_eq_max] using hq)
  rw [← q.num_div_den, abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_le_of_lt q.pos)).trans ?_
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast (le_max_left _ _).trans hmax

private lemma mulHeight₁_natCast_pow_le {k K m W : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (hm : m ≤ W) :
    Height.mulHeight₁ ((k : ℚ) ^ m) ≤ ((K ^ W : ℕ) : ℝ) := by
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.mp hk1⟩
  rw [Height.mulHeight₁_pow, Rat.mulHeight₁_natCast k]
  exact ((pow_le_pow_right₀ (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) hm).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkK : (k : ℝ) ≤ K) W)).trans_eq (by simp)

private lemma exists_trailing_weights_below {κ : Type*} [Finite κ] (n E m : ℕ) :
    ∀ {M_target : ℕ}, 1 ≤ M_target → ∃ M_req K_bound : ℕ, 1 ≤ M_req ∧ 1 ≤ K_bound ∧
      ∀ (c : ℚ → κ) (u : Fin n → ℚ), (∀ j : Fin n, 1 < u j) → ∀ (L : ℚ), 0 ≤ L →
        ∃ L_init : ℚ, 0 ≤ L_init ∧ ∀ (u_n : ℚ), L_init ≤ u_n →
          (∀ e'' : Fin n → Fin (E + 1), m ≤ expWeight e'' →
            DependsOnlyOnLeading c (M_req : ℝ) (u_n * ratMonomial u e'')
              (trailingVec u e'' (expWeight e''))) →
          ∃ (K_act : ℕ) (u'_n : ℚ), 1 ≤ K_act ∧ K_act ≤ K_bound ∧ L ≤ u'_n ∧
            ∀ e'' : Fin n → Fin (E + 1), DependsOnlyOnLeading c (M_target : ℝ)
              (u'_n * ratMonomial (scaleTuple E K_act u) e'')
              (trailingVec (scaleTuple E K_act u) e'' (expWeight e'')) := by
  induction m with
  | zero =>
    intro M_target hM
    refine ⟨M_target, 1, hM, le_rfl, fun c u _ L hL ↦ ⟨L, hL, fun u_n hu_n hlead ↦ ?_⟩⟩
    have hsc : scaleTuple E 1 u = u := by ext j; simp [scaleTuple]
    exact ⟨1, u_n, le_rfl, le_rfl, hu_n, fun e'' ↦ by simpa [hsc] using hlead e'' (Nat.zero_le _)⟩
  | succ m ih =>
    classical
    intro M_target hM; obtain ⟨M_mid, K_mid, hM_mid, hK_mid, h_ih⟩ := ih hM
    by_cases hex : ∃ e : Fin n → Fin (E + 1), expWeight e = m
    · let e : Fin n → Fin (E + 1) := hex.choose; have he : expWeight e = m := hex.choose_spec
      let W_max : ℕ := (E + 1) ^ n
      let r_e : TrailingIdx n E (expWeight e) → ℕ :=
        fun p ↦ expWeight e + expWeight p.val.2.val - expWeight p.val.1
      have hr_e : ∀ p : TrailingIdx n E (expWeight e), 1 ≤ r_e p := fun p ↦ by
        have h1 := one_le_expWeight_of_ne_zero p.val.2.property; have h2 :=
            p.property; dsimp only [r_e]; omega
      obtain ⟨B_step, K_step, hB_step, hK_step, hpow⟩ :=
        exists_dependsOnlyOnLeading_pow_shift (κ := κ) M_mid r_e hr_e
      let S_step : ℕ := K_step ^ (2 * W_max); let M_req : ℕ := 2 * (M_mid * S_step) ^ 2 * B_step
      have hM_req : 1 ≤ M_req := Nat.succ_le_of_lt (by dsimp only [M_req, S_step]; positivity)
      refine ⟨M_req, K_step * K_mid, hM_req, Nat.mul_pos hK_step hK_mid, fun c u hu L hL ↦ ?_⟩
      have hscale_gt : ∀ k : ℕ, 1 ≤ k → ∀ j : Fin n, 1 < scaleTuple E k u j := fun k hk j ↦
        (hu j).trans_le (le_mul_of_one_le_left (zero_lt_one.trans (hu j)).le
          (one_le_pow₀ (by exact_mod_cast hk)))
      let L_mid_of : {k : ℕ // k ∈ Finset.Icc 1 K_step} → ℚ := fun k ↦
        (h_ih c (scaleTuple E k.val u) (hscale_gt k.val
            (Finset.mem_Icc.mp k.property).1) L hL).choose
      have hL_mid_nn : ∀ k : {k : ℕ // k ∈ Finset.Icc 1 K_step}, 0 ≤ L_mid_of k := fun k ↦
        (h_ih c (scaleTuple E k.val u) (hscale_gt k.val
            (Finset.mem_Icc.mp k.property).1) L hL).choose_spec.1
      let L_mid_max : ℚ := ∑ k : {k : ℕ // k ∈ Finset.Icc 1 K_step}, L_mid_of k
      let C_shift : ℚ :=
          ∑ p : TrailingIdx n E (expWeight e), (B_step : ℚ) * ratMonomial u p.val.2.val
      have hL_max_nn : 0 ≤ L_mid_max := Finset.sum_nonneg fun k _ ↦ hL_mid_nn k
      have hC_nn : 0 ≤ C_shift :=
        Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (ratMonomial_pos hu p.val.2.val).le
      let L_init : ℚ := (K_step : ℚ) ^ m * L_mid_max + C_shift
      refine ⟨L_init, add_nonneg (mul_nonneg (by positivity) hL_max_nn) hC_nn, ?_⟩
      intro u_n hu_n h_above
      obtain ⟨d, k, hd, hk1, hk2, hlead_e⟩ :=
        hpow c (u_n * ratMonomial u e) (trailingVec u e (expWeight e))
      let shift : ℚ :=
        ∑ p : TrailingIdx n E (expWeight e), d p *
            (ratMonomial u p.val.2.val / ratMonomial u p.val.1)
      have hshift_abs : |shift| ≤ C_shift :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p _ ↦ by
          have hfrac0 : 0 ≤ ratMonomial u p.val.2.val / ratMonomial u p.val.1 :=
            div_nonneg (ratMonomial_pos hu _).le (ratMonomial_pos hu _).le
          rw [abs_mul, abs_of_nonneg hfrac0]
          exact mul_le_mul (abs_le_natCast_of_mulHeight₁_le (hd p))
            (div_le_self (ratMonomial_pos hu _).le (one_le_ratMonomial hu _)) hfrac0 (by positivity)
      let k_sub : {k' : ℕ // k' ∈ Finset.Icc 1 K_step} := ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩⟩
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk1)
      have hkpow_pos : (0 : ℚ) < (k : ℚ) ^ m := pow_pos (by exact_mod_cast hk1) m
      let u_n1 : ℚ := ((k : ℚ) ^ m)⁻¹ * (u_n + shift)
      have hu_n1_ge : L_mid_of k_sub ≤ u_n1 := by
        have hk_le_max := Finset.single_le_sum (fun k' _ ↦ hL_mid_nn k') (Finset.mem_univ k_sub)
        have hmul_le : (k : ℚ) ^ m * L_mid_of k_sub ≤ (K_step : ℚ) ^ m * L_mid_max :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk2) m)
            hk_le_max (hL_mid_nn k_sub) (by positivity)
        have hneg : -C_shift ≤ shift := neg_le_of_abs_le hshift_abs
        simpa [u_n1, inv_mul_cancel_left₀ hkpow_pos.ne'] using
          mul_le_mul_of_nonneg_left (by dsimp only [L_init] at hu_n; linarith :
            (k : ℚ) ^ m * L_mid_of k_sub ≤ u_n + shift) (inv_nonneg.mpr hkpow_pos.le)
      have hlead_m : ∀ e'' : Fin n → Fin (E + 1), m ≤ expWeight e'' →
          DependsOnlyOnLeading c (M_mid : ℝ) (u_n1 * ratMonomial (scaleTuple E k u) e'')
            (trailingVec (scaleTuple E k u) e'' (expWeight e'')) := by
        intro e'' hm_le
        have hlhs_gen : u_n1 * ratMonomial (scaleTuple E k u) e'' =
            (k : ℚ) ^ (expWeight e'' - m) * ((u_n + shift) * ratMonomial u e'') := by
          rw [ratMonomial_scaleTuple, show (k : ℚ) ^ expWeight e'' =
            (k : ℚ) ^ m * (k : ℚ) ^ (expWeight e'' - m) by rw [← pow_add, Nat.add_sub_of_le hm_le]]
          dsimp only [u_n1]; have := hkpow_pos.ne'; field_simp
        rw [hlhs_gen, show trailingVec (scaleTuple E k u) e'' (expWeight e'') =
          fun q ↦ (k : ℚ) ^ (expWeight e'' + expWeight q.val.2.val - expWeight q.val.1) *
            trailingVec u e'' (expWeight e'') q from
          funext fun q ↦ trailingVec_scaleTuple hk1 u e'' q]
        rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
        · obtain rfl : e'' = e := expWeight_injective (hm_eq.symm.trans he.symm)
          have hsum_e : (u_n + shift) * ratMonomial u e = u_n * ratMonomial u e +
              ∑ p : TrailingIdx n E (expWeight e), d p * trailingVec u e (expWeight e) p := by
            rw [add_mul, Finset.sum_mul]
            exact congrArg (u_n * ratMonomial u e + ·)
              (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [trailingVec]; ring)
          have h0 : expWeight e - m = 0 := by omega
          rw [h0, pow_zero, one_mul, hsum_e]; exact hlead_e
        · have hprev := h_above e'' hm_lt
          let d_ext : TrailingIdx n E (expWeight e'') → ℚ :=
            fun q ↦ if hq : expWeight q.val.1 ≤ expWeight e then d ⟨q.val, hq⟩ else 0
          have hd_ext : ∀ q : TrailingIdx n E (expWeight e''),
              Height.mulHeight₁ (d_ext q) ≤ (B_step : ℝ) := fun q ↦ by
            dsimp only [d_ext]; split_ifs with hq
            · exact hd ⟨q.val, hq⟩
            · simpa [Height.mulHeight₁_zero] using (by exact_mod_cast hB_step : (1 : ℝ) ≤ B_step)
          have hshift_eq : (u_n + shift) * ratMonomial u e'' = u_n * ratMonomial u e'' +
              ∑ q : TrailingIdx n E (expWeight e''),
                d_ext q * trailingVec u e'' (expWeight e'') q := by
            let emb : TrailingIdx n E (expWeight e) → TrailingIdx n E (expWeight e'') :=
              fun p ↦ ⟨p.val, p.property.trans (he.trans_le hm_le)⟩
            rw [sum_comp_injective_of_zero emb (fun _ _ hp ↦ Subtype.ext (Subtype.mk.inj hp))
              (fun q ↦ d_ext q * trailingVec u e'' (expWeight e'') q) fun q hnot ↦ by
                have hle_not : ¬ expWeight q.val.1 ≤ expWeight e := fun hq ↦ hnot ⟨⟨q.val, hq⟩, rfl⟩
                simp [d_ext, hle_not], add_mul, Finset.sum_mul]
            refine congrArg (u_n * ratMonomial u e'' + ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
            have hp2 : expWeight p.val.1 ≤ expWeight e := p.property
            simp only [emb, d_ext, trailingVec, hp2, ↓reduceDIte]; ring
          have hs₀_h : Height.mulHeight₁ ((k : ℚ) ^ (expWeight e'' - m)) ≤ (S_step : ℝ) := by
            have := expWeight_lt e''; exact mulHeight₁_natCast_pow_le hk1 hk2 (by omega)
          have hs_h : ∀ q : TrailingIdx n E (expWeight e''),
              Height.mulHeight₁ ((k : ℚ) ^ (expWeight e'' +
                  expWeight q.val.2.val - expWeight q.val.1)) ≤
                (S_step : ℝ) := fun q ↦ by
            have := expWeight_lt e''; have := expWeight_lt q.val.2.val
            exact mulHeight₁_natCast_pow_le hk1 hk2 (by omega)
          rw [show (M_req : ℝ) = 2 * ((M_mid : ℝ) * (S_step : ℝ)) ^ 2 * (B_step : ℝ) by
            dsimp only [M_req]; push_cast; ring] at hprev
          rw [hshift_eq]
          exact hprev.rescale_add_sum (by exact_mod_cast hB_step) (pow_ne_zero _ hk_ne)
            hs₀_h hs_h hd_ext
      obtain ⟨K_rem, u'_n, hK_rem1, hK_rem2, hu'_n, hfinal⟩ :=
        (h_ih c (scaleTuple E k u) (hscale_gt k hk1) L hL).choose_spec.2 u_n1 hu_n1_ge hlead_m
      exact ⟨k * K_rem, u'_n, Nat.mul_pos hk1 hK_rem1, Nat.mul_le_mul hk2 hK_rem2, hu'_n,
        fun e'' ↦ by simpa [scaleTuple_comp] using hfinal e''⟩
    · refine ⟨M_mid, K_mid, hM_mid, hK_mid, fun c u hu L hL ↦ ?_⟩
      obtain ⟨L_init, hL_init, hstep⟩ := h_ih c u hu L hL
      refine ⟨L_init, hL_init, fun u_n hu_n h_above ↦ hstep u_n hu_n fun e'' hm_le ↦ ?_⟩
      have hne : expWeight e'' ≠ m := fun heq ↦ hex ⟨e'', heq⟩
      exact h_above e'' (by omega)

private lemma sum_mul_pow_le {E : ℕ} (i : ℕ) :
    (∑ m ∈ Finset.range i, E * (E + 1) ^ m) ≤ (E + 1) ^ i := by
  induction i with | zero => simp | succ i ih => rw [Finset.sum_range_succ, pow_succ']; nlinarith

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]; have h0 := hf a (Finset.mem_cons_self a s)
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
        fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      (h0.trans (hfg a (Finset.mem_cons_self a s)))

private lemma prod_subset_univ_le {ι : Type*} [Fintype ι] (U : Finset ι) {f : ι → ℚ}
    (hf : ∀ i : ι, 1 ≤ f i) : (∏ i ∈ U, f i) ≤ ∏ i : ι, f i := by
  classical
  rw [← show (∏ i : ι, if i ∈ U then f i else 1) = ∏ i ∈ U, f i by simp [Finset.prod_ite_mem]]
  exact prod_le_prod_nonneg Finset.univ
    (fun i _ ↦ by by_cases hi : i ∈ U <;> simp [hi]; linarith [hf i])
    fun i _ ↦ by by_cases hi : i ∈ U <;> simp [hi, hf i]

private lemma strictMono_snoc {n : ℕ} {u : Fin n → ℚ} {x : ℚ} (hu : StrictMono u)
    (hx : ∀ j : Fin n, u j < x) : StrictMono (Fin.snoc u x) := by
  intro a b; refine Fin.lastCases ?_ (fun jb ↦ ?_) b
  · exact Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _)) (fun ja _ ↦ by simpa using hx ja) a
  · refine Fin.lastCases (fun hab ↦ absurd hab (not_lt_of_ge (Fin.le_last _))) (fun ja hab ↦ ?_) a
    simpa using hu (Fin.castSucc_lt_castSucc_iff.mp hab)

private def subTuple {m : ℕ} (v : Fin m → ℚ) (i : Fin m) (j : Fin i.val) : ℚ :=
  v (j.castLT (j.isLt.trans i.isLt))

private lemma subTuple_snoc_last {n : ℕ} (u : Fin n → ℚ) (x : ℚ) :
    subTuple (Fin.snoc u x) (Fin.last n) = u := by
  ext j; simp [subTuple, show j.castLT (j.isLt.trans (Fin.last n).isLt) = j.castSucc from rfl]

private lemma subTuple_snoc_castSucc {n : ℕ} (u : Fin n → ℚ) (x : ℚ) (i₀ : Fin n) :
    subTuple (Fin.snoc u x) i₀.castSucc = subTuple u i₀ := by
  ext j; simp [subTuple,
    show j.castLT (j.isLt.trans i₀.castSucc.isLt) =
        (j.castLT (j.isLt.trans i₀.isLt)).castSucc from rfl]

/-- **Bounded-exponent leading-term tuple theorem**: for finite `κ`, `n E M : ℕ`, and `c : ℚ → κ`,
there exists a strictly increasing tuple `u : Fin n → ℚ` with `1 < u i`, super-monomial growth
`(∏ j ∈ U, u j ^ E) < u i`, and leading-term color dependence at height `M` for every bounded-
exponent monomial `u i * ∏ j < i, u j ^ (e j)` against all nontrivial monomials in earlier
coordinates. -/
theorem exists_strictMono_pos_dependsOnlyOnLeading_boundedExp
    {κ : Type*} [Finite κ] (n E M : ℕ) (c : ℚ → κ) :
    ∃ u : Fin n → ℚ, (∀ i : Fin n, 1 < u i) ∧ StrictMono u ∧
      (∀ (i : Fin n) (U : Finset (Fin i.val)),
        (∏ j ∈ U, u (j.castLT (j.isLt.trans i.isLt)) ^ E) < u i) ∧
      ∀ (i : Fin n) (e : Fin i.val → Fin (E + 1)),
        DependsOnlyOnLeading c (M : ℝ)
          (u i * ∏ j : Fin i.val, u (j.castLT (j.isLt.trans i.isLt)) ^ (e j : ℕ))
          (fun f : {f : Fin i.val → Fin (E + 1) // f ≠ 0} ↦
            ∏ j : Fin i.val, u (j.castLT (j.isLt.trans i.isLt)) ^ (f.val j : ℕ)) := by
  suffices hmain : ∀ M₀ : ℕ, ∃ u : Fin n → ℚ, (∀ i : Fin n, 1 < u i) ∧ StrictMono u ∧
      (∀ (i : Fin n) (U : Finset (Fin i.val)), (∏ j ∈ U, subTuple u i j ^ E) < u i) ∧
      ∀ (i : Fin n) (e : Fin i.val → Fin (E + 1)), DependsOnlyOnLeading c (M₀ : ℝ)
        (u i * ratMonomial (subTuple u i) e)
        (fun f : NonzeroExp i.val E ↦ ratMonomial (subTuple u i) f.val) from hmain M
  induction n with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro M₀; let M₁ : ℕ := max M₀ 1; let W_max : ℕ := (E + 1) ^ n
    obtain ⟨M_req, K_bound, _, hK_bound, hweights⟩ :=
      exists_trailing_weights_below (κ := κ) n E W_max (le_max_right M₀ 1)
    let S_prev : ℕ := K_bound ^ (2 * W_max)
    obtain ⟨u, hu_gt1, hu_mono, hu_dom, hu_lead⟩ := ih (M₁ * S_prev)
    let U_bound : Fin n → ℚ := fun j ↦ (K_bound : ℚ) ^ W_max * u j
    let L_final : ℚ := 2 + (∑ j : Fin n, U_bound j) + ∏ j : Fin n, U_bound j ^ E
    have hU_pos : ∀ j : Fin n, 0 < U_bound j := fun j ↦
      mul_pos (pow_pos (by exact_mod_cast hK_bound) W_max) (zero_lt_one.trans (hu_gt1 j))
    have hsum_nn : (0 : ℚ) ≤ ∑ j : Fin n, U_bound j := Finset.sum_nonneg fun j _ ↦ (hU_pos j).le
    have hprod_nn : (0 : ℚ) ≤ ∏ j : Fin n, U_bound j ^ E :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hU_pos j).le E
    obtain ⟨L_init, _, hrun⟩ := hweights c u hu_gt1 L_final (by dsimp only [L_final]; linarith)
    obtain ⟨K_act, u'_n, hK_act1, hK_act2, hu'_n, hlead_last⟩ := hrun L_init le_rfl
      fun e'' hge ↦ absurd (expWeight_lt e'') (not_lt_of_ge hge)
    let u' : Fin n → ℚ := scaleTuple E K_act u
    have hu'_gt1 : ∀ j : Fin n, 1 < u' j := fun j ↦
      (hu_gt1 j).trans_le (le_mul_of_one_le_left (zero_lt_one.trans (hu_gt1 j)).le
        (one_le_pow₀ (by exact_mod_cast hK_act1)))
    have hu'_le_bound : ∀ j : Fin n, u' j ≤ U_bound j := fun j ↦
      mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by exact_mod_cast hK_act1)
        (pow_le_pow_right₀ (Nat.succ_pos E) j.isLt.le)).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK_act2) W_max))
        (zero_lt_one.trans (hu_gt1 j)).le
    have hu'_mono : StrictMono u' := fun ja jb hlt ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hK_act1)
        (pow_le_pow_right₀ (Nat.succ_pos E) hlt.le)) (zero_lt_one.trans (hu_gt1 ja)).le).trans_lt
        (mul_lt_mul_of_pos_left (hu_mono hlt) (pow_pos (by exact_mod_cast hK_act1) _))
    have hu'_lt_last : ∀ j : Fin n, u' j < u'_n := fun j ↦ by
      have := Finset.single_le_sum (fun m _ ↦ (hU_pos m).le) (Finset.mem_univ j)
      exact (hu'_le_bound j).trans_lt
        ((by dsimp only [L_final]; linarith : U_bound j < L_final).trans_le hu'_n)
    let u_full : Fin (n + 1) → ℚ := Fin.snoc u' u'_n
    refine ⟨u_full, ?_, strictMono_snoc hu'_mono hu'_lt_last, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ by simpa [u_full] using hu'_gt1 j) i
      simpa [u_full] using (by dsimp only [L_final]; linarith : (1 : ℚ) < L_final).trans_le hu'_n
    · intro i; refine Fin.lastCases (fun U ↦ ?_) (fun i₀ U ↦ ?_) i
      · have hp1 := prod_subset_univ_le U (f := fun j : Fin n ↦ u' j ^ E)
          fun j ↦ one_le_pow₀ (hu'_gt1 j).le
        have hp2 := prod_le_prod_nonneg Finset.univ
          (fun j _ ↦ pow_nonneg (zero_lt_one.trans (hu'_gt1 j)).le E)
          fun j _ ↦ pow_le_pow_left₀ (zero_lt_one.trans (hu'_gt1 j)).le (hu'_le_bound j) E
        have hlt_L : (∏ j : Fin n, U_bound j ^ E) < L_final := by dsimp only [L_final]; linarith
        simpa [u_full, subTuple_snoc_last] using (hp1.trans hp2).trans_lt (hlt_L.trans_le hu'_n)
      · have hfactor : ∀ j : Fin i₀.val, subTuple u' i₀ j ^ E =
            (K_act : ℚ) ^ (E * (E + 1) ^ (j : ℕ)) * subTuple u i₀ j ^ E := fun j ↦ by
          dsimp only [subTuple, u', scaleTuple]; rw [mul_pow, ← pow_mul, mul_comm ((E + 1) ^ _) E]
          rfl
        have hk_le : (K_act : ℚ) ^ (∑ j ∈ U, E * (E + 1) ^ (j : ℕ)) ≤
            (K_act : ℚ) ^ ((E + 1) ^ (i₀ : ℕ)) :=
          pow_le_pow_right₀ (by exact_mod_cast hK_act1) <|
            (Finset.sum_le_sum_of_subset (Finset.subset_univ U)).trans
              ((Fin.sum_univ_eq_sum_range _ i₀.val).trans_le (sum_mul_pow_le i₀.val))
        have hprod_pos : (0 : ℚ) < ∏ j ∈ U, subTuple u i₀ j ^ E :=
          Finset.prod_pos fun j _ ↦ pow_pos (zero_lt_one.trans (hu_gt1 _)) E
        have hlt_i₀ : (∏ j ∈ U, subTuple u' i₀ j ^ E) < u' i₀ := by
          simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          exact (mul_le_mul_of_nonneg_right hk_le hprod_pos.le).trans_lt
            (mul_lt_mul_of_pos_left (hu_dom i₀ U) (pow_pos (by exact_mod_cast hK_act1) _))
        simpa [u_full, subTuple_snoc_castSucc] using hlt_i₀
    · intro i; have hM₀_le : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_left M₀ 1
      refine Fin.lastCases (fun e ↦ ?_) (fun i₀ e ↦ ?_) i
      · let emb : NonzeroExp n E → TrailingIdx n E (expWeight e) := fun f ↦ ⟨(e, f), le_rfl⟩
        have hcomp := ((hlead_last e).comp_injective emb
          (fun _ _ hf ↦ congrArg (fun q : TrailingIdx n E (expWeight e) ↦ q.val.2) hf)
          (y := fun f : NonzeroExp n E ↦ ratMonomial u' f.val) fun f ↦ by
            dsimp only [emb, trailingVec]
            exact (mul_div_cancel_left₀ (ratMonomial u' f.val)
              (ratMonomial_pos hu'_gt1 e).ne').symm).mono_height hM₀_le
        change DependsOnlyOnLeading c (M₀ : ℝ)
          (u_full (Fin.last n) * ratMonomial (subTuple u_full (Fin.last n)) e)
          (fun f : NonzeroExp n E ↦ ratMonomial (subTuple u_full (Fin.last n)) f.val)
        rw [show u_full (Fin.last n) = u'_n from Fin.snoc_last _ _, subTuple_snoc_last]
        exact hcomp
      · change DependsOnlyOnLeading c (M₀ : ℝ)
          (u_full i₀.castSucc * ratMonomial (subTuple u_full i₀.castSucc) e)
          (fun f : NonzeroExp i₀.val E ↦ ratMonomial (subTuple u_full i₀.castSucc) f.val)
        have hu'_sub : subTuple u' i₀ = scaleTuple E K_act (subTuple u i₀) := rfl
        have hk_ne : (K_act : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK_act1)
        have hi₀_pow : (E + 1) ^ i₀.val ≤ W_max := pow_le_pow_right₀ (Nat.succ_pos E) i₀.isLt.le
        let s₀ : ℚ := (K_act : ℚ) ^ ((E + 1) ^ i₀.val + expWeight e)
        have hs₀_le : Height.mulHeight₁ s₀ ≤ (S_prev : ℝ) := by
          have he_lt : expWeight e < (E + 1) ^ i₀.val := by simpa using expWeight_lt e
          exact mulHeight₁_natCast_pow_le hK_act1 hK_act2 (by omega)
        let s : NonzeroExp i₀.val E → ℚ := fun f ↦ (K_act : ℚ) ^ expWeight f.val
        have hs_le : ∀ f : NonzeroExp i₀.val E, Height.mulHeight₁ (s f) ≤ (S_prev : ℝ) := fun f ↦ by
          have := expWeight_lt f.val; exact mulHeight₁_natCast_pow_le hK_act1 hK_act2 (by omega)
        have hprev : DependsOnlyOnLeading c ((M₁ : ℝ) * (S_prev : ℝ))
            (u i₀ * ratMonomial (subTuple u i₀) e)
            (fun f : NonzeroExp i₀.val E ↦ ratMonomial (subTuple u i₀) f.val) := by
          rw [← Nat.cast_mul M₁ S_prev]; exact hu_lead i₀ e
        have hlhs_i₀ : u' i₀ * ratMonomial (subTuple u' i₀) e =
            s₀ * (u i₀ * ratMonomial (subTuple u i₀) e) := by
          rw [hu'_sub, ratMonomial_scaleTuple]; dsimp only [u', scaleTuple, s₀]; rw [pow_add]; ring
        have hrhs_i₀ : (fun f : NonzeroExp i₀.val E ↦ ratMonomial (subTuple u' i₀) f.val) =
            fun f : NonzeroExp i₀.val E ↦ s f * ratMonomial (subTuple u i₀) f.val := by
          ext f; rw [hu'_sub, ratMonomial_scaleTuple]
        rw [show u_full i₀.castSucc = u' i₀ from Fin.snoc_castSucc _ _ _, subTuple_snoc_castSucc,
          hlhs_i₀, hrhs_i₀]
        exact (hprev.rescale (pow_ne_zero _ hk_ne) hs₀_le hs_le).mono_height hM₀_le

/-! ### 4. Concrete positive and hypothesis-sharpness witnesses -/

/-- Two-coloring of `ℚ` given by the parity `(⌊q⌋ mod 2)` of the integer floor of `q`. -/
def floorParityColoring (q : ℚ) : Fin 2 := ⟨(⌊q⌋ % 2).toNat, by omega⟩

theorem floorParityColoring_def :
    floorParityColoring = fun q : ℚ ↦ ⟨(⌊q⌋ % 2).toNat, by omega⟩ := by rfl

@[simp, grind =] theorem floorParityColoring_apply (q : ℚ) :
    (floorParityColoring q : ℕ) = (⌊q⌋ % 2).toNat := by rfl

/-- `floorParityColoring` is surjective onto `Fin 2`. -/
theorem surjective_floorParityColoring : Function.Surjective floorParityColoring := fun c ↦ by
  fin_cases c; exacts [⟨0, Fin.ext (by simp)⟩, ⟨1, Fin.ext (by simp)⟩]

/-- Explicit concrete witness: at height bound `M = 1`, `floorParityColoring` depends only on the
leading term `1 / 2` against the trailing rational `1 / 4`. -/
theorem dependsOnlyOnLeading_floorParityColoring_half :
    DependsOnlyOnLeading floorParityColoring 1 (1 / 2) (fun _ : Fin 1 ↦ 1 / 4) := by
  intro a₀ a ha₀ ha₀M ha
  obtain ⟨ha0_lo, ha0_hi⟩ := abs_le.mp
    (by simpa using abs_le_natCast_of_mulHeight₁_le (B := 1) (by simpa using ha 0))
  have hmax : max a₀.num.natAbs a₀.den ≤ 1 := by
    exact_mod_cast (show (max a₀.num.natAbs a₀.den : ℝ) ≤ 1 by
      simpa [Rat.mulHeight₁_eq_max] using ha₀M)
  have hden_eq : a₀.den = 1 :=
    le_antisymm ((le_max_right _ _).trans hmax) (Nat.succ_le_of_lt a₀.pos)
  have hnum_le : a₀.num.natAbs ≤ 1 := (le_max_left _ _).trans hmax
  have hnum_ne : a₀.num ≠ 0 := fun h0 ↦ ha₀ (Rat.num_eq_zero.mp h0)
  have ha₀_cases : a₀ = 1 ∨ a₀ = -1 := by
    rw [← a₀.num_div_den, hden_eq, Nat.cast_one, div_one]
    rcases (by omega : a₀.num = 1 ∨ a₀.num = -1) with h1 | h1 <;> simp [h1]
  rcases ha₀_cases with rfl | rfl
  · have hf1 : ⌊(1 : ℚ) * (1 / 2) + ∑ i : Fin 1, a i * (1 / 4)⌋ = 0 := by
      rw [Fin.sum_univ_one, Int.floor_eq_iff]; norm_num; constructor <;> linarith
    have hf2 : ⌊(1 : ℚ) * (1 / 2)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    apply Fin.ext; rw [floorParityColoring_apply, floorParityColoring_apply, hf1, hf2]
  · have hf1 : ⌊(-1 : ℚ) * (1 / 2) + ∑ i : Fin 1, a i * (1 / 4)⌋ = -1 := by
      rw [Fin.sum_univ_one, Int.floor_eq_iff]; norm_num; constructor <;> linarith
    have hf2 : ⌊(-1 : ℚ) * (1 / 2)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
    apply Fin.ext; rw [floorParityColoring_apply, floorParityColoring_apply, hf1, hf2]

/-- Concrete two-variable bounded-exponent instantiation on `floorParityColoring`. -/
theorem exists_strictMono_pos_dependsOnlyOnLeading_floorParityColoring :
    Function.Surjective floorParityColoring ∧ ∃ u : Fin 2 → ℚ, 1 < u 0 ∧ u 0 < u 1 ∧
      DependsOnlyOnLeading floorParityColoring 2 (u 1)
        (fun _ : {f : Fin 1 → Fin 2 // f ≠ 0} ↦ u 0) := by
  refine ⟨surjective_floorParityColoring, ?_⟩
  obtain ⟨u, hu1, humono, _, hlead⟩ :=
    exists_strictMono_pos_dependsOnlyOnLeading_boundedExp 2 1 2 floorParityColoring
  refine ⟨u, hu1 0, humono (by decide : (0 : Fin 2) < 1), ?_⟩
  have h1 := hlead 1 0
  have hlead_eq :
      u 1 * (∏ j : Fin 1, u (j.castLT (j.isLt.trans (1 : Fin 2).isLt)) ^ (0 : ℕ)) = u 1 := by simp
  have htrail : (fun f : {f : Fin 1 → Fin 2 // f ≠ 0} ↦
      ∏ j : Fin 1, u (j.castLT (j.isLt.trans (1 : Fin 2).isLt)) ^ (f.val j : ℕ)) = fun _ ↦ u 0 := by
    ext f; rw [Fin.prod_univ_one]
    have hf0_ne : f.val 0 ≠ 0 := fun h0 ↦ f.property (funext fun j ↦ Subsingleton.elim j 0 ▸ h0)
    have hf0_val : (f.val 0 : ℕ) = 1 := by
      have := (f.val 0).isLt; have : (f.val 0 : ℕ) ≠ 0 := fun h ↦ hf0_ne (Fin.ext h); omega
    rw [hf0_val, pow_one, show (0 : Fin 1).castLT ((0 : Fin 1).isLt.trans (1 : Fin 2).isLt) =
        0 by rfl]
  change DependsOnlyOnLeading floorParityColoring 2
    (u 1 * ∏ j : Fin 1, u (j.castLT (j.isLt.trans (1 : Fin 2).isLt)) ^ (0 : ℕ)) _ at h1
  rw [hlead_eq] at h1; exact htrail ▸ h1

/-- **Sharpness of `a₀ ≠ 0` in `DependsOnlyOnLeading`**: on `(1 / 2, fun _ ↦ 1 / 4)` where
`DependsOnlyOnLeading floorParityColoring 1` holds, taking `a₀ = 0` and `a = -1` (both of height
`1 ≤ 1`) separates `floorParityColoring (-1 / 4) = 1` from `floorParityColoring 0 = 0`. -/
theorem not_dependsOnlyOnLeading_at_zero_floorParityColoring :
    DependsOnlyOnLeading floorParityColoring 1 (1 / 2) (fun _ : Fin 1 ↦ 1 / 4) ∧
      Height.mulHeight₁ (0 : ℚ) ≤ 1 ∧ (∀ _ : Fin 1, Height.mulHeight₁ (-1 : ℚ) ≤ 1) ∧
      floorParityColoring ((0 : ℚ) * (1 / 2) + ∑ _ : Fin 1, (-1 : ℚ) * (1 / 4)) ≠
        floorParityColoring ((0 : ℚ) * (1 / 2)) := by
  refine ⟨dependsOnlyOnLeading_floorParityColoring_half, by simp [Height.mulHeight₁_zero],
    fun _ ↦ by simp [Height.mulHeight₁_neg, Height.mulHeight₁_one], fun heq ↦ ?_⟩
  have hf_neg : ⌊(0 : ℚ) * (1 / 2) + ∑ _ : Fin 1, (-1 : ℚ) * (1 / 4)⌋ = -1 := by
    rw [Fin.sum_univ_one, Int.floor_eq_iff]; norm_num
  have hval := congrArg Fin.val heq
  rw [floorParityColoring_apply, floorParityColoring_apply, hf_neg,
    show ⌊(0 : ℚ) * (1 / 2)⌋ = 0 by simp] at hval
  omega

/-- **Sharpness of `[Finite κ]` in `exists_dependsOnlyOnLeading_pow_shift`**: for `id : ℚ → ℚ`,
no rational shift `d : Fin 1 → ℚ` and `k ≥ 1` satisfy `DependsOnlyOnLeading id 1`. -/
theorem not_exists_dependsOnlyOnLeading_pow_shift_id :
    ¬ ∃ (d : Fin 1 → ℚ) (k : ℕ), 1 ≤ k ∧
      DependsOnlyOnLeading (id : ℚ → ℚ) 1 (1 + ∑ i : Fin 1, d i * 1)
        (fun _ : Fin 1 ↦ ((k : ℚ) ^ 1) * 1) := by
  rintro ⟨d, k, hk1, hlead⟩
  have heval := hlead.eval_one_add le_rfl (a := fun _ : Fin 1 ↦ 1)
    (fun _ ↦ by simp [Height.mulHeight₁_one])
  simp only [id_eq, Fin.sum_univ_one, mul_one, pow_one] at heval
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  linarith

end Combinatorics

end
