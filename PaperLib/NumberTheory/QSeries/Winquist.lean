module

public import PaperLib.NumberTheory.QSeries.AnalyticTheta
public import PaperLib.NumberTheory.QSeries.Positivity

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Winquist's Identity, Formal Winquist Series, and Arithmetic $q$-Pochhammer Evaluation Bridges

This module proves Winquist's two-variable product-to-sum identity over `ℂ`, develops the formal
Laurent series `LaurentSeries.winquistSeries` over commutative rings with vanishing, parity, shift,
and swap laws in `ℤ⸨X⸩`, and establishes normed-field `QSeries.HasAbsLaurentSum` bridges for
arithmetic-progression $q$-Pochhammer products and partition generating series.

## Main declarations
* Analytic Winquist product (`QSeries`): `winquistProd`, `winquistProd_def`,
  `winquistProd_one_{left,right}`, `winquistProd_self`, `winquistProd_inv_right`,
  `winquistProd_zero_right`, `winquistProd_swap`, `winquistProd_mul_base_{left,right}`,
  `winquistProd_zpow_shift_{left,right}`, `winquistProd_eq`.
* Formal Winquist series (`LaurentSeries`, `QSeries`): `winquistSeries`, `winquistSeries_def`,
  `winquistSeries_{expand,map,self}`, `winquistSeries_shift_{left,right}`,
  `hasAbsLaurentSum_winquistSeries`, `winquistSeries_eq_zero_of_dvd_{left,right,add,sub}`,
  `two_dvd_coeff_winquistSeries_of_dvd_{left,right,add,sub}`, `winquistSeries_swap`.
* Partition majorants and $q$-Pochhammer bridges (`PowerSeries`, `QSeries`):
  `natAbs_coeff_{restrictedPartitionSeries,distinctPartitionSeries}_le_card`,
  `natAbs_coeff_{distinctSignedPartitionSeries,invQPochInfSeries}_le_card`,
  `hasAbsLaurentSum_{coe_powerSeries,distinctSigned_arith,distinct_arith,invQPochInfSeries}`.

## References

* Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye, *The $p$-Dissection of a Product
  of Quintuple Products*, arXiv:2603.04666 (2026) (source licensed under CC BY 4.0).
-/

public section
open scoped LaurentSeries PowerSeries

/-! ### Part 1: Analytic Winquist Product and Winquist's Identity -/

namespace QSeries
section WinquistProdDefs
variable {𝕜 : Type*} [NormedField 𝕜]

/-- The analytic Winquist product $W(a, b; q) = \langle a; q \rangle_\infty
\langle b; q \rangle_\infty \langle a b; q \rangle_\infty \langle a / b; q \rangle_\infty
(q; q)_\infty^{-2}$ over a normed field `𝕜`. -/
noncomputable def winquistProd (a b q : 𝕜) : 𝕜 :=
  thetaBracket a q * thetaBracket b q * thetaBracket (a * b) q * thetaBracket (a / b) q *
    (TauCeti.qPochhammerInf q q)⁻¹ ^ 2

/-- Definitional unfolding of `QSeries.winquistProd`. -/
theorem winquistProd_def (a b q : 𝕜) :
    winquistProd a b q = thetaBracket a q * thetaBracket b q * thetaBracket (a * b) q *
      thetaBracket (a / b) q * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2 := by rfl

/-- Vanishing of `QSeries.winquistProd` at `a = 1`. -/
@[simp, grind =] theorem winquistProd_one_left (b q : 𝕜) : winquistProd 1 b q = 0 := by
  simp [winquistProd_def]

/-- Vanishing of `QSeries.winquistProd` at `b = 1`. -/
@[simp, grind =] theorem winquistProd_one_right (a q : 𝕜) : winquistProd a 1 q = 0 := by
  simp [winquistProd_def]

/-- Vanishing of `QSeries.winquistProd` on the diagonal `b = a` for `a ≠ 0`. -/
theorem winquistProd_self {a : 𝕜} (ha : a ≠ 0) (q : 𝕜) :
    winquistProd a a q = 0 := by rw [winquistProd_def, div_self ha, thetaBracket_one]; ring

/-- Vanishing of `QSeries.winquistProd` on the antidiagonal `b = a⁻¹` for `a ≠ 0`. -/
theorem winquistProd_inv_right {a : 𝕜} (ha : a ≠ 0) (q : 𝕜) : winquistProd a a⁻¹ q = 0 := by
  rw [winquistProd_def, mul_inv_cancel₀ ha, thetaBracket_one]; ring

/-- Degenerate base evaluation of `QSeries.winquistProd` at `q = 0`. -/
@[simp, grind =] theorem winquistProd_zero_right (a b : 𝕜) :
    winquistProd a b 0 = (1 - a) * (1 - b) * (1 - a * b) * (1 - a / b) := by
  simp [winquistProd_def, thetaBracket_def]
end WinquistProdDefs

section WinquistProdComplete
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
/-- Swap antisymmetry $W(b, a; q) = -(b / a) W(a, b; q)$ for `‖q‖ < 1`, `q ≠ 0`, `a, b ≠ 0`. -/
theorem winquistProd_swap {a b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    winquistProd b a q = -(b / a) * winquistProd a b q := by
  have hinv := thetaBracket_inv hq hq0 (div_ne_zero ha hb)
  rw [inv_div] at hinv; rw [winquistProd_def, winquistProd_def, mul_comm b a, hinv]; ring

/-- Single-step left base-shift law $W(q a, b; q) = -a^{-3} W(a, b; q)$. -/
theorem winquistProd_mul_base_left {a b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) : winquistProd (q * a) b q = -a ^ (-3 : ℤ) * winquistProd a b q := by
  rw [winquistProd_def, winquistProd_def, show q * a * b = q * (a * b) by ring,
    show q * a / b = q * (a / b) by ring, thetaBracket_mul_base hq hq0 ha,
    thetaBracket_mul_base hq hq0 (mul_ne_zero ha hb),
    thetaBracket_mul_base hq hq0 (div_ne_zero ha hb),
    show a ^ (-3 : ℤ) = (a ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]; field_simp [ha, hb]

/-- Single-step right base-shift law $W(a, q b; q) = -q^{-1} b^{-3} W(a, b; q)$. -/
theorem winquistProd_mul_base_right {a b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    winquistProd a (q * b) q = -q⁻¹ * b ^ (-3 : ℤ) * winquistProd a b q := by
  rw [winquistProd_swap hq hq0 (mul_ne_zero hq0 hb) ha, winquistProd_mul_base_left hq hq0 hb ha,
    winquistProd_swap hq hq0 ha hb, show b ^ (-3 : ℤ) = (b ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  field_simp [ha, hb, hq0]

/-- General left $q^y$-power shift law $W(u q^{A + t y}, v q^B; q^y) =
(-u^3)^{-t} q^{-(3 t A + 3 y t(t - 1)/2)} W(u q^A, v q^B; q^y)$. -/
theorem winquistProd_zpow_shift_left {u v q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (A B : ℤ) (y : ℕ+) (t : ℤ) :
    winquistProd (u * q ^ (A + t * (y : ℤ))) (v * q ^ B) (q ^ (y : ℕ)) =
      (-(u ^ 3)) ^ (-t) * q ^ (-(3 * t * A + 3 * (y : ℤ) * (t * (t - 1) / 2))) *
        winquistProd (u * q ^ A) (v * q ^ B) (q ^ (y : ℕ)) := by
  have hm1 (x : ℤ) : (u * q ^ x) * (v * q ^ B) = (u * v) * q ^ (x + B) := by
    rw [zpow_add₀ hq0]; ring
  have hm2 (x : ℤ) : (u * q ^ x) / (v * q ^ B) = (u / v) * q ^ (x - B) := by
    rw [zpow_sub₀ hq0]; field_simp [hv, zpow_ne_zero B hq0]
  rw [winquistProd_def, winquistProd_def, hm1, hm1, hm2, hm2,
    show A + t * (y : ℤ) + B = (A + B) + t * (y : ℤ) by ring,
    show A + t * (y : ℤ) - B = (A - B) + t * (y : ℤ) by ring,
    thetaBracket_zpow_shift hq hq0 hu A y t,
    thetaBracket_zpow_shift hq hq0 (mul_ne_zero hu hv) (A + B) y t,
    thetaBracket_zpow_shift hq hq0 (div_ne_zero hu hv) (A - B) y t]
  set M := thetaBracket (u * q ^ A) (q ^ (y : ℕ)) * thetaBracket (v * q ^ B) (q ^ (y : ℕ)) *
    thetaBracket (u * v * q ^ (A + B)) (q ^ (y : ℕ)) *
    thetaBracket (u / v * q ^ (A - B)) (q ^ (y : ℕ)) *
    (TauCeti.qPochhammerInf (q ^ (y : ℕ)) (q ^ (y : ℕ)))⁻¹ ^ 2
  have hcomb : ((-u) ^ (-t) * (-(u * v)) ^ (-t) * (-(u / v)) ^ (-t)) *
      (q ^ (-(t * A + (y : ℤ) * (t * (t - 1) / 2))) *
        q ^ (-(t * (A + B) + (y : ℤ) * (t * (t - 1) / 2))) *
        q ^ (-(t * (A - B) + (y : ℤ) * (t * (t - 1) / 2)))) =
      (-(u ^ 3)) ^ (-t) * q ^ (-(3 * t * A + 3 * (y : ℤ) * (t * (t - 1) / 2))) := by
    congr 1
    · rw [← mul_zpow, ← mul_zpow]; congr 1; field_simp [hv]
    · rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  linear_combination M * hcomb

/-- General right $q^y$-power shift law $W(u q^A, v q^{B + t y}; q^y) =
(-v^3)^{-t} q^{-(3 t B + t y + 3 y t(t - 1)/2)} W(u q^A, v q^B; q^y)$. -/
theorem winquistProd_zpow_shift_right {u v q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (A B : ℤ) (y : ℕ+) (t : ℤ) :
    winquistProd (u * q ^ A) (v * q ^ (B + t * (y : ℤ))) (q ^ (y : ℕ)) =
      (-(v ^ 3)) ^ (-t) * q ^ (-(3 * t * B + t * (y : ℤ) + 3 * (y : ℤ) * (t * (t - 1) / 2))) *
        winquistProd (u * q ^ A) (v * q ^ B) (q ^ (y : ℕ)) := by
  have hm1 (x : ℤ) : (u * q ^ A) * (v * q ^ x) = (u * v) * q ^ (A + x) := by
    rw [zpow_add₀ hq0]; ring
  have hm2 (x : ℤ) : (u * q ^ A) / (v * q ^ x) = (u / v) * q ^ (A - x) := by
    rw [zpow_sub₀ hq0]; field_simp [hv, zpow_ne_zero x hq0]
  rw [winquistProd_def, winquistProd_def, hm1, hm1, hm2, hm2,
    show A + (B + t * (y : ℤ)) = (A + B) + t * (y : ℤ) by ring,
    show A - (B + t * (y : ℤ)) = (A - B) + (-t) * (y : ℤ) by ring,
    thetaBracket_zpow_shift hq hq0 hv B y t,
    thetaBracket_zpow_shift hq hq0 (mul_ne_zero hu hv) (A + B) y t,
    thetaBracket_zpow_shift hq hq0 (div_ne_zero hu hv) (A - B) y (-t), neg_neg]
  set M := thetaBracket (u * q ^ A) (q ^ (y : ℕ)) * thetaBracket (v * q ^ B) (q ^ (y : ℕ)) *
    thetaBracket (u * v * q ^ (A + B)) (q ^ (y : ℕ)) *
    thetaBracket (u / v * q ^ (A - B)) (q ^ (y : ℕ)) *
    (TauCeti.qPochhammerInf (q ^ (y : ℕ)) (q ^ (y : ℕ)))⁻¹ ^ 2
  have htri_neg : (-t) * (-t - 1) / 2 = t * (t - 1) / 2 + t := by
    linarith [Int.mul_ediv_cancel' (Int.even_mul_pred_self t).two_dvd,
      Int.mul_ediv_cancel' (Int.even_mul_pred_self (-t)).two_dvd]
  have hcomb : ((-v) ^ (-t) * (-(u * v)) ^ (-t) * (-(u / v)) ^ t) *
      (q ^ (-(t * B + (y : ℤ) * (t * (t - 1) / 2))) *
        q ^ (-(t * (A + B) + (y : ℤ) * (t * (t - 1) / 2))) *
        q ^ (-((-t) * (A - B) + (y : ℤ) * ((-t) * (-t - 1) / 2)))) =
      (-(v ^ 3)) ^ (-t) *
        q ^ (-(3 * t * B + t * (y : ℤ) + 3 * (y : ℤ) * (t * (t - 1) / 2))) := by
    congr 1
    · rw [zpow_neg (-v), zpow_neg (-(u * v)), zpow_neg (-(v ^ 3)), ← inv_zpow, ← inv_zpow,
        ← inv_zpow, ← mul_zpow, ← mul_zpow]; congr 1; field_simp [hu, hv]
    · rw [htri_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
  linear_combination M * hcomb
end WinquistProdComplete

section WinquistIdentityProof
private noncomputable def winquistRHS {𝕜 : Type*} [NormedField 𝕜] (a b q : 𝕜) : 𝕜 :=
  thetaBracket (a ^ 3) (q ^ 3) * thetaBracket (b ^ 3 * q) (q ^ 3) -
    b * (thetaBracket (a ^ 3) (q ^ 3) * thetaBracket (b ^ 3 * q ^ 2) (q ^ 3)) -
    (a / b) * (thetaBracket (a ^ 3 * q) (q ^ 3) * thetaBracket (b ^ 3) (q ^ 3)) +
    (a ^ 2 / b) * (thetaBracket (a ^ 3 * q ^ 2) (q ^ 3) * thetaBracket (b ^ 3) (q ^ 3))

private lemma thetaBracket_self_cube {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : thetaBracket q (q ^ 3) = TauCeti.qPochhammerInf q q ∧
      thetaBracket (q ^ 2) (q ^ 3) = TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [thetaBracket_def]
  · have h1 : thetaBracket q (q ^ 3) = TauCeti.qPochhammerInf q q := by
      rw [thetaBracket_def, show q ^ 3 / q = q * q by field_simp [hq0],
        QCalculus.qPochhammerInf_eq_mul_cube q hq, show q * q ^ 2 = q ^ 3 by ring]
    exact ⟨h1, by
      rw [show q ^ 2 = q ^ 3 / q by field_simp [hq0], thetaBracket_div (pow_ne_zero 3 hq0), h1]⟩

private lemma winquistRHS_mul_base_left {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    winquistRHS (q * a) b q = -a ^ (-3 : ℤ) * winquistRHS a b q := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq30 := pow_ne_zero 3 hq0; have ha3 := pow_ne_zero 3 ha
  rw [winquistRHS, winquistRHS, show (q * a) ^ 3 = q ^ 3 * a ^ 3 by ring,
    show q ^ 3 * a ^ 3 * q = q ^ 3 * (a ^ 3 * q) by ring,
    show q ^ 3 * a ^ 3 * q ^ 2 = q ^ 3 * (a ^ 3 * q ^ 2) by ring,
    thetaBracket_mul_base hq3 hq30 ha3, thetaBracket_mul_base hq3 hq30 (mul_ne_zero ha3 hq0),
    thetaBracket_mul_base hq3 hq30 (mul_ne_zero ha3 (pow_ne_zero 2 hq0)),
    show a ^ (-3 : ℤ) = (a ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  field_simp [ha, hb, hq0]; ring

private lemma winquistRHS_mul_base_right {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hb : b ≠ 0) :
    winquistRHS a (q * b) q = -q⁻¹ * b ^ (-3 : ℤ) * winquistRHS a b q := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq30 := pow_ne_zero 3 hq0; have hb3 := pow_ne_zero 3 hb
  rw [winquistRHS, winquistRHS, show (q * b) ^ 3 = q ^ 3 * b ^ 3 by ring,
    show q ^ 3 * b ^ 3 * q = q ^ 3 * (b ^ 3 * q) by ring,
    show q ^ 3 * b ^ 3 * q ^ 2 = q ^ 3 * (b ^ 3 * q ^ 2) by ring,
    thetaBracket_mul_base hq3 hq30 hb3, thetaBracket_mul_base hq3 hq30 (mul_ne_zero hb3 hq0),
    thetaBracket_mul_base hq3 hq30 (mul_ne_zero hb3 (pow_ne_zero 2 hq0)),
    show b ^ (-3 : ℤ) = (b ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
  field_simp [hb, hq0]; ring

private lemma qPochhammer_mul_cube_of_sq_add_add_one_eq_zero {R : Type*} [CommRing R]
    {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (z q : R) (m : ℕ) :
    TauCeti.qPochhammer z q m * TauCeti.qPochhammer (ζ * z) q m *
      TauCeti.qPochhammer (ζ ^ 2 * z) q m = TauCeti.qPochhammer (z ^ 3) (q ^ 3) m := by
  simp only [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set x : R := z * q ^ k
  rw [show ζ * z * q ^ k = ζ * x by ring, show ζ ^ 2 * z * q ^ k = ζ ^ 2 * x by ring,
    show z ^ 3 * (q ^ 3) ^ k = x ^ 3 by dsimp [x]; ring]
  linear_combination (-x + x ^ 2 * ζ - x ^ 3 * (ζ - 1)) * hζ

private lemma qPochhammerInf_mul_cube_of_sq_add_add_one_eq_zero
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q ζ : 𝕜}
    (hq : ‖q‖ < 1) (hζ : ζ ^ 2 + ζ + 1 = 0) (z : 𝕜) :
    TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (ζ * z) q *
      TauCeti.qPochhammerInf (ζ ^ 2 * z) q = TauCeti.qPochhammerInf (z ^ 3) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact tendsto_nhds_unique
    ((((TauCeti.tendsto_qPochhammer hq z).mul (TauCeti.tendsto_qPochhammer hq (ζ * z))).mul
      (TauCeti.tendsto_qPochhammer hq (ζ ^ 2 * z))).congr
      fun m ↦ qPochhammer_mul_cube_of_sq_add_add_one_eq_zero hζ z q m)
    (TauCeti.tendsto_qPochhammer hq3 (z ^ 3))

private lemma thetaBracket_of_sq_add_add_one_eq_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q ζ : 𝕜} (hq : ‖q‖ < 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    thetaBracket ζ q = (1 - ζ) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  rw [thetaBracket_def, TauCeti.qPochhammerInf_eq_mul_shift hq ζ, show q / ζ = ζ ^ 2 * q by
    rw [div_eq_iff hζ0, show ζ ^ 2 * q * ζ = q * ζ ^ 3 by ring, hζ3, mul_one]]
  linear_combination (1 - ζ) * qPochhammerInf_mul_cube_of_sq_add_add_one_eq_zero hq hζ q

private lemma thetaBracket_mul_cube_of_sq_add_add_one_eq_zero
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q ζ z : 𝕜}
    (hq : ‖q‖ < 1) (hζ : ζ ^ 2 + ζ + 1 = 0) (hz : z ≠ 0) :
    thetaBracket z q * thetaBracket (ζ * z) q * thetaBracket (ζ ^ 2 * z) q =
      TauCeti.qPochhammerInf (z ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (q ^ 3 / z ^ 3) (q ^ 3) *
        (TauCeti.qPochhammerInf q q) ^ 3 := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hdiv1 : q / (ζ * z) = ζ ^ 2 * (q / z) := by
    rw [div_eq_iff (mul_ne_zero hζ0 hz), show ζ ^ 2 * (q / z) * (ζ * z) = (q / z * z) * ζ ^ 3
      by ring, div_mul_cancel₀ q hz, hζ3, mul_one]
  have hdiv2 : q / (ζ ^ 2 * z) = ζ * (q / z) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hζ0) hz), show ζ * (q / z) * (ζ ^ 2 * z) =
      (q / z * z) * ζ ^ 3 by ring, div_mul_cancel₀ q hz, hζ3, mul_one]
  have hc1 := qPochhammerInf_mul_cube_of_sq_add_add_one_eq_zero hq hζ z
  have hc2 := qPochhammerInf_mul_cube_of_sq_add_add_one_eq_zero hq hζ (q / z)
  rw [div_pow] at hc2; simp only [thetaBracket_def, hdiv1, hdiv2]
  linear_combination
    (TauCeti.qPochhammerInf (q / z) q * TauCeti.qPochhammerInf (ζ * (q / z)) q *
      TauCeti.qPochhammerInf (ζ ^ 2 * (q / z)) q * (TauCeti.qPochhammerInf q q) ^ 3) * hc1 +
    (TauCeti.qPochhammerInf (z ^ 3) (q ^ 3) * (TauCeti.qPochhammerInf q q) ^ 3) * hc2

private lemma winquistProd_eq_at_prim_cube_left {b q ω : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hb : b ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    winquistProd ω b q = winquistRHS ω b q := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω; norm_num at hω
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hω2b : ω ^ 2 * b ≠ 0 := mul_ne_zero (pow_ne_zero 2 hω0) hb
  have hinv := thetaBracket_inv hq hq0 hω2b
  rw [show (ω ^ 2 * b)⁻¹ = ω / b from mul_left_cancel₀ hω2b (by
    rw [mul_inv_cancel₀ hω2b, show (ω ^ 2 * b) * (ω / b) = (b / b) * ω ^ 3 by ring,
      div_self hb, hω3, mul_one])] at hinv
  have hcube := thetaBracket_mul_cube_of_sq_add_add_one_eq_zero hq hω hb
  have hth_ω := thetaBracket_of_sq_add_add_one_eq_zero hq hω
  have ⟨hth_q1, hth_q2⟩ := thetaBracket_self_cube hq
  have hlhs : winquistProd ω b q =
      ((ω ^ 2 - ω) / b) * TauCeti.qPochhammerInf q q * thetaBracket (b ^ 3) (q ^ 3) := by
    rw [winquistProd_def, hinv, hth_ω,
      show ((1 - ω) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) * thetaBracket b q *
          thetaBracket (ω * b) q * (-(ω / b) * thetaBracket (ω ^ 2 * b) q) *
          (TauCeti.qPochhammerInf q q)⁻¹ ^ 2 =
        (1 - ω) * (-(ω / b)) *
          (thetaBracket b q * thetaBracket (ω * b) q * thetaBracket (ω ^ 2 * b) q) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2 by ring,
      hcube, thetaBracket_def]; field_simp [hb, hqq_ne]; ring
  rw [hlhs, winquistRHS, hω3, thetaBracket_one]; simp only [one_mul, hth_q1, hth_q2]; ring

private lemma winquistProd_eq_at_prim_cube_right {a q ζ : ℂ}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    winquistProd a ζ q = winquistRHS a ζ q := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hdiv : a / ζ = ζ ^ 2 * a := by
    rw [div_eq_iff hζ0, show ζ ^ 2 * a * ζ = a * ζ ^ 3 by ring, hζ3, mul_one]
  have hcube := thetaBracket_mul_cube_of_sq_add_add_one_eq_zero hq hζ ha
  have hth_ζ := thetaBracket_of_sq_add_add_one_eq_zero hq hζ
  have ⟨hth_q1, hth_q2⟩ := thetaBracket_self_cube hq
  have hlhs : winquistProd a ζ q =
      (1 - ζ) * thetaBracket (a ^ 3) (q ^ 3) * TauCeti.qPochhammerInf q q := by
    rw [winquistProd_def, mul_comm a ζ, hdiv, hth_ζ,
      show thetaBracket a q * ((1 - ζ) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) *
          thetaBracket (ζ * a) q * thetaBracket (ζ ^ 2 * a) q *
          (TauCeti.qPochhammerInf q q)⁻¹ ^ 2 =
        (1 - ζ) * (thetaBracket a q * thetaBracket (ζ * a) q * thetaBracket (ζ ^ 2 * a) q) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2 by ring,
      hcube, thetaBracket_def]; field_simp [hqq_ne]
  rw [hlhs, winquistRHS, hζ3, thetaBracket_one]; simp only [one_mul, hth_q1, hth_q2]; ring

private def HasGlobalLaurent (F : ℂ → ℂ) (c : ℤ → ℂ) : Prop :=
  ∀ a : ℂ, a ≠ 0 →
    Summable (fun n : ℤ ↦ ‖c n * a ^ n‖) ∧ HasSum (fun n : ℤ ↦ c n * a ^ n) (F a)

private lemma HasGlobalLaurent.congr_fun {F G : ℂ → ℂ} {c : ℤ → ℂ} (h : HasGlobalLaurent F c)
    (heq : ∀ a : ℂ, a ≠ 0 → F a = G a) : HasGlobalLaurent G c := fun a ha ↦ by
  rw [← heq a ha]; exact h a ha

private lemma HasGlobalLaurent.hasLaurentSeriesOnAnnulus {F : ℂ → ℂ} {c : ℤ → ℂ}
    (h : HasGlobalLaurent F c) : TauCeti.HasLaurentSeriesOnAnnulus F c 0 0 ⊤ where
  r_nonneg := le_rfl
  r_lt := by simp
  hasSum {w} hw := by
    have hw0 : w ≠ 0 := by
      have h2 := hw.2; rwa [Metric.mem_closedBall, dist_zero_right, norm_le_zero_iff] at h2
    exact (h w hw0).2.congr_fun fun n ↦ by rw [sub_zero, smul_eq_mul, mul_comm]

private lemma HasGlobalLaurent.const_mul {F : ℂ → ℂ} {c : ℤ → ℂ} (h : HasGlobalLaurent F c)
    (k : ℂ) : HasGlobalLaurent (fun a ↦ k * F a) (fun n ↦ k * c n) := fun a ha ↦
  ⟨((h a ha).1.mul_left ‖k‖).congr fun n ↦ by simp only [mul_assoc, norm_mul],
    by simpa only [mul_assoc] using (h a ha).2.mul_left k⟩

private lemma HasGlobalLaurent.add {F G : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (hF : HasGlobalLaurent F c₁) (hG : HasGlobalLaurent G c₂) :
    HasGlobalLaurent (fun a ↦ F a + G a) (fun n ↦ c₁ n + c₂ n) := fun a ha ↦
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by dsimp only; rw [add_mul]; exact norm_add_le _ _) ((hF a ha).1.add (hG a ha).1),
    by simpa only [add_mul] using (hF a ha).2.add (hG a ha).2⟩

private lemma HasGlobalLaurent.sub {F G : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (hF : HasGlobalLaurent F c₁) (hG : HasGlobalLaurent G c₂) :
    HasGlobalLaurent (fun a ↦ F a - G a) (fun n ↦ c₁ n - c₂ n) := fun a ha ↦
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by dsimp only; rw [sub_mul]; exact norm_sub_le _ _) ((hF a ha).1.add (hG a ha).1),
    by simpa only [sub_mul] using (hF a ha).2.sub (hG a ha).2⟩

private lemma HasGlobalLaurent.mul_zpow {F : ℂ → ℂ} {c : ℤ → ℂ} (h : HasGlobalLaurent F c)
    (m : ℤ) : HasGlobalLaurent (fun a ↦ a ^ m * F a) (fun n ↦ c (n - m)) := fun a ha ↦ by
  dsimp only; let e : ℤ ≃ ℤ := Equiv.subRight m
  have hterm (n : ℤ) : c (n - m) * a ^ n = a ^ m * (c (e n) * a ^ (e n)) := by
    change c (n - m) * a ^ n = a ^ m * (c (n - m) * a ^ (n - m))
    rw [show a ^ m * (c (n - m) * a ^ (n - m)) = c (n - m) * (a ^ m * a ^ (n - m)) by ring,
      ← zpow_add₀ ha, add_sub_cancel]
  exact ⟨((e.summable_iff.mpr (h a ha).1).mul_left ‖a ^ m‖).congr
      (fun n ↦ by rw [Function.comp_apply, ← norm_mul, ← hterm n]),
    ((e.hasSum_iff.mpr (h a ha).2).mul_left (a ^ m)).congr_fun
      (fun n ↦ by rw [Function.comp_apply, hterm n])⟩

private lemma HasGlobalLaurent.mul {F G : ℂ → ℂ} {f_coeff g_coeff : ℤ → ℂ}
    (hF : HasGlobalLaurent F f_coeff) (hG : HasGlobalLaurent G g_coeff) :
    HasGlobalLaurent (fun a ↦ F a * G a) (fun n ↦ ∑' i : ℤ, f_coeff i * g_coeff (n - i)) :=
    fun a ha ↦ by
  dsimp only; let P (ij : ℤ × ℤ) : ℂ := (f_coeff ij.1 * a ^ ij.1) * (g_coeff ij.2 * a ^ ij.2)
  have hP_norm : Summable fun ij : ℤ × ℤ ↦ ‖P ij‖ :=
    ((hF a ha).1.mul_of_nonneg (hG a ha).1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun ij ↦ (norm_mul _ _).symm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ⟨n, i⟩ ↦ (i, n - i), invFun := fun ⟨i, j⟩ ↦ (i + j, i)
      left_inv := fun ⟨n, i⟩ ↦ Prod.ext (add_sub_cancel i n) rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext rfl (add_sub_cancel_left i j) }
  have hPe_norm : Summable fun ni : ℤ × ℤ ↦ ‖P (e ni)‖ := e.summable_iff.mpr hP_norm
  have hPe : Summable fun ni : ℤ × ℤ ↦ P (e ni) := hPe_norm.of_norm
  have hinner (n : ℤ) : ∑' i : ℤ, P (e (n, i)) =
      (∑' i : ℤ, f_coeff i * g_coeff (n - i)) * a ^ n := by
    rw [← tsum_mul_right]; refine tsum_congr fun i ↦ ?_; dsimp only [P, e, Equiv.coe_fn_mk]
    rw [show (f_coeff i * a ^ i) * (g_coeff (n - i) * a ^ (n - i)) =
      (f_coeff i * g_coeff (n - i)) * (a ^ i * a ^ (n - i)) by ring, ← zpow_add₀ ha, add_sub_cancel]
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [← hinner n]; exact norm_tsum_le_tsum_norm (hPe_norm.prod_factor n))
    hPe_norm.prod, ?_⟩
  rw [show F a * G a = ∑' ni : ℤ × ℤ, P (e ni) by
    rw [← (hF a ha).2.tsum_eq, ← (hG a ha).2.tsum_eq,
      tsum_mul_tsum_of_summable_norm (hF a ha).1 (hG a ha).1, ← e.tsum_eq P], hPe.tsum_prod]
  exact hPe.prod.hasSum.congr_fun fun n ↦ (hinner n).symm

private lemma HasGlobalLaurent.comp_cube {G : ℂ → ℂ} {c : ℤ → ℂ} (hG : HasGlobalLaurent G c) :
    HasGlobalLaurent (fun a ↦ G (a ^ 3)) (fun n ↦ if (3 : ℤ) ∣ n then c (n / 3) else 0) :=
    fun a ha ↦ by
  let g (k : ℤ) : ℤ := 3 * k
  have hg_inj : Function.Injective g := mul_right_injective₀ (by norm_num)
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  let c₃ (n : ℤ) : ℂ := if (3 : ℤ) ∣ n then c (n / 3) else 0
  change Summable (fun n ↦ ‖c₃ n * a ^ n‖) ∧ HasSum (fun n ↦ c₃ n * a ^ n) (G (a ^ 3))
  have hterm (k : ℤ) : c₃ (g k) * a ^ (g k) = c k * (a ^ 3) ^ k := by
    dsimp only [c₃, g]; rw [ite_eq_left ⟨k, rfl⟩, Int.mul_ediv_cancel_left k (by norm_num),
      ← zpow_natCast a 3, ← zpow_mul, Nat.cast_ofNat]
  have hzero (n : ℤ) (hn : n ∉ Set.range g) : c₃ n * a ^ n = 0 := by
    dsimp only [c₃]; rw [ite_eq_right (fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩), zero_mul]
  exact ⟨(hg_inj.summable_iff (fun n hn ↦ by rw [hzero n hn, norm_zero])).mp <| by
      simpa [Function.comp_def] using
        (hG (a ^ 3) ha3).1.congr fun k ↦ (congrArg norm (hterm k)).symm,
    by rw [← hg_inj.hasSum_iff hzero]; exact (hG (a ^ 3) ha3).2.congr_fun hterm⟩

private lemma hasGlobalLaurent_thetaBracket {c q : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    HasGlobalLaurent (fun a ↦ thetaBracket (c * a) q)
      (fun n : ℤ ↦ (-c) ^ n * q ^ (n * (n - 1) / 2)) := fun a ha ↦ by
  dsimp only; have hca : c * a ≠ 0 := mul_ne_zero hc ha
  have hrew (n : ℤ) : ((-c) ^ n * q ^ (n * (n - 1) / 2)) * a ^ n =
      (-(c * a)) ^ n * q ^ (n * (n - 1) / 2) := by rw [← neg_mul, mul_zpow]; ring
  refine ⟨(QCalculus.summable_norm_jacobi_triple_product hq hca).congr fun n ↦ ?_,
    (hasSum_thetaBracket hq hca).congr_fun hrew⟩
  congr 1; rw [neg_eq_neg_one_mul c, mul_zpow (-1 : ℂ) c n, mul_zpow c a n]; ring

private lemma laurent_step_three_eq {D : ℂ → ℂ} {d_coeff : ℤ → ℂ} {q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hD : HasGlobalLaurent D d_coeff)
    (hshift : ∀ a : ℂ, a ≠ 0 → D (q * a) = -a ^ (-3 : ℤ) * D a) :
    ∀ a : ℂ, a ≠ 0 → D a = d_coeff 0 * thetaBracket (a ^ 3) (q ^ 3) +
      d_coeff 1 * a * thetaBracket (a ^ 3 * q) (q ^ 3) +
      d_coeff 2 * a ^ 2 * thetaBracket (a ^ 3 * q ^ 2) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hL1 : TauCeti.HasLaurentSeriesOnAnnulus (fun a ↦ D (q * a))
      (fun n ↦ q ^ n * d_coeff n) 0 0 ⊤ :=
    HasGlobalLaurent.hasLaurentSeriesOnAnnulus fun a ha ↦ by
      have hqa : q * a ≠ 0 := mul_ne_zero hq0 ha
      have hrew (n : ℤ) : d_coeff n * (q * a) ^ n = (q ^ n * d_coeff n) * a ^ n := by
        rw [mul_zpow]; ring
      exact ⟨(hD (q * a) hqa).1.congr fun n ↦ congrArg norm (hrew n),
        (hD (q * a) hqa).2.congr_fun fun n ↦ (hrew n).symm⟩
  have hL2 : TauCeti.HasLaurentSeriesOnAnnulus (fun a ↦ D (q * a))
      (fun n ↦ -d_coeff (n + 3)) 0 0 ⊤ := by
    have hneg := ((hD.mul_zpow (-3)).const_mul (-1)).congr_fun fun a ha ↦ by
      rw [neg_one_mul, ← neg_mul, ← hshift a ha]
    refine HasGlobalLaurent.hasLaurentSeriesOnAnnulus fun a ha ↦ ?_
    obtain ⟨hn, hs⟩ := hneg a ha
    have hc (n : ℤ) : (-1 * d_coeff (n - -3)) * a ^ n = -d_coeff (n + 3) * a ^ n := by
      rw [sub_neg_eq_add]; ring
    exact ⟨hn.congr fun n ↦ congrArg norm (hc n), hs.congr_fun fun n ↦ (hc n).symm⟩
  have hrec (n : ℤ) : d_coeff (n + 3) = -q ^ n * d_coeff n := by
    linear_combination -(congrFun (hL2.coeff_unique hL1) n)
  let stepFactor (r k : ℤ) : ℂ := (-1 : ℂ) ^ k * q ^ (k * r) * (q ^ 3) ^ (k * (k - 1) / 2)
  have hstep_alg (r k : ℤ) : -q ^ (3 * k + r) * stepFactor r k = stepFactor r (k + 1) := by
    dsimp only [stepFactor]
    have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      linarith [Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd,
        Int.mul_ediv_cancel' (Int.even_mul_pred_self (k + 1)).two_dvd]
    rw [htri, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      ← zpow_natCast q 3, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat]
    have hexp : q ^ (3 * k + r) * q ^ (k * r) * q ^ (3 * (k * (k - 1) / 2)) =
        q ^ ((k + 1) * r) * q ^ (3 * (k * (k - 1) / 2 + k)) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    linear_combination (-((-1 : ℂ) ^ k)) * hexp
  have hclosed (r k : ℤ) : d_coeff (3 * k + r) = d_coeff r * stepFactor r k := by
    induction k using Int.induction_on with
    | zero => simp [stepFactor]
    | succ k ih =>
      rw [show 3 * ((k : ℤ) + 1) + r = (3 * (k : ℤ) + r) + 3 by ring, hrec, ih, ← hstep_alg]; ring
    | pred k ih =>
      have h1 := hrec (3 * (-(k : ℤ) - 1) + r)
      rw [show (3 * (-(k : ℤ) - 1) + r) + 3 = 3 * (-(k : ℤ)) + r by ring, ih] at h1
      have h2 := hstep_alg r (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h2
      refine mul_left_cancel₀ (neg_ne_zero.mpr (zpow_ne_zero (3 * (-(k : ℤ) - 1) + r) hq0)) ?_
      linear_combination -h1 - d_coeff r * h2
  intro a ha
  have hf_sum : Summable (fun n : ℤ ↦ d_coeff n * a ^ n) := (hD a ha).1.of_norm
  rw [← (hD a ha).2.tsum_eq, hf_sum.tsum_int_eq_sum_fin_tsum 3, Fin.sum_univ_three]
  have hbranch (r : ℕ) :
      (∑' k : ℤ, d_coeff (k * (3 : ℕ) + (r : ℤ)) * a ^ (k * (3 : ℕ) + (r : ℤ))) =
        d_coeff (r : ℤ) * a ^ r * thetaBracket (a ^ 3 * q ^ r) (q ^ 3) := by
    have hz : a ^ 3 * q ^ r ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero r hq0)
    rw [← tsum_thetaBracket hq3 hz, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [show k * ((3 : ℕ) : ℤ) + (r : ℤ) = 3 * k + (r : ℤ) by push_cast; ring, hclosed (r : ℤ) k]
    dsimp only [stepFactor]
    rw [zpow_add₀ ha, zpow_natCast a r, ← zpow_natCast a 3, zpow_mul a 3 k, Nat.cast_ofNat,
      neg_eq_neg_one_mul (a ^ 3 * q ^ r), mul_zpow, mul_zpow, ← zpow_natCast q r,
      ← zpow_mul q (r : ℤ) k, mul_comm (r : ℤ) k]; ring
  rw [Fin.val_zero, Fin.val_one, Fin.val_two, hbranch 0, hbranch 1, hbranch 2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one]

/-- **Winquist's Identity** over `ℂ`: for `‖q‖ < 1`, `a ≠ 0`, and `b ≠ 0`,
$$W(a, b; q) =
\langle a^3; q^3 \rangle_\infty \langle b^3 q; q^3 \rangle_\infty
- b \langle a^3; q^3 \rangle_\infty \langle b^3 q^2; q^3 \rangle_\infty
- \frac{a}{b} \langle a^3 q; q^3 \rangle_\infty \langle b^3; q^3 \rangle_\infty
+ \frac{a^2}{b} \langle a^3 q^2; q^3 \rangle_\infty \langle b^3; q^3 \rangle_\infty.$$ -/
theorem winquistProd_eq {a b q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    winquistProd a b q =
      thetaBracket (a ^ 3) (q ^ 3) * thetaBracket (b ^ 3 * q) (q ^ 3) -
        b * (thetaBracket (a ^ 3) (q ^ 3) * thetaBracket (b ^ 3 * q ^ 2) (q ^ 3)) -
        (a / b) * (thetaBracket (a ^ 3 * q) (q ^ 3) * thetaBracket (b ^ 3) (q ^ 3)) +
        (a ^ 2 / b) * (thetaBracket (a ^ 3 * q ^ 2) (q ^ 3) * thetaBracket (b ^ 3) (q ^ 3)) := by
  change winquistProd a b q = winquistRHS a b q
  by_cases hq0 : q = 0
  · subst hq0
    simp only [winquistProd_zero_right, winquistRHS, thetaBracket_def,
      TauCeti.qPochhammerInf_zero_right, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, sub_zero, mul_one]
    field_simp [hb]; ring
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  by_cases hth_b : thetaBracket (b ^ 3) (q ^ 3) ≠ 0
  · have hqq_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have ⟨hth_q1, hth_q2⟩ := thetaBracket_self_cube hq
    let L (z : ℂ) : ℂ := winquistProd z b q
    let R (z : ℂ) : ℂ := winquistRHS z b q
    let D (z : ℂ) : ℂ := L z - R z
    have ⟨l_coeff, hL_laur⟩ : ∃ c, HasGlobalLaurent L c := by
      have hmul := (((hasGlobalLaurent_thetaBracket hq one_ne_zero).mul
        (hasGlobalLaurent_thetaBracket hq hb)).mul
        (hasGlobalLaurent_thetaBracket hq (inv_ne_zero hb))).const_mul
        (thetaBracket b q * (TauCeti.qPochhammerInf q q)⁻¹ ^ 2)
      refine ⟨_, hmul.congr_fun fun z _ ↦ ?_⟩
      dsimp only [L]; rw [winquistProd_def, one_mul, mul_comm b z, show b⁻¹ * z = z / b by ring]
      ring
    have ⟨r_coeff, hR_laur⟩ : ∃ c, HasGlobalLaurent R c := by
      have ht0 := (hasGlobalLaurent_thetaBracket hq3 one_ne_zero).comp_cube
      have ht1 := ((hasGlobalLaurent_thetaBracket hq3 hq0).comp_cube).mul_zpow 1
      have ht2 := ((hasGlobalLaurent_thetaBracket hq3 (pow_ne_zero 2 hq0)).comp_cube).mul_zpow 2
      have hcomb := (((ht0.const_mul (thetaBracket (b ^ 3 * q) (q ^ 3))).sub
        (ht0.const_mul (b * thetaBracket (b ^ 3 * q ^ 2) (q ^ 3)))).sub
        (ht1.const_mul (b⁻¹ * thetaBracket (b ^ 3) (q ^ 3)))).add
        (ht2.const_mul (b⁻¹ * thetaBracket (b ^ 3) (q ^ 3)))
      refine ⟨_, hcomb.congr_fun fun z _ ↦ ?_⟩; dsimp only [R, winquistRHS]
      rw [one_mul, zpow_one, zpow_two, mul_comm q (z ^ 3), mul_comm (q ^ 2) (z ^ 3)]
      field_simp [hb]
    let d_coeff (n : ℤ) : ℂ := l_coeff n - r_coeff n
    have hD_form := laurent_step_three_eq (D := D) (d_coeff := d_coeff) hq hq0
      (hL_laur.sub hR_laur) fun z hz ↦ by
        dsimp only [D, L, R]
        rw [winquistProd_mul_base_left hq hq0 hz hb, winquistRHS_mul_base_left hq hq0 hz hb]; ring
    have hD1_zero : D 1 = 0 := by
      dsimp only [D, L, R, winquistRHS]; rw [winquistProd_one_left, one_pow, thetaBracket_one]
      simp only [one_mul, hth_q1, hth_q2]; ring
    have hd12 : d_coeff 2 = -d_coeff 1 := by
      have h1 := hD_form 1 one_ne_zero; rw [hD1_zero, one_pow, one_pow, thetaBracket_one] at h1
      simp only [one_mul, mul_one, mul_zero, zero_add, hth_q1, hth_q2, ← add_mul] at h1
      linear_combination (mul_eq_zero.mp h1.symm).resolve_right hqq_ne
    let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hω : ω ^ 2 + ω + 1 = 0 := by
      rw [show ω ^ 2 + ω + 1 = (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 by
        dsimp [ω]; ring, Complex.I_sq, hsq3]; norm_num
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω; norm_num at hω
    have hω_diff_ne : ω - ω ^ 2 ≠ 0 := fun h0 ↦ by
      have h2 : 2 * ω + 1 = ω - ω ^ 2 := by linear_combination hω
      have h3 : (2 * ω + 1) ^ 2 = (-3 : ℂ) := by linear_combination 4 * hω
      rw [h2, h0] at h3; norm_num at h3
    have hd1 : d_coeff 1 = 0 := by
      have h1 := hD_form ω hω0
      have hDω : D ω = 0 := sub_eq_zero.mpr (winquistProd_eq_at_prim_cube_left hq hq0 hb hω)
      rw [hDω, hω3, thetaBracket_one, hd12] at h1
      simp only [one_mul, mul_zero, zero_add, hth_q1, hth_q2] at h1
      have hfac : d_coeff 1 * (ω - ω ^ 2) * TauCeti.qPochhammerInf q q = 0 := by
        linear_combination -h1
      exact ((mul_eq_zero.mp hfac).resolve_right hqq_ne |> mul_eq_zero.mp).resolve_right hω_diff_ne
    have hDb_zero : D b = 0 := by
      dsimp only [D, L, R, winquistRHS]; rw [winquistProd_self hb]; field_simp [hb]; ring
    have hd0 : d_coeff 0 = 0 := by
      have h1 := hD_form b hb
      rw [hDb_zero, hd12, hd1, neg_zero, zero_mul, zero_mul, add_zero, zero_mul, zero_mul,
        add_zero] at h1; exact (mul_eq_zero.mp h1.symm).resolve_right hth_b
    have hDa := hD_form a ha
    rw [hd12, hd1, hd0, neg_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
      add_zero, add_zero] at hDa; exact sub_eq_zero.mp hDa
  · push Not at hth_b; rw [thetaBracket_def] at hth_b
    have hprod0 := (mul_eq_zero.mp hth_b).resolve_right
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3)
    have ⟨m, hm⟩ : ∃ m : ℤ, (q ^ m * b) ^ 3 = 1 := by
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · by_contra hno; push Not at hno
        refine TauCeti.qPochhammerInf_ne_zero hq3 (fun k hk ↦ hno (k : ℤ) ?_) h1
        rw [zpow_natCast, mul_pow, mul_comm, ← pow_mul, mul_comm k 3, pow_mul]; exact hk
      · by_contra hno; push Not at hno
        refine TauCeti.qPochhammerInf_ne_zero hq3 (fun k hk ↦ hno (-((k + 1 : ℕ) : ℤ)) ?_) h2
        have hb3_ne : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
        have hqk : q ^ (3 * (k + 1)) = b ^ 3 := by
          rw [pow_mul, pow_succ', ← div_eq_one_iff_eq hb3_ne, ← div_mul_eq_mul_div]; exact hk
        rw [zpow_neg, zpow_natCast, mul_pow, inv_pow, ← pow_mul, mul_comm (k + 1) 3, hqk,
          inv_mul_cancel₀ hb3_ne]
    set ζ : ℂ := q ^ m * b; have hζ0 : ζ ≠ 0 := mul_ne_zero (zpow_ne_zero m hq0) hb
    have hbase : winquistProd a ζ q = winquistRHS a ζ q := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hm
      rcases mul_eq_zero.mp hfac with hζ1 | hζ_prim
      · rw [sub_eq_zero.mp hζ1, winquistProd_one_right, winquistRHS, one_pow, thetaBracket_one]
        have ⟨hth_q1, hth_q2⟩ := thetaBracket_self_cube hq
        simp only [one_mul, hth_q1, hth_q2]; ring
      · exact winquistProd_eq_at_prim_cube_right hq ha hζ_prim
    have hshift_eq (k : ℤ) : winquistProd a (q ^ k * ζ) q = winquistRHS a (q ^ k * ζ) q := by
      induction k using Int.induction_on with
      | zero => simpa using hbase
      | succ k ih =>
        have hqk_ζ : q ^ (k : ℤ) * ζ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hζ0
        rw [add_comm (k : ℤ) 1, zpow_one_add₀ hq0, mul_assoc,
          winquistProd_mul_base_right hq hq0 ha hqk_ζ,
          winquistRHS_mul_base_right a hq hq0 hqk_ζ, ih]
      | pred k ih =>
        have hqk1_ζ : q ^ (-(k : ℤ) - 1) * ζ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hζ0
        have hstep1 := winquistProd_mul_base_right hq hq0 ha hqk1_ζ
        have hstep2 := winquistRHS_mul_base_right a hq hq0 hqk1_ζ
        have hmul_q : q * (q ^ (-(k : ℤ) - 1) * ζ) = q ^ (-(k : ℤ)) * ζ := by
          rw [← mul_assoc, ← zpow_one_add₀ hq0, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring]
        rw [hmul_q] at hstep1 hstep2
        exact mul_left_cancel₀
          (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq0)) (zpow_ne_zero _ hqk1_ζ))
          (hstep1.symm.trans (ih.trans hstep2))
    rw [show b = q ^ (-m) * ζ by
      dsimp [ζ]; rw [← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]]
    exact hshift_eq (-m)
end WinquistIdentityProof
end QSeries

/-! ### Part 2: Formal Winquist Series in `R⸨X⸩` and `ℤ⸨X⸩` -/
namespace LaurentSeries
section FormalWinquistCommRing
variable {R : Type*} [CommRing R]
/-- The formal Winquist Laurent series $\mathcal{W}(u, v, A, B, y) \in R\mathopen{\lParen} X
\mathclose{\rParen}$ over a commutative ring `R`, for `u v : Rˣ`, `A B : ℤ`, and `y : ℕ+`. -/
noncomputable def winquistSeries (u v : Rˣ) (A B : ℤ) (y : ℕ+) : R⸨X⸩ :=
  thetaBracket (u ^ 3) (3 * A) (3 * y) * thetaBracket (v ^ 3) (3 * B + (y : ℤ)) (3 * y) -
    HahnSeries.single B (v : R) *
      (thetaBracket (u ^ 3) (3 * A) (3 * y) * thetaBracket (v ^ 3) (3 * B + 2 * (y : ℤ)) (3 * y)) -
    HahnSeries.single (A - B) ((u * v⁻¹ : Rˣ) : R) *
      (thetaBracket (u ^ 3) (3 * A + (y : ℤ)) (3 * y) * thetaBracket (v ^ 3) (3 * B) (3 * y)) +
    HahnSeries.single (2 * A - B) ((u ^ 2 * v⁻¹ : Rˣ) : R) *
      (thetaBracket (u ^ 3) (3 * A + 2 * (y : ℤ)) (3 * y) * thetaBracket (v ^ 3) (3 * B) (3 * y))

/-- Definitional unfolding of `LaurentSeries.winquistSeries`. -/
theorem winquistSeries_def (u v : Rˣ) (A B : ℤ) (y : ℕ+) :
    winquistSeries u v A B y =
      thetaBracket (u ^ 3) (3 * A) (3 * y) * thetaBracket (v ^ 3) (3 * B + (y : ℤ)) (3 * y) -
        HahnSeries.single B (v : R) * (thetaBracket (u ^ 3) (3 * A) (3 * y) *
          thetaBracket (v ^ 3) (3 * B + 2 * (y : ℤ)) (3 * y)) -
        HahnSeries.single (A - B) ((u * v⁻¹ : Rˣ) : R) * (thetaBracket (u ^ 3) (3 * A + (y : ℤ))
          (3 * y) * thetaBracket (v ^ 3) (3 * B) (3 * y)) +
        HahnSeries.single (2 * A - B) ((u ^ 2 * v⁻¹ : Rˣ) : R) * (thetaBracket (u ^ 3)
          (3 * A + 2 * (y : ℤ)) (3 * y) * thetaBracket (v ^ 3) (3 * B) (3 * y)) := by rfl

/-- Expansion compatibility $E_d(\mathcal{W}(u, v, A, B, y)) = \mathcal{W}(u, v, d A, d B, d y)$. -/
theorem winquistSeries_expand (u v : Rˣ) (A B : ℤ) (y d : ℕ+) :
    LaurentSeries.expand R d (winquistSeries u v A B y) =
      winquistSeries u v ((d : ℤ) * A) ((d : ℤ) * B) (d * y) := by
  have hy3 : d * (3 * y) = 3 * (d * y) := PNat.eq (by push_cast; ring)
  have hdy : ((d * y : ℕ+) : ℤ) = (d : ℤ) * (y : ℤ) := by push_cast; rfl
  rw [winquistSeries_def, winquistSeries_def, map_add, map_sub, map_sub]
  simp only [map_mul, expand_single, thetaBracket_expand, hy3, hdy]
  rw [show (d : ℤ) * (3 * A) = 3 * ((d : ℤ) * A) by ring,
    show (d : ℤ) * (3 * B + (y : ℤ)) = 3 * ((d : ℤ) * B) + (d : ℤ) * (y : ℤ) by ring,
    show (d : ℤ) * (3 * B + 2 * (y : ℤ)) = 3 * ((d : ℤ) * B) + 2 * ((d : ℤ) * (y : ℤ)) by ring,
    show (d : ℤ) * (A - B) = (d : ℤ) * A - (d : ℤ) * B by ring,
    show (d : ℤ) * (3 * A + (y : ℤ)) = 3 * ((d : ℤ) * A) + (d : ℤ) * (y : ℤ) by ring,
    show (d : ℤ) * (3 * B) = 3 * ((d : ℤ) * B) by ring,
    show (d : ℤ) * (2 * A - B) = 2 * ((d : ℤ) * A) - (d : ℤ) * B by ring,
    show (d : ℤ) * (3 * A + 2 * (y : ℤ)) = 3 * ((d : ℤ) * A) + 2 * ((d : ℤ) * (y : ℤ)) by ring]

/-- Base-change functoriality of `LaurentSeries.winquistSeries` under a ring homomorphism `φ`. -/
theorem winquistSeries_map {S : Type*} [CommRing S] (φ : R →+* S)
    (u v : Rˣ) (A B : ℤ) (y : ℕ+) :
    (winquistSeries u v A B y).map φ =
      winquistSeries (Units.map φ.toMonoidHom u) (Units.map φ.toMonoidHom v) A B y := by
  have hring (f : R⸨X⸩) : f.map φ = HahnSeries.mapRingHom φ f := by ext n; simp
  have hsingle (e : ℤ) (w : Rˣ) : (HahnSeries.single e (w : R)).map φ =
      HahnSeries.single e ((Units.map φ.toMonoidHom w : Sˣ) : S) := by
    ext n; by_cases h : n = e
    · subst h; simp
    · simp [HahnSeries.coeff_single_of_ne h]
  rw [hring, winquistSeries_def, winquistSeries_def]; simp only [map_add, map_sub, map_mul]
  simp only [← hring, hsingle, thetaBracket_map, ← map_pow, ← map_mul, ← map_inv]

/-- Diagonal vanishing $\mathcal{W}(u, u, A, A, y) = 0$ over any commutative ring `R`. -/
@[simp, grind =] theorem winquistSeries_self (u : Rˣ) (A : ℤ) (y : ℕ+) :
    winquistSeries u u A A y = 0 := by
  rw [winquistSeries_def, sub_self, mul_inv_cancel, Units.val_one, HahnSeries.single_zero_one,
    one_mul, show 2 * A - A = A by ring, show u ^ 2 * u⁻¹ = u by group]; ring

/-- Left shift law for `LaurentSeries.winquistSeries` in `A`. -/
theorem winquistSeries_shift_left (u v : Rˣ) (A B : ℤ) (y : ℕ+) (t : ℤ) :
    winquistSeries u v (A + t * (y : ℤ)) B y =
      HahnSeries.single (-(3 * t * A + 3 * (y : ℤ) * (t * (t - 1) / 2)))
        (((-(u ^ 3)) ^ (-t) : Rˣ).val) * winquistSeries u v A B y := by
  have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
  set c : R := ((-(u ^ 3)) ^ (-t) : Rˣ).val
  set E : ℤ := -(3 * t * A + 3 * (y : ℤ) * (t * (t - 1) / 2))
  have hs0 : thetaBracket (u ^ 3) (3 * (A + t * (y : ℤ))) (3 * y) =
      HahnSeries.single E c * thetaBracket (u ^ 3) (3 * A) (3 * y) := by
    rw [show 3 * (A + t * (y : ℤ)) = 3 * A + t * ((3 * y : ℕ+) : ℤ) by rw [h3y]; ring,
      thetaBracket_shift, h3y]
    exact congrArg (fun e ↦ HahnSeries.single e c * _) (by dsimp [E]; ring)
  have hs (k : ℤ) (w : R) :
      HahnSeries.single (k * (A + t * (y : ℤ)) - B) w *
          thetaBracket (u ^ 3) (3 * (A + t * (y : ℤ)) + k * (y : ℤ)) (3 * y) =
        HahnSeries.single E c * (HahnSeries.single (k * A - B) w *
          thetaBracket (u ^ 3) (3 * A + k * (y : ℤ)) (3 * y)) := by
    rw [show 3 * (A + t * (y : ℤ)) + k * (y : ℤ) =
        (3 * A + k * (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) by rw [h3y]; ring,
      thetaBracket_shift, h3y, ← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_comm w c]
    exact congrArg (fun e ↦ HahnSeries.single e (c * w) * _) (by dsimp [E]; ring)
  have hs1 := hs 1 ((u * v⁻¹ : Rˣ) : R); simp only [one_mul] at hs1
  rw [winquistSeries_def, winquistSeries_def, hs0,
    ← mul_assoc (HahnSeries.single _ ((u * v⁻¹ : Rˣ) : R)), hs1,
    ← mul_assoc (HahnSeries.single _ ((u ^ 2 * v⁻¹ : Rˣ) : R)), hs 2 ((u ^ 2 * v⁻¹ : Rˣ) : R)]; ring

/-- Right shift law for `LaurentSeries.winquistSeries` in `B`. -/
theorem winquistSeries_shift_right (u v : Rˣ) (A B : ℤ) (y : ℕ+) (t : ℤ) :
    winquistSeries u v A (B + t * (y : ℤ)) y =
      HahnSeries.single (-(3 * t * B + t * (y : ℤ) + 3 * (y : ℤ) * (t * (t - 1) / 2)))
        (((-(v ^ 3)) ^ (-t) : Rˣ).val) * winquistSeries u v A B y := by
  have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
  set c : R := ((-(v ^ 3)) ^ (-t) : Rˣ).val
  set E : ℤ := -(3 * t * B + t * (y : ℤ) + 3 * (y : ℤ) * (t * (t - 1) / 2))
  have hs1 : thetaBracket (v ^ 3) (3 * (B + t * (y : ℤ)) + (y : ℤ)) (3 * y) =
      HahnSeries.single E c * thetaBracket (v ^ 3) (3 * B + (y : ℤ)) (3 * y) := by
    rw [show 3 * (B + t * (y : ℤ)) + (y : ℤ) =
        (3 * B + (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) by rw [h3y]; ring, thetaBracket_shift, h3y]
    exact congrArg (fun e ↦ HahnSeries.single e c * _) (by dsimp [E]; ring)
  have hs2 : HahnSeries.single (B + t * (y : ℤ)) (v : R) *
        thetaBracket (v ^ 3) (3 * (B + t * (y : ℤ)) + 2 * (y : ℤ)) (3 * y) =
      HahnSeries.single E c *
        (HahnSeries.single B (v : R) * thetaBracket (v ^ 3) (3 * B + 2 * (y : ℤ)) (3 * y)) := by
    rw [show 3 * (B + t * (y : ℤ)) + 2 * (y : ℤ) =
        (3 * B + 2 * (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) by rw [h3y]; ring,
      thetaBracket_shift, h3y, ← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_comm (v : R) c]
    exact congrArg (fun e ↦ HahnSeries.single e (c * (v : R)) * _) (by dsimp [E]; ring)
  have hs3 (e : ℤ) (w : R) :
      HahnSeries.single (e - (B + t * (y : ℤ))) w *
          thetaBracket (v ^ 3) (3 * (B + t * (y : ℤ))) (3 * y) =
        HahnSeries.single E c *
          (HahnSeries.single (e - B) w * thetaBracket (v ^ 3) (3 * B) (3 * y)) := by
    rw [show 3 * (B + t * (y : ℤ)) = 3 * B + t * ((3 * y : ℕ+) : ℤ) by rw [h3y]; ring,
      thetaBracket_shift, h3y, ← mul_assoc (HahnSeries.single _ w),
      ← mul_assoc (HahnSeries.single E c), HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_comm w c]
    exact congrArg (fun m ↦ HahnSeries.single m (c * w) * _) (by dsimp [E]; ring)
  set U₀ := thetaBracket (u ^ 3) (3 * A) (3 * y)
  set U₁ := thetaBracket (u ^ 3) (3 * A + (y : ℤ)) (3 * y)
  set U₂ := thetaBracket (u ^ 3) (3 * A + 2 * (y : ℤ)) (3 * y)
  rw [winquistSeries_def, winquistSeries_def, hs1]
  linear_combination -U₀ * hs2 - U₁ * hs3 A ((u * v⁻¹ : Rˣ) : R) +
    U₂ * hs3 (2 * A) ((u ^ 2 * v⁻¹ : Rˣ) : R)
end FormalWinquistCommRing
end LaurentSeries

namespace QSeries
private lemma int_unit_cast_ne_zero {𝕜 : Type*} [NormedField 𝕜] (u : ℤˣ) : (u.val : 𝕜) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Formal-to-analytic evaluation bridge: for `‖q‖ < 1` and `q ≠ 0` in `ℂ`,
`LaurentSeries.winquistSeries u v A B y` evaluates absolutely at `q` to
`QSeries.winquistProd ((u.val : ℂ) * q ^ A) ((v.val : ℂ) * q ^ B) (q ^ (y : ℕ))`. -/
theorem hasAbsLaurentSum_winquistSeries {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (u v : ℤˣ) (A B : ℤ) (y : ℕ+) :
    HasAbsLaurentSum (LaurentSeries.winquistSeries u v A B y) q
      (QSeries.winquistProd ((u.val : ℂ) * q ^ A) ((v.val : ℂ) * q ^ B) (q ^ (y : ℕ))) := by
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq y.ne_zero
  have ha : (u.val : ℂ) * q ^ A ≠ 0 := mul_ne_zero (int_unit_cast_ne_zero u) (zpow_ne_zero A hq0)
  have hb : (v.val : ℂ) * q ^ B ≠ 0 := mul_ne_zero (int_unit_cast_ne_zero v) (zpow_ne_zero B hq0)
  rw [LaurentSeries.winquistSeries_def, winquistProd_eq hqy ha hb]
  let ht (w : ℤˣ) (X : ℤ) := hasAbsLaurentSum_thetaBracket hq hq0 (w ^ 3) X (3 * y)
  have ht1 := hasAbsLaurentSum_mul hq0 (ht u (3 * A)) (ht v (3 * B + (y : ℤ)))
  have ht2 := hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_single B (v : ℤ) q)
    (hasAbsLaurentSum_mul hq0 (ht u (3 * A)) (ht v (3 * B + 2 * (y : ℤ))))
  have ht3 := hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_single (A - B) ((u * v⁻¹ : ℤˣ) : ℤ) q)
    (hasAbsLaurentSum_mul hq0 (ht u (3 * A + (y : ℤ))) (ht v (3 * B)))
  have ht4 := hasAbsLaurentSum_mul hq0 (hasAbsLaurentSum_single (2 * A - B)
    ((u ^ 2 * v⁻¹ : ℤˣ) : ℤ) q)
    (hasAbsLaurentSum_mul hq0 (ht u (3 * A + 2 * (y : ℤ))) (ht v (3 * B)))
  convert hasAbsLaurentSum_add (hasAbsLaurentSum_sub (hasAbsLaurentSum_sub ht1 ht2) ht3) ht4 using 1
  have hq3y : (q ^ (y : ℕ)) ^ 3 = q ^ ((3 * y : ℕ+) : ℕ) := by
    rw [← pow_mul]; congr 1; push_cast; ring
  have hcube_zpow (w : ℤˣ) (X : ℤ) :
      ((w.val : ℂ) * q ^ X) ^ 3 = (((w ^ 3 : ℤˣ).val : ℤ) : ℂ) * q ^ (3 * X) := by
    rw [Units.val_pow_eq_pow_val, Int.cast_pow, mul_pow, ← zpow_natCast (q ^ X) 3, ← zpow_mul,
      Nat.cast_ofNat, mul_comm X 3]
  have hshift1 (w : ℤˣ) (X : ℤ) :
      (((w ^ 3 : ℤˣ).val : ℤ) : ℂ) * q ^ (3 * X) * q ^ (y : ℕ) =
        (((w ^ 3 : ℤˣ).val : ℤ) : ℂ) * q ^ (3 * X + (y : ℤ)) := by
    rw [mul_assoc, ← zpow_natCast q (y : ℕ), ← zpow_add₀ hq0]
  have hshift2 (w : ℤˣ) (X : ℤ) :
      (((w ^ 3 : ℤˣ).val : ℤ) : ℂ) * q ^ (3 * X) * (q ^ (y : ℕ)) ^ 2 =
        (((w ^ 3 : ℤˣ).val : ℤ) : ℂ) * q ^ (3 * X + 2 * (y : ℤ)) := by
    rw [mul_assoc, ← pow_mul, ← zpow_natCast q ((y : ℕ) * 2), ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  have hv_inv : (((v⁻¹ : ℤˣ).val : ℤ) : ℂ) = (v.val : ℂ)⁻¹ := by
    rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num
  have hc_uv : (((u * v⁻¹ : ℤˣ).val : ℤ) : ℂ) * q ^ (A - B) =
      ((u.val : ℂ) * q ^ A) / ((v.val : ℂ) * q ^ B) := by
    rw [Units.val_mul, Int.cast_mul, hv_inv, zpow_sub₀ hq0]
    field_simp [int_unit_cast_ne_zero v, zpow_ne_zero B hq0]
  have hc_u2v : (((u ^ 2 * v⁻¹ : ℤˣ).val : ℤ) : ℂ) * q ^ (2 * A - B) =
      ((u.val : ℂ) * q ^ A) ^ 2 / ((v.val : ℂ) * q ^ B) := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_mul, Int.cast_pow, hv_inv,
      zpow_sub₀ hq0, mul_comm 2 A, zpow_mul, zpow_two]
    field_simp [int_unit_cast_ne_zero v, zpow_ne_zero B hq0]
  rw [hq3y, hcube_zpow u A, hcube_zpow v B, hshift1, hshift2, hshift1, hshift2, hc_uv, hc_u2v]
end QSeries

namespace LaurentSeries
section FormalWinquistInt
private lemma winquistSeries_eq_zero_of_prod_zero {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (h0 : ∀ q : ℂ, ‖q‖ < 1 → q ≠ 0 →
      QSeries.winquistProd ((u.val : ℂ) * q ^ A) ((v.val : ℂ) * q ^ B) (q ^ (y : ℕ)) = 0) :
    winquistSeries u v A B y = 0 :=
  QSeries.eq_of_hasAbsLaurentSum_complex (h := fun _ ↦ 0)
    (fun q hq0 hq ↦ by
      have h := QSeries.hasAbsLaurentSum_winquistSeries hq (norm_pos_iff.mp hq0) u v A B y
      rwa [h0 q hq (norm_pos_iff.mp hq0)] at h)
    (fun q _ _ ↦ QSeries.hasAbsLaurentSum_zero q)

/-- Vanishing of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `u = 1` and `(y : ℤ) ∣ A`. -/
theorem winquistSeries_eq_zero_of_dvd_left {v : ℤˣ} {A B : ℤ} {y : ℕ+} (hA : (y : ℤ) ∣ A) :
    winquistSeries (1 : ℤˣ) v A B y = 0 :=
  winquistSeries_eq_zero_of_prod_zero fun q hq hq0 ↦ by
    rw [Units.val_one, Int.cast_one, one_mul, QSeries.winquistProd_def,
      QSeries.thetaBracket_zpow_eq_zero hq hq0 hA]; ring

/-- Vanishing of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `v = 1` and `(y : ℤ) ∣ B`. -/
theorem winquistSeries_eq_zero_of_dvd_right {u : ℤˣ} {A B : ℤ} {y : ℕ+} (hB : (y : ℤ) ∣ B) :
    winquistSeries u (1 : ℤˣ) A B y = 0 :=
  winquistSeries_eq_zero_of_prod_zero fun q hq hq0 ↦ by
    rw [Units.val_one, Int.cast_one, one_mul, QSeries.winquistProd_def,
      QSeries.thetaBracket_zpow_eq_zero hq hq0 hB]; ring

/-- Vanishing of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `v = u` and `(y : ℤ) ∣ A + B`. -/
theorem winquistSeries_eq_zero_of_dvd_add {u : ℤˣ} {A B : ℤ} {y : ℕ+} (hAB : (y : ℤ) ∣ A + B) :
    winquistSeries u u A B y = 0 :=
  winquistSeries_eq_zero_of_prod_zero fun q hq hq0 ↦ by
    have hu2 : (u.val : ℂ) * (u.val : ℂ) = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    rw [QSeries.winquistProd_def, show ((u.val : ℂ) * q ^ A) * ((u.val : ℂ) * q ^ B) =
      ((u.val : ℂ) * (u.val : ℂ)) * (q ^ A * q ^ B) by ring, hu2, one_mul, ← zpow_add₀ hq0,
      QSeries.thetaBracket_zpow_eq_zero hq hq0 hAB]; ring

/-- Vanishing of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `v = u` and `(y : ℤ) ∣ A - B`. -/
theorem winquistSeries_eq_zero_of_dvd_sub {u : ℤˣ} {A B : ℤ} {y : ℕ+} (hAB : (y : ℤ) ∣ A - B) :
    winquistSeries u u A B y = 0 :=
  winquistSeries_eq_zero_of_prod_zero fun q hq hq0 ↦ by
    have hu_ne : (u.val : ℂ) ≠ 0 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    rw [QSeries.winquistProd_def, mul_div_mul_left _ _ hu_ne, ← zpow_sub₀ hq0,
      QSeries.thetaBracket_zpow_eq_zero hq hq0 hAB]; ring

private lemma two_dvd_coeff_winquistSeries_of_one {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (h1 : winquistSeries (1 : ℤˣ) (1 : ℤˣ) A B y = 0) (n : ℤ) :
    (2 : ℤ) ∣ (winquistSeries u v A B y).coeff n := by
  have hunit (w : ℤˣ) : Units.map (Int.castRingHom (ZMod 2)).toMonoidHom w =
      Units.map (Int.castRingHom (ZMod 2)).toMonoidHom (1 : ℤˣ) := by
    rcases Int.units_eq_one_or w with rfl | rfl
    · rfl
    · ext; decide
  have hmap : (winquistSeries u v A B y).map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [winquistSeries_map, hunit u, hunit v, ← winquistSeries_map, h1]; ext k; simp
  have hc := congrArg (fun g : (ZMod 2)⸨X⸩ ↦ g.coeff n) hmap
  rw [HahnSeries.map_coeff, HahnSeries.coeff_zero, Int.coe_castRingHom] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc

/-- Coefficientwise parity of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `(y : ℤ) ∣ A`. -/
theorem two_dvd_coeff_winquistSeries_of_dvd_left {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (hA : (y : ℤ) ∣ A) (n : ℤ) : (2 : ℤ) ∣ (winquistSeries u v A B y).coeff n :=
  two_dvd_coeff_winquistSeries_of_one (winquistSeries_eq_zero_of_dvd_left hA) n

/-- Coefficientwise parity of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `(y : ℤ) ∣ B`. -/
theorem two_dvd_coeff_winquistSeries_of_dvd_right {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (hB : (y : ℤ) ∣ B) (n : ℤ) : (2 : ℤ) ∣ (winquistSeries u v A B y).coeff n :=
  two_dvd_coeff_winquistSeries_of_one (winquistSeries_eq_zero_of_dvd_right hB) n

/-- Coefficientwise parity of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `(y : ℤ) ∣ A + B`. -/
theorem two_dvd_coeff_winquistSeries_of_dvd_add {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (hAB : (y : ℤ) ∣ A + B) (n : ℤ) : (2 : ℤ) ∣ (winquistSeries u v A B y).coeff n :=
  two_dvd_coeff_winquistSeries_of_one (winquistSeries_eq_zero_of_dvd_add hAB) n

/-- Coefficientwise parity of `LaurentSeries.winquistSeries` in `ℤ⸨X⸩` when `(y : ℤ) ∣ A - B`. -/
theorem two_dvd_coeff_winquistSeries_of_dvd_sub {u v : ℤˣ} {A B : ℤ} {y : ℕ+}
    (hAB : (y : ℤ) ∣ A - B) (n : ℤ) : (2 : ℤ) ∣ (winquistSeries u v A B y).coeff n :=
  two_dvd_coeff_winquistSeries_of_one (winquistSeries_eq_zero_of_dvd_sub hAB) n

/-- Swap antisymmetry $\mathcal{W}(v, u, B, A, y) = -(v u^{-1}) X^{B - A}
\mathcal{W}(u, v, A, B, y)$ in `ℤ⸨X⸩`. -/
theorem winquistSeries_swap (u v : ℤˣ) (A B : ℤ) (y : ℕ+) :
    winquistSeries v u B A y =
      -(HahnSeries.single (B - A) ((v * u⁻¹ : ℤˣ) : ℤ)) * winquistSeries u v A B y := by
  refine QSeries.eq_of_hasAbsLaurentSum_complex
    (h := fun q ↦ QSeries.winquistProd ((v.val : ℂ) * q ^ B) ((u.val : ℂ) * q ^ A) (q ^ (y : ℕ)))
    (fun q hq0 hq ↦ QSeries.hasAbsLaurentSum_winquistSeries hq (norm_pos_iff.mp hq0) v u B A y)
    (fun q hq0 hq ↦ ?_)
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq y.ne_zero
  have hu_ne : (u.val : ℂ) ≠ 0 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hv_ne : (v.val : ℂ) ≠ 0 := by rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num
  have hs := QSeries.hasAbsLaurentSum_neg
    (QSeries.hasAbsLaurentSum_single (B - A) ((v * u⁻¹ : ℤˣ) : ℤ) q)
  convert QSeries.hasAbsLaurentSum_mul hq_ne hs
    (QSeries.hasAbsLaurentSum_winquistSeries hq hq_ne u v A B y) using 1
  rw [QSeries.winquistProd_swap hqy (pow_ne_zero _ hq_ne)
    (mul_ne_zero hu_ne (zpow_ne_zero A hq_ne)) (mul_ne_zero hv_ne (zpow_ne_zero B hq_ne))]
  have hu_inv : (((u⁻¹ : ℤˣ).val : ℤ) : ℂ) = (u.val : ℂ)⁻¹ := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  congr 1; rw [Units.val_mul, Int.cast_mul, hu_inv, zpow_sub₀ hq_ne]
  field_simp [hu_ne, zpow_ne_zero A hq_ne]
end FormalWinquistInt
end LaurentSeries

/-! ### Part 3: Partition Coefficient Majorants and $q$-Pochhammer Evaluation Bridges -/

namespace PowerSeries
section PartitionCoeffBounds
/-- Coefficient majorant `|(coeff n (restrictedPartitionSeries P))| ≤ card n.Partition`. -/
theorem natAbs_coeff_restrictedPartitionSeries_le_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (coeff n (restrictedPartitionSeries P)).natAbs ≤ Fintype.card n.Partition := by
  rw [coeff_restrictedPartitionSeries, Int.natAbs_natCast]; exact Finset.card_le_univ _

/-- Coefficient majorant `|(coeff n (distinctPartitionSeries P))| ≤ card n.Partition`. -/
theorem natAbs_coeff_distinctPartitionSeries_le_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (coeff n (distinctPartitionSeries P)).natAbs ≤ Fintype.card n.Partition := by
  rw [coeff_distinctPartitionSeries, Int.natAbs_natCast]; exact Finset.card_le_univ _

/-- Coefficient majorant `|(coeff n (distinctSignedPartitionSeries P))| ≤ card n.Partition`. -/
theorem natAbs_coeff_distinctSignedPartitionSeries_le_card (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) : (coeff n (distinctSignedPartitionSeries P)).natAbs ≤ Fintype.card n.Partition := by
  let S := Nat.Partition.distincts n ∩ Nat.Partition.restricted n P
  have h1 : ((coeff n (distinctSignedPartitionSeries P)).natAbs : ℤ) ≤ (S.card : ℤ) := by
    rw [Int.natCast_natAbs, coeff_distinctSignedPartitionSeries]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [S])
  exact (Nat.cast_le.mp h1).trans (Finset.card_le_univ S)

/-- Coefficient majorant `|(coeff n (invQPochInfSeries a p))| ≤ card n.Partition` for `a, p > 0`. -/
theorem natAbs_coeff_invQPochInfSeries_le_card {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (n : ℕ) :
    (coeff n (invQPochInfSeries a p)).natAbs ≤ Fintype.card n.Partition := by
  rw [invQPochInfSeries_eq_restrictedPartitionSeries ha hp]
  exact natAbs_coeff_restrictedPartitionSeries_le_card _ n
end PartitionCoeffBounds
end PowerSeries

namespace QSeries
section PowerSeriesBridges
/-- Bridge from absolutely convergent power-series evaluation on `ℕ` to `QSeries.HasAbsLaurentSum`
for `(F : ℤ⸨X⸩)`. -/
theorem hasAbsLaurentSum_coe_powerSeries {𝕜 : Type*} [NormedField 𝕜] (F : ℤ⟦X⟧) {q v : 𝕜}
    (hnorm : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖)
    (hsum : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n) v) :
    HasAbsLaurentSum (F : ℤ⸨X⸩) q v := by
  have hcoeff_nat (n : ℕ) : (((F : ℤ⸨X⸩).coeff (n : ℤ) : ℤ) : 𝕜) * q ^ (n : ℤ) =
      ((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n := by
    rw [LaurentSeries.coeff_coe_powerSeries, zpow_natCast]
  have hzero_off (n : ℤ) (hn : n ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      (((F : ℤ⸨X⸩).coeff n : ℤ) : 𝕜) * q ^ n = 0 := by
    rw [show (F : ℤ⸨X⸩).coeff n = 0 by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]; simpa using hn,
      Int.cast_zero, zero_mul]
  exact ⟨by
      rw [← Nat.cast_injective.summable_iff (fun n hn ↦ by rw [hzero_off n hn, norm_zero])]
      exact hnorm.congr fun n ↦ (congrArg norm (hcoeff_nat n)).symm,
    by rw [← Nat.cast_injective.hasSum_iff hzero_off]; exact hsum.congr_fun hcoeff_nat⟩

private lemma summable_card_partition_mul_norm_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n := by
  have hnorm_q : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
  refine (Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := ℝ)
    Combinatorics.hasPolyWeightGrowth_const_one hnorm_q).congr fun n ↦ ?_
  rw [Combinatorics.weightedPartitionCount_const_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg (norm_nonneg q)]

private lemma norm_intCast_mul_pow_le_card_partition {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧}
    (hF : ∀ n : ℕ, (PowerSeries.coeff n F).natAbs ≤ Fintype.card n.Partition) (q : 𝕜) (n : ℕ) :
    ‖((PowerSeries.coeff n F : ℤ) : 𝕜) * q ^ n‖ ≤ (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n := by
  have hnat (k : ℕ) : ‖(k : 𝕜)‖ ≤ (k : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)
  rw [norm_mul, norm_pow, ← norm_natAbs (PowerSeries.coeff n F)]
  exact mul_le_mul_of_nonneg_right ((hnat _).trans (by exact_mod_cast hF n))
    (pow_nonneg (norm_nonneg q) n)

private lemma tsum_prod_one_add_X_pow_eval {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c : ℤ)
    (a p m : ℕ) : (∑' n : ℕ, ((PowerSeries.coeff n
      (∏ k ∈ Finset.range m, (1 + PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ (a + p * k))) : ℤ) :
        𝕜) * q ^ n) = ∏ k ∈ Finset.range m, (1 + (c : 𝕜) * q ^ (a + p * k)) := by
  let Q (r : ℕ) : Polynomial ℤ :=
    ∏ k ∈ Finset.range r, (1 + Polynomial.C c * Polynomial.X ^ (a + p * k))
  have hcoe (r : ℕ) : (Q r : ℤ⟦X⟧) =
      ∏ k ∈ Finset.range r, (1 + PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ (a + p * k)) := by
    induction r with
    | zero => simp [Q]
    | succ r ih => simp only [Q, Finset.prod_range_succ, Polynomial.coe_mul, ih,
        Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X]
  have heval (r : ℕ) : (Q r).eval₂ (Int.castRingHom 𝕜) q =
      ∏ k ∈ Finset.range r, (1 + (c : 𝕜) * q ^ (a + p * k)) := by
    induction r with
    | zero => simp [Q]
    | succ r ih => simp only [Q, Finset.prod_range_succ, Polynomial.eval₂_mul, ih,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        Int.coe_castRingHom]
  rw [← hcoe m, tsum_eq_sum (s := Finset.range ((Q m).natDegree + 1)) fun n hn ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hn))), Int.cast_zero, zero_mul]]
  simp only [Polynomial.coeff_coe]; rw [← heval m, Polynomial.eval₂_eq_sum_range]; rfl

private lemma arith_pred_le_iff {a p N m : ℕ} (hp : 0 < p) :
    ((a ≤ m ∧ p ∣ m - a) ∧ m ≤ a + p * N) ↔
      m ∈ (Finset.range (N + 1)).image (fun k ↦ a + p * k) := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨⟨ham, ⟨k, hk⟩⟩, hle⟩ ↦ ?_, fun ⟨k, hk, hmk⟩ ↦ ?_⟩
  · exact ⟨k, Nat.lt_succ_iff.mpr (Nat.le_of_mul_le_mul_left (by omega) hp), by omega⟩
  · subst hmk; exact ⟨⟨Nat.le_add_right a _, ⟨k, by omega⟩⟩,
      Nat.add_le_add_left (Nat.mul_le_mul_left p (by omega)) a⟩

private lemma coeff_eq_of_mul_dvd_sub_one {F F₁ F₂ : ℤ⟦X⟧} {n : ℕ}
    (hsplit : F = F₁ * F₂) (hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) ∣ F₂ - 1) :
    PowerSeries.coeff n F₁ = PowerSeries.coeff n F := by
  rw [show F = F₁ + F₁ * (F₂ - 1) by rw [hsplit]; ring, map_add,
    PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdvd _) n (Nat.lt_succ_self n), add_zero]

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
private lemma hasSum_of_approx_prefix {u : ℕ → 𝕜} {uApprox : ℕ → ℕ → 𝕜} {B : ℕ → ℝ} {L : 𝕜}
    (hB : Summable B) (hu : ∀ n, ‖u n‖ ≤ B n) (hApprox : ∀ N n, ‖uApprox N n‖ ≤ B n)
    (heq : ∀ N n, n ≤ N → uApprox N n = u n)
    (hlim : Filter.Tendsto (fun N ↦ ∑' n, uApprox N n) Filter.atTop (nhds L)) :
    Summable (fun n ↦ ‖u n‖) ∧ HasSum u L := by
  have hu_norm : Summable fun n ↦ ‖u n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu hB
  have hA_norm (N : ℕ) : Summable fun n ↦ ‖uApprox N n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hApprox N) hB
  refine ⟨hu_norm, ?_⟩; have h2B : Summable fun n ↦ 2 * B n := hB.mul_left 2
  have htail_lim : Filter.Tendsto (fun N ↦ ∑' k : ℕ, 2 * B (k + (N + 1)))
      Filter.atTop (nhds 0) := by
    have hident (N : ℕ) : ∑' k : ℕ, 2 * B (k + (N + 1)) =
        (∑' n : ℕ, 2 * B n) - ∑ n ∈ Finset.range (N + 1), 2 * B n := by
      linarith [h2B.sum_add_tsum_nat_add (N + 1)]
    simp_rw [hident]; simpa only [sub_self, Function.comp_apply] using
      (tendsto_const_nhds (x := ∑' n : ℕ, 2 * B n)).sub
        (h2B.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  have hdiff_lim : Filter.Tendsto (fun N ↦ ‖(∑' n, uApprox N n) - (∑' n, u n)‖)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail_lim
    have hd_norm : Summable fun n ↦ ‖uApprox N n - u n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
        ((hA_norm N).add hu_norm)
    rw [← Summable.tsum_sub (hA_norm N).of_norm hu_norm.of_norm]
    have h0 : ∑ n ∈ Finset.range (N + 1), ‖uApprox N n - u n‖ = 0 := Finset.sum_eq_zero fun n hn ↦
      by rw [heq N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), sub_self, norm_zero]
    calc ‖∑' n, (uApprox N n - u n)‖ ≤ ∑' n, ‖uApprox N n - u n‖ := norm_tsum_le_tsum_norm hd_norm
      _ = ∑' k, ‖uApprox N (k + (N + 1)) - u (k + (N + 1))‖ := by
          rw [← hd_norm.sum_add_tsum_nat_add (N + 1), h0, zero_add]
      _ ≤ ∑' k, 2 * B (k + (N + 1)) := Summable.tsum_le_tsum
          (fun k ↦ (norm_sub_le _ _).trans
            ((add_le_add (hApprox N _) (hu _)).trans_eq (two_mul _).symm))
          (hd_norm.comp_injective (add_left_injective (N + 1)))
          (h2B.comp_injective (add_left_injective (N + 1)))
  rw [← tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_lim) hlim]
  exact hu_norm.of_norm.hasSum

private lemma hasAbsLaurentSum_of_arith_approx (F : ℤ⟦X⟧) (Ft : ℕ → ℤ⟦X⟧) (c : ℤ) (z : 𝕜)
    {a p : ℕ} (hp : 0 < p) {q : 𝕜} (hq : ‖q‖ < 1) (hz : -(c : 𝕜) * q ^ a = z)
    (hF_le : ∀ n, (PowerSeries.coeff n F).natAbs ≤ Fintype.card n.Partition)
    (hFt_le : ∀ N n, (PowerSeries.coeff n (Ft N)).natAbs ≤ Fintype.card n.Partition)
    (hprod : ∀ N, Ft N = ∏ k ∈ Finset.range (N + 1),
      (1 + PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ (a + p * k)))
    (hcoeff : ∀ N n, n ≤ N → PowerSeries.coeff n (Ft N) = PowerSeries.coeff n F) :
    HasAbsLaurentSum (F : ℤ⸨X⸩) q (TauCeti.qPochhammerInf z (q ^ p)) := by
  have hqp : ‖q ^ p‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hp.ne'
  have ⟨hnorm, hsum⟩ := hasSum_of_approx_prefix (L := TauCeti.qPochhammerInf z (q ^ p))
    (summable_card_partition_mul_norm_pow hq) (norm_intCast_mul_pow_le_card_partition hF_le q)
    (fun N ↦ norm_intCast_mul_pow_le_card_partition (hFt_le N) q)
    (fun N n hn ↦ by rw [hcoeff N n hn]) (by
      have heval (N : ℕ) : (∑' n : ℕ, ((PowerSeries.coeff n (Ft N) : ℤ) : 𝕜) * q ^ n) =
          TauCeti.qPochhammer z (q ^ p) (N + 1) := by
        rw [hprod N, tsum_prod_one_add_X_pow_eval q c a p (N + 1), TauCeti.qPochhammer_def]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_add, pow_mul, ← hz]; ring
      simp_rw [heval]
      exact (TauCeti.tendsto_qPochhammer hqp z).comp (Filter.tendsto_add_atTop_nat 1))
  exact hasAbsLaurentSum_coe_powerSeries _ hnorm hsum

/-- Formal-to-analytic bridge for `PowerSeries.distinctSignedPartitionSeries` on $a + p k$: for
`a, p > 0` and `‖q‖ < 1`, it evaluates absolutely at `q` to
`TauCeti.qPochhammerInf (q ^ a) (q ^ p)`. -/
theorem hasAbsLaurentSum_distinctSigned_arith {a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasAbsLaurentSum
      (PowerSeries.distinctSignedPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a) : ℤ⸨X⸩) q
      (TauCeti.qPochhammerInf (q ^ a) (q ^ p)) := by
  let P (m : ℕ) : Prop := a ≤ m ∧ p ∣ m - a
  let Ple (N m : ℕ) : Prop := P m ∧ m ≤ a + p * N
  let Pgt (N m : ℕ) : Prop := P m ∧ a + p * N < m
  exact hasAbsLaurentSum_of_arith_approx (PowerSeries.distinctSignedPartitionSeries P)
    (fun N ↦ PowerSeries.distinctSignedPartitionSeries (Ple N)) (-1) (q ^ a) hp hq
    (by rw [Int.cast_neg, Int.cast_one, neg_neg, one_mul])
    (PowerSeries.natAbs_coeff_distinctSignedPartitionSeries_le_card P)
    (fun N ↦ PowerSeries.natAbs_coeff_distinctSignedPartitionSeries_le_card (Ple N))
    (fun N ↦ by
      rw [PowerSeries.distinctSignedPartitionSeries_eq_prod_of_finite
        (s := (Finset.range (N + 1)).image (fun k ↦ a + p * k))
        (fun m hm ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm; omega)
        (fun m _ ↦ arith_pred_le_iff hp),
        Finset.prod_image (fun i _ j _ hij ↦ mul_left_cancel₀ hp.ne' (Nat.add_left_cancel hij))]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [map_neg, map_one, neg_one_mul, sub_eq_add_neg])
    (fun N n hn ↦ coeff_eq_of_mul_dvd_sub_one
      ((PowerSeries.distinctSignedPartitionSeries_congr (Q := fun m ↦ Ple N m ∨ Pgt N m)
        (fun m _ ↦ ⟨fun hm ↦ (le_or_gt m (a + p * N)).imp (⟨hm, ·⟩) (⟨hm, ·⟩),
          fun h ↦ h.elim And.left And.left⟩)).trans
        (PowerSeries.distinctSignedPartitionSeries_or_of_disjoint
          fun _ hm ↦ not_lt_of_ge hm.1.2 hm.2.2))
      (PowerSeries.X_pow_dvd_distinctSignedPartitionSeries_sub_one
        fun m _ hmn hm ↦ by linarith [hm.2, show n ≤ a + p * N by nlinarith]))

/-- Formal-to-analytic bridge for `PowerSeries.distinctPartitionSeries` on $a + p k$: for
`a, p > 0` and `‖q‖ < 1`, it evaluates absolutely at `q` to
`TauCeti.qPochhammerInf (-(q ^ a)) (q ^ p)`. -/
theorem hasAbsLaurentSum_distinct_arith {a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasAbsLaurentSum
      (PowerSeries.distinctPartitionSeries (fun m ↦ a ≤ m ∧ p ∣ m - a) : ℤ⸨X⸩) q
      (TauCeti.qPochhammerInf (-(q ^ a)) (q ^ p)) := by
  let P (m : ℕ) : Prop := a ≤ m ∧ p ∣ m - a; let Ple (N m : ℕ) : Prop := P m ∧ m ≤ a + p * N
  let Pgt (N m : ℕ) : Prop := P m ∧ a + p * N < m
  exact hasAbsLaurentSum_of_arith_approx (PowerSeries.distinctPartitionSeries P)
    (fun N ↦ PowerSeries.distinctPartitionSeries (Ple N)) 1 (-(q ^ a)) hp hq
    (by rw [Int.cast_one, neg_one_mul]) (PowerSeries.natAbs_coeff_distinctPartitionSeries_le_card P)
    (fun N ↦ PowerSeries.natAbs_coeff_distinctPartitionSeries_le_card (Ple N)) (fun N ↦ by
      rw [PowerSeries.distinctPartitionSeries_eq_prod_of_finite
        (s := (Finset.range (N + 1)).image (fun k ↦ a + p * k))
        (fun m hm ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm; omega)
        (fun m _ ↦ arith_pred_le_iff hp),
        Finset.prod_image (fun i _ j _ hij ↦ mul_left_cancel₀ hp.ne' (Nat.add_left_cancel hij))]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [map_one, one_mul])
    (fun N n hn ↦ coeff_eq_of_mul_dvd_sub_one
      ((PowerSeries.distinctPartitionSeries_congr (Q := fun m ↦ Ple N m ∨ Pgt N m)
        (fun m _ ↦ ⟨fun hm ↦ (le_or_gt m (a + p * N)).imp (⟨hm, ·⟩) (⟨hm, ·⟩),
          fun h ↦ h.elim And.left And.left⟩)).trans
        (PowerSeries.distinctPartitionSeries_or_of_disjoint
          fun _ hm ↦ not_lt_of_ge hm.1.2 hm.2.2))
      (PowerSeries.X_pow_dvd_distinctPartitionSeries_sub_one
        fun m _ hmn hm ↦ by linarith [hm.2, show n ≤ a + p * N by nlinarith]))

/-- Formal-to-analytic bridge for `PowerSeries.invQPochInfSeries`: for `a, p > 0` and `‖q‖ < 1`,
`PowerSeries.invQPochInfSeries a p` evaluates absolutely at `q` to
`(TauCeti.qPochhammerInf (q ^ a) (q ^ p))⁻¹`. -/
theorem hasAbsLaurentSum_invQPochInfSeries {a p : ℕ} (ha : 0 < a) (hp : 0 < p)
    {q : 𝕜} (hq : ‖q‖ < 1) : HasAbsLaurentSum (PowerSeries.invQPochInfSeries a p : ℤ⸨X⸩) q
      (TauCeti.qPochhammerInf (q ^ a) (q ^ p))⁻¹ := by
  have hnorm : Summable fun n : ℕ ↦
      ‖((PowerSeries.coeff n (PowerSeries.invQPochInfSeries a p) : ℤ) : 𝕜) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_intCast_mul_pow_le_card_partition
        (PowerSeries.natAbs_coeff_invQPochInfSeries_le_card ha hp) q)
      (summable_card_partition_mul_norm_pow hq)
  have hS := hasAbsLaurentSum_coe_powerSeries _ hnorm hnorm.of_norm.hasSum
  by_cases hq0 : q = 0
  · subst hq0
    have hS1 : (∑' n : ℕ, ((PowerSeries.coeff n (PowerSeries.invQPochInfSeries a p) : ℤ) : 𝕜) *
        (0 : 𝕜) ^ n) = 1 := by
      rw [tsum_eq_single 0]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_invQPochInfSeries]
        simp
      · intro n hn; rw [zero_pow hn, mul_zero]
    rw [hS1] at hS; rwa [zero_pow ha.ne', TauCeti.qPochhammerInf_zero_left, inv_one]
  · have hmul := hasAbsLaurentSum_mul hq0 hS (hasAbsLaurentSum_distinctSigned_arith ha hp hq)
    rw [← PowerSeries.coe_mul, PowerSeries.invQPochInfSeries_mul_distinctSigned_arith ha hp,
      PowerSeries.coe_one] at hmul
    rwa [eq_inv_of_mul_eq_one_left (hmul.2.unique (hasAbsLaurentSum_one q).2)] at hS
end PowerSeriesBridges

/-! ### Concrete Non-Vacuity Witnesses -/
section Witnesses
private lemma thetaBracket_ne_zero_of_norm_lt {z q : ℂ} (hq : ‖q‖ < 1) (hz1 : ‖z‖ < 1)
    (hz2 : ‖q / z‖ < 1) : thetaBracket z q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz1)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz2))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Concrete non-vacuity witness for `QSeries.winquistProd` and `QSeries.winquistProd_eq` at
`a = -3 / 4`, `b = 3 / 4`, `q = 1 / 2` over `ℂ`. -/
theorem winquistProd_witness :
    winquistProd (-3 / 4 : ℂ) (3 / 4 : ℂ) (1 / 2 : ℂ) =
      thetaBracket ((-3 / 4 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3) *
          thetaBracket ((3 / 4 : ℂ) ^ 3 * (1 / 2 : ℂ)) ((1 / 2 : ℂ) ^ 3) -
        (3 / 4 : ℂ) * (thetaBracket ((-3 / 4 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3) *
          thetaBracket ((3 / 4 : ℂ) ^ 3 * (1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 3)) -
        ((-3 / 4 : ℂ) / (3 / 4 : ℂ)) *
          (thetaBracket ((-3 / 4 : ℂ) ^ 3 * (1 / 2 : ℂ)) ((1 / 2 : ℂ) ^ 3) *
            thetaBracket ((3 / 4 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3)) +
        ((-3 / 4 : ℂ) ^ 2 / (3 / 4 : ℂ)) *
          (thetaBracket ((-3 / 4 : ℂ) ^ 3 * (1 / 2 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 3) *
            thetaBracket ((3 / 4 : ℂ) ^ 3) ((1 / 2 : ℂ) ^ 3)) ∧
      winquistProd (-3 / 4 : ℂ) (3 / 4 : ℂ) (1 / 2 : ℂ) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨winquistProd_eq hq (by norm_num) (by norm_num), ?_⟩; rw [winquistProd_def]
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hf4 : thetaBracket ((-3 / 4 : ℂ) / (3 / 4 : ℂ)) (1 / 2 : ℂ) ≠ 0 := by
    rw [show (-3 / 4 : ℂ) / (3 / 4 : ℂ) = -1 by norm_num, thetaBracket_def]
    exact mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq (by norm_num) (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))) hqq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (thetaBracket_ne_zero_of_norm_lt hq (by norm_num) (by norm_num))
      (thetaBracket_ne_zero_of_norm_lt hq (by norm_num) (by norm_num)))
    (thetaBracket_ne_zero_of_norm_lt hq (by norm_num) (by norm_num))) hf4)
    (pow_ne_zero 2 (inv_ne_zero hqq))

/-- Concrete non-vacuity witness for `LaurentSeries.winquistSeries` and
`QSeries.hasAbsLaurentSum_winquistSeries` at `(u, v, A, B, y, q) = (-1, 1, 2, 1, 4, 1 / 2)`. -/
theorem winquistSeries_witness :
    HasAbsLaurentSum (LaurentSeries.winquistSeries (-1 : ℤˣ) (1 : ℤˣ) 2 1 4) (1 / 2 : ℂ)
        (winquistProd (-1 / 4 : ℂ) (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 4)) ∧
      winquistProd (-1 / 4 : ℂ) (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 4) ≠ 0 ∧
      LaurentSeries.winquistSeries (-1 : ℤˣ) (1 : ℤˣ) 2 1 4 ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq4 : ‖(1 / 2 : ℂ) ^ 4‖ < 1 := by norm_num
  have h := hasAbsLaurentSum_winquistSeries hq (by norm_num) (-1 : ℤˣ) (1 : ℤˣ) 2 1 4
  rw [show (((-1 : ℤˣ).val : ℤ) : ℂ) * (1 / 2 : ℂ) ^ (2 : ℤ) = -1 / 4 by norm_num,
    show (((1 : ℤˣ).val : ℤ) : ℂ) * (1 / 2 : ℂ) ^ (1 : ℤ) = 1 / 2 by norm_num] at h
  have hqq := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hw_ne : winquistProd (-1 / 4 : ℂ) (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 4) ≠ 0 := by
    rw [winquistProd_def]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (thetaBracket_ne_zero_of_norm_lt hq4 (by norm_num) (by norm_num))
        (thetaBracket_ne_zero_of_norm_lt hq4 (by norm_num) (by norm_num)))
      (thetaBracket_ne_zero_of_norm_lt hq4 (by norm_num) (by norm_num)))
      (thetaBracket_ne_zero_of_norm_lt hq4 (by norm_num) (by norm_num)))
      (pow_ne_zero 2 (inv_ne_zero hqq))
  exact ⟨h, hw_ne, fun h0 ↦ hw_ne ((h0 ▸ h).2.unique (hasAbsLaurentSum_zero (1 / 2 : ℂ)).2)⟩

/-- Concrete non-vacuity witness for `QSeries.hasAbsLaurentSum_invQPochInfSeries` at `a = 1`,
`p = 2`, and `q = 1 / 2` over `ℂ`. -/
theorem invQPochInfSeries_witness :
    HasAbsLaurentSum (PowerSeries.invQPochInfSeries 1 2 : ℤ⸨X⸩) (1 / 2 : ℂ)
        (TauCeti.qPochhammerInf (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 2))⁻¹ ∧
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) ((1 / 2 : ℂ) ^ 2))⁻¹ ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 2 : ℂ) ^ 2‖ < 1 := by norm_num
  have h := hasAbsLaurentSum_invQPochInfSeries (a := 1) (p := 2) (by omega) (by omega) hq
  rw [pow_one] at h; exact ⟨h, inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)⟩
end Witnesses
end QSeries
