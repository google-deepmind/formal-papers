module

public import PaperLib.Analysis.QCalculus.BaileyPsi

import PaperLib.Analysis.QCalculus.RamanujanPsi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Weierstrass ${}_6\psi_6$ Specialization and Agarwal's Bilateral Difference Identity

Universe-polymorphic algebraic and normed-field theory of the Weierstrass specialization
($P = x y$, $Q = R = x$, $S = T = y$) of Bailey's very-well-poised ${}_6\psi_6$ series and
Agarwal's bilateral difference reduction and infinite-product evaluation.

## Main declarations

* Weierstrass ${}_6\psi_6$ specialization and summability:
  `QCalculus.summable_norm_weierstrass_bailey66`, `QCalculus.summable_weierstrass_bailey66`,
  `QCalculus.tsum_weierstrass_bailey66`, `QCalculus.tsum_weierstrass_bailey66_sq`.
* Agarwal's bilateral difference identities:
  `QCalculus.agarwalBilateralDiffTerm_eq`, `QCalculus.summable_norm_agarwal_bilateral_diff`,
  `QCalculus.summable_agarwal_bilateral_diff`, `QCalculus.tsum_agarwal_bilateral_diff`,
  `QCalculus.tsum_agarwal_bilateral_diff_sq`, `QCalculus.tsum_agarwal_bilateral_diff_eq_prod`.
* Boundary non-summability:
  `QCalculus.not_summable_agarwal_bilateral_diff_one`,
  `QCalculus.not_summable_agarwal_bilateral_diff_at_boundary`.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On a new modular equation of degree five and
  Eisenstein series identities of associated levels*, arXiv:2604.22267 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace QCalculus

open TauCeti (qPochhammerInf qPochhammerInf_eq_mul_shift qPochhammerInf_ne_zero
  qPochhammerInf_ne_zero_of_norm_lt_one)

/-! ### Weierstrass specialization of Bailey's ${}_6\psi_6$ series -/

section WeierstrassBailey66

/-- Absolute summability of the Weierstrass specialization of Bailey's ${}_6\psi_6$ series over
any complete normed field `𝕜`. -/
theorem summable_norm_weierstrass_bailey66 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x y q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxq : qPochhammerInf (x * q) q ≠ 0) (hyq : qPochhammerInf (y * q) q ≠ 0)
    (hqx : qPochhammerInf (q / x) q ≠ 0) (hqy : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun k : ℤ ↦
      ‖(1 - x * y * q ^ (2 * k)) / (1 - x * y) *
        (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
          (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k‖ := by
  have hconv : ‖q * (x * y) ^ 2 / (x * x * y * y)‖ < 1 := by
    rwa [show q * (x * y) ^ 2 / (x * x * y * y) = q by field_simp [hx0, hy0]]
  have hxyq : x * y * q / x = y * q := by field_simp [hx0]
  have hyxq : x * y * q / y = x * q := by field_simp [hy0]
  refine (summable_norm_baileyPsi66Term hq0 hq (mul_ne_zero hx0 hy0)
    hx0 hx0 hy0 hy0 hconv (hxyq ▸ hyq) (hxyq ▸ hyq) (hyxq ▸ hxq) (hyxq ▸ hxq)
    hqx hqx hqy hqy).congr fun k ↦ ?_
  congr 1; rw [baileyPsi66Term_def, hxyq, hyxq,
    show q * (x * y) ^ 2 / (x * x * y * y) = q by field_simp [hx0, hy0]]; ring

/-- Summability of the Weierstrass specialization of Bailey's ${}_6\psi_6$ series over any
complete normed field `𝕜`. -/
theorem summable_weierstrass_bailey66 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x y q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxq : qPochhammerInf (x * q) q ≠ 0) (hyq : qPochhammerInf (y * q) q ≠ 0)
    (hqx : qPochhammerInf (q / x) q ≠ 0) (hqy : qPochhammerInf (q / y) q ≠ 0) :
    Summable fun k : ℤ ↦
      (1 - x * y * q ^ (2 * k)) / (1 - x * y) *
        (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
          (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k :=
  (summable_norm_weierstrass_bailey66 hq0 hq hx0 hy0 hxq hyq hqx hqy).of_norm

/-- **Weierstrass specialization of Bailey's ${}_6\psi_6$ summation** (reduced form) over
$\mathbb{C}$: specializing $P = x y$, $Q = R = x$, and $S = T = y$ yields
\[
  \sum_{k \in \mathbb{Z}} \frac{1 - x y q^{2k}}{1 - x y}
    \frac{(x; q)_k^2 (y; q)_k^2}{(x q; q)_k^2 (y q; q)_k^2} q^k
  = \frac{(x y q; q)_\infty (y q / x; q)_\infty (x q / y; q)_\infty (q / (x y); q)_\infty
      (q; q)_\infty^4}
    {(y q; q)_\infty^2 (x q; q)_\infty^2 (q / x; q)_\infty^2 (q / y; q)_\infty^2}.
\] -/
theorem tsum_weierstrass_bailey66 {x y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy1 : x * y ≠ 1)
    (hxq : qPochhammerInf (x * q) q ≠ 0) (hyq : qPochhammerInf (y * q) q ≠ 0)
    (hqx : qPochhammerInf (q / x) q ≠ 0) (hqy : qPochhammerInf (q / y) q ≠ 0) :
    (∑' k : ℤ, (1 - x * y * q ^ (2 * k)) / (1 - x * y) *
      (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
        (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k) =
      qPochhammerInf (x * y * q) q * qPochhammerInf (y * q / x) q *
          qPochhammerInf (x * q / y) q * qPochhammerInf (q / (x * y)) q *
          qPochhammerInf q q ^ 4 /
        (qPochhammerInf (y * q) q ^ 2 * qPochhammerInf (x * q) q ^ 2 *
          qPochhammerInf (q / x) q ^ 2 * qPochhammerInf (q / y) q ^ 2) := by
  have hxyq : x * y * q / x = y * q := by field_simp [hx0]
  have hyxq : x * y * q / y = x * q := by field_simp [hy0]
  have hconv : ‖q * (x * y) ^ 2 / (x * x * y * y)‖ < 1 := by
    rwa [show q * (x * y) ^ 2 / (x * x * y * y) = q by field_simp [hx0, hy0]]
  have hb := tsum_bailey_psi66 hq0 hq (mul_ne_zero hx0 hy0) hxy1 hx0 hx0 hy0 hy0 hconv
    (hxyq ▸ hyq) (hxyq ▸ hyq) (hyxq ▸ hxq) (hyxq ▸ hxq) hqx hqx hqy hqy
  have hqinf : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [show (∑' k : ℤ, baileyPsi66Term (x * y) x x y y q k) =
      ∑' k : ℤ, (1 - x * y * q ^ (2 * k)) / (1 - x * y) *
        (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
          (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k from
    tsum_congr fun k ↦ by
      rw [baileyPsi66Term_def, hxyq, hyxq,
        show q * (x * y) ^ 2 / (x * x * y * y) = q by field_simp [hx0, hy0]]; ring] at hb
  rw [hb, hxyq, hyxq, show x * y * q / (x * x) = y * q / x by field_simp [hx0],
    show x * y * q / (x * y) = q by field_simp [hx0, hy0],
    show x * y * q / (y * y) = x * q / y by field_simp [hy0],
    show q * (x * y) ^ 2 / (x * x * y * y) = q by field_simp [hx0, hy0]]
  field_simp [hyq, hxq, hqx, hqy, hqinf]

/-- **Weierstrass specialization of Bailey's ${}_6\psi_6$ summation** in square-root form over
$\mathbb{C}$ when $u^2 = x y$ and $\pm u q^n \ne 1$ for all $n \in \mathbb{Z}$. -/
theorem tsum_weierstrass_bailey66_sq {x y u q : ℂ} (hu : u ^ 2 = x * y) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1)
    (hxq : qPochhammerInf (x * q) q ≠ 0) (hyq : qPochhammerInf (y * q) q ≠ 0)
    (hqx : qPochhammerInf (q / x) q ≠ 0) (hqy : qPochhammerInf (q / y) q ≠ 0) :
    (∑' k : ℤ, (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
          qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2) /
        (qPochhammerZ u q k * qPochhammerZ (-u) q k *
          qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) * q ^ k) =
      qPochhammerInf (x * y * q) q * qPochhammerInf (y * q / x) q *
          qPochhammerInf (x * q / y) q * qPochhammerInf (q / (x * y)) q *
          qPochhammerInf q q ^ 4 /
        (qPochhammerInf (y * q) q ^ 2 * qPochhammerInf (x * q) q ^ 2 *
          qPochhammerInf (q / x) q ^ 2 * qPochhammerInf (q / y) q ^ 2) := by
  have hxy1 : x * y ≠ 1 := fun h ↦ by
    have : (1 - u) * (1 - -u) = 0 := by
      rw [show (1 - u) * (1 - -u) = 1 - u ^ 2 by ring, hu, h, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hu_ne 0 (by simpa using (sub_eq_zero.mp h1).symm)
    · exact hnu_ne 0 (by simpa using (sub_eq_zero.mp h1).symm)
  rw [← tsum_weierstrass_bailey66 hq0 hq hx0 hy0 hxy1 hxq hyq hqx hqy]
  refine tsum_congr fun k ↦ ?_
  rw [← qPochhammerZ_wellPoised_sq hu hq0 hu_ne hnu_ne k]; ring

end WeierstrassBailey66

/-! ### Agarwal's bilateral difference identity -/

section AgarwalBilateralDiff

/-- Termwise algebraic identity for Agarwal's bilateral difference over any field `F`: for
$q \ne 0$, $x \ne 0$, $x y \ne 1$, and $x q^k, y q^k \ne 1$,
\[
  \frac{x q^k}{(1 - x q^k)^2} - \frac{y q^k}{(1 - y q^k)^2}
  = \frac{x (1 - y / x) (1 - x y)}{(1 - x)^2 (1 - y)^2}
    \frac{1 - x y q^{2k}}{1 - x y}
    \frac{(x; q)_k^2 (y; q)_k^2}{(x q; q)_k^2 (y q; q)_k^2} q^k.
\] -/
theorem agarwalBilateralDiffTerm_eq {F : Type*} [Field F] {x y q : F} (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hxy1 : x * y ≠ 1)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1) (k : ℤ) :
    x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2 =
      x * (1 - y / x) * (1 - x * y) / ((1 - x) ^ 2 * (1 - y) ^ 2) *
        ((1 - x * y * q ^ (2 * k)) / (1 - x * y) *
          (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
            (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k) := by
  have hx := qPochhammerZ_div_mul_self hq0 hx_ne k
  have hy := qPochhammerZ_div_mul_self hq0 hy_ne k
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hx_ne 0))
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy_ne 0))
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy1.symm
  have h1xk : 1 - x * q ^ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hx_ne k))
  have h1yk : 1 - y * q ^ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hy_ne k))
  have hsq_eq : qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
        (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) =
      (1 - x) ^ 2 * (1 - y) ^ 2 / ((1 - x * q ^ k) ^ 2 * (1 - y * q ^ k) ^ 2) := by
    rw [show qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
          (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) =
        (qPochhammerZ x q k / qPochhammerZ (x * q) q k) ^ 2 *
          (qPochhammerZ y q k / qPochhammerZ (y * q) q k) ^ 2 by ring,
      hx, hy, div_pow, div_pow, div_mul_div_comm]
  have hrhs : x * (1 - y / x) * (1 - x * y) / ((1 - x) ^ 2 * (1 - y) ^ 2) *
        ((1 - x * y * (q ^ k * q ^ k)) / (1 - x * y) *
          ((1 - x) ^ 2 * (1 - y) ^ 2 / ((1 - x * q ^ k) ^ 2 * (1 - y * q ^ k) ^ 2)) * q ^ k) =
      (x - y) * (1 - x * y * (q ^ k * q ^ k)) * q ^ k /
        ((1 - x * q ^ k) ^ 2 * (1 - y * q ^ k) ^ 2) := by
    have hxy_sub : x * (1 - y / x) = x - y := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hx0]
    calc _ = x * (1 - y / x) * ((1 - x * y) * (1 - x * y)⁻¹) *
          (((1 - x) ^ 2 * (1 - y) ^ 2) * ((1 - x) ^ 2 * (1 - y) ^ 2)⁻¹) *
          ((1 - x * y * (q ^ k * q ^ k)) * q ^ k /
            ((1 - x * q ^ k) ^ 2 * (1 - y * q ^ k) ^ 2)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by
          rw [hxy_sub, mul_inv_cancel₀ h1xy,
            mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 h1x) (pow_ne_zero 2 h1y)),
            mul_one, mul_one]; ring
  rw [hsq_eq, two_mul, zpow_add₀ hq0, div_sub_div _ _ (pow_ne_zero 2 h1xk) (pow_ne_zero 2 h1yk),
    hrhs]
  congr 1; ring

private lemma div_one_sub_sq_eq_inv {F : Type*} [Field F] {w : F} (hw0 : w ≠ 0)
    (hw1 : 1 - w ≠ 0) : w / (1 - w) ^ 2 = w⁻¹ / (1 - w⁻¹) ^ 2 := by
  have h1winv : 1 - w⁻¹ ≠ 0 := fun h ↦ hw1 (by
    have h' := congrArg (w * ·) h
    rw [mul_zero, mul_sub, mul_one, mul_inv_cancel₀ hw0] at h'
    linear_combination -h')
  have hsq : (1 - w⁻¹) ^ 2 = (1 - w) ^ 2 * (w ^ 2)⁻¹ := by
    have h1 : 1 - w⁻¹ = (w - 1) * w⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ hw0]
    rw [h1, mul_pow, inv_pow, show (w - 1) ^ 2 = (1 - w) ^ 2 by ring]
  rw [div_eq_div_iff (pow_ne_zero 2 hw1) (pow_ne_zero 2 h1winv), hsq]
  trans (w * w⁻¹) * (w⁻¹ * (1 - w) ^ 2)
  · rw [sq w, mul_inv]; ring
  · rw [mul_inv_cancel₀ hw0, one_mul]

private lemma summable_norm_pow_div_one_sub_sq {𝕜 : Type*} [NormedField 𝕜]
    {a q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (ha_ne : ∀ k : ℤ, a * q ^ k ≠ 1) :
    Summable fun k : ℤ ↦ ‖a * q ^ k / (1 - a * q ^ k) ^ 2‖ := by
  have hnat : ∀ (b : 𝕜), (∀ m : ℕ, b * q ^ m ≠ 1) →
      Summable fun m : ℕ ↦ ‖b * q ^ m / (1 - b * q ^ m) ^ 2‖ := fun b _ ↦ by
    have hlim : Filter.Tendsto (fun m : ℕ ↦ b * q ^ m) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := b)).mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.norm.eventually
      (Iio_mem_nhds (by norm_num : ‖(0 : 𝕜)‖ < 1 / 2)))
    rw [← summable_nat_add_iff M]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
        (add_right_injective M)).mul_left (4 * ‖b‖))
    have hbm : ‖b * q ^ (m + M)‖ < 1 / 2 := hM (m + M) (Nat.le_add_left M m)
    have h1b : 1 / 2 ≤ ‖1 - b * q ^ (m + M)‖ := by
      have htri := norm_sub_norm_le (1 : 𝕜) (b * q ^ (m + M))
      rw [norm_one] at htri; linarith
    have hsq : 1 / 4 ≤ ‖(1 - b * q ^ (m + M)) ^ 2‖ := by rw [norm_pow]; nlinarith
    rw [norm_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖(1 - b * q ^ (m + M)) ^ 2‖),
      norm_mul, norm_pow, Function.comp_apply, add_comm M m]
    calc ‖b‖ * ‖q‖ ^ (m + M) = (4 * ‖b‖ * ‖q‖ ^ (m + M)) * (1 / 4) := by ring
      _ ≤ (4 * ‖b‖ * ‖q‖ ^ (m + M)) * ‖(1 - b * q ^ (m + M)) ^ 2‖ := by gcongr
  refine Summable.of_nat_of_neg_add_one
    ((hnat a fun m ↦ by simpa [zpow_natCast] using ha_ne (m : ℤ)).congr fun m ↦ by
      simp [zpow_natCast]) ?_
  have hneg : ∀ m : ℕ, a * q ^ (-((m : ℤ) + 1)) / (1 - a * q ^ (-((m : ℤ) + 1))) ^ 2 =
      (a⁻¹ * q) * q ^ m / (1 - (a⁻¹ * q) * q ^ m) ^ 2 := fun m ↦ by
    have hwinv : (a * q ^ (-((m : ℤ) + 1)))⁻¹ = (a⁻¹ * q) * q ^ m := by
      rw [mul_inv, ← zpow_neg, show -(-((m : ℤ) + 1)) = ((m + 1 : ℕ) : ℤ) by omega,
        zpow_natCast, pow_succ']; ring
    rw [div_one_sub_sq_eq_inv (mul_ne_zero ha0 (zpow_ne_zero _ hq0))
      (sub_ne_zero.mpr (Ne.symm (ha_ne _))), hwinv]
  simp only [hneg]
  exact hnat (a⁻¹ * q) fun m h ↦ ha_ne (-((m : ℤ) + 1)) (by
    have hw1 : (a⁻¹ * q) * q ^ m = (a * q ^ (-((m : ℤ) + 1)))⁻¹ := by
      rw [mul_inv, ← zpow_neg, show -(-((m : ℤ) + 1)) = ((m + 1 : ℕ) : ℤ) by omega,
        zpow_natCast, pow_succ']; ring
    rw [hw1, inv_eq_one] at h; exact h)

/-- Absolute summability of Agarwal's bilateral difference series over any normed field `𝕜`. -/
theorem summable_norm_agarwal_bilateral_diff {𝕜 : Type*} [NormedField 𝕜]
    {x y q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1) :
    Summable fun k : ℤ ↦ ‖x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
    ((summable_norm_pow_div_one_sub_sq hq0 hq hx0 hx_ne).add
      (summable_norm_pow_div_one_sub_sq hq0 hq hy0 hy_ne))

/-- Summability of Agarwal's bilateral difference series over any complete normed field `𝕜`. -/
theorem summable_agarwal_bilateral_diff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {x y q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1) :
    Summable fun k : ℤ ↦ x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2 :=
  (summable_norm_agarwal_bilateral_diff hq0 hq hx0 hy0 hx_ne hy_ne).of_norm

/-- **Agarwal's bilateral difference reduction** (reduced form) over any normed field `𝕜`.
This holds unconditionally for `tsum` via termwise equality (`agarwalBilateralDiffTerm_eq`);
in particular, when `[CompleteSpace 𝕜]`, `‖q‖ < 1`, and `y ≠ 0`, both series are summable by
`summable_agarwal_bilateral_diff` and `summable_weierstrass_bailey66`. -/
theorem tsum_agarwal_bilateral_diff {𝕜 : Type*} [NormedField 𝕜]
    {x y q : 𝕜} (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hxy1 : x * y ≠ 1)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1) :
    (∑' k : ℤ, (x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2)) =
      x * (1 - y / x) * (1 - x * y) / ((1 - x) ^ 2 * (1 - y) ^ 2) *
        ∑' k : ℤ, (1 - x * y * q ^ (2 * k)) / (1 - x * y) *
          (qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2 /
            (qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2)) * q ^ k := by
  rw [tsum_congr (agarwalBilateralDiffTerm_eq hq0 hx0 hxy1 hx_ne hy_ne), tsum_mul_left]

/-- **Agarwal's bilateral difference reduction** in square-root form over any normed field `𝕜`.
This holds unconditionally for `tsum` by termwise equality; in the convergent regime
(`[CompleteSpace 𝕜]`, `‖q‖ < 1`, `y ≠ 0`), both series are summable. -/
theorem tsum_agarwal_bilateral_diff_sq {𝕜 : Type*} [NormedField 𝕜]
    {x y u q : 𝕜} (hu : u ^ 2 = x * y) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1) (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1)
    (hu_ne : ∀ n : ℤ, u * q ^ n ≠ 1) (hnu_ne : ∀ n : ℤ, -u * q ^ n ≠ 1) :
    (∑' k : ℤ, (x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2)) =
      x * (1 - y / x) * (1 - x * y) / ((1 - x) ^ 2 * (1 - y) ^ 2) *
        ∑' k : ℤ, (qPochhammerZ (q * u) q k * qPochhammerZ (-q * u) q k *
            qPochhammerZ x q k ^ 2 * qPochhammerZ y q k ^ 2) /
          (qPochhammerZ u q k * qPochhammerZ (-u) q k *
            qPochhammerZ (x * q) q k ^ 2 * qPochhammerZ (y * q) q k ^ 2) * q ^ k := by
  have hxy1 : x * y ≠ 1 := fun h ↦ by
    have : (1 - u) * (1 - -u) = 0 := by
      rw [show (1 - u) * (1 - -u) = 1 - u ^ 2 by ring, hu, h, sub_self]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hu_ne 0 (by simpa using (sub_eq_zero.mp h1).symm)
    · exact hnu_ne 0 (by simpa using (sub_eq_zero.mp h1).symm)
  rw [tsum_agarwal_bilateral_diff hq0 hx0 hxy1 hx_ne hy_ne]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [← qPochhammerZ_wellPoised_sq hu hq0 hu_ne hnu_ne k]; ring

/-- **Product evaluation of Agarwal's bilateral difference series** over $\mathbb{C}$, combining
`QCalculus.tsum_agarwal_bilateral_diff` and `QCalculus.tsum_weierstrass_bailey66`:
\[
  \sum_{k \in \mathbb{Z}} \left(\frac{x q^k}{(1 - x q^k)^2} - \frac{y q^k}{(1 - y q^k)^2}\right)
  = \frac{x (1 - y / x) (x y; q)_\infty (q / (x y); q)_\infty (y q / x; q)_\infty
      (x q / y; q)_\infty (q; q)_\infty^4}
    {(x; q)_\infty^2 (q / x; q)_\infty^2 (y; q)_\infty^2 (q / y; q)_\infty^2}.
\] -/
theorem tsum_agarwal_bilateral_diff_eq_prod {x y q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx_ne : ∀ n : ℤ, x * q ^ n ≠ 1)
    (hy_ne : ∀ n : ℤ, y * q ^ n ≠ 1) :
    (∑' k : ℤ, (x * q ^ k / (1 - x * q ^ k) ^ 2 - y * q ^ k / (1 - y * q ^ k) ^ 2)) =
      x * (1 - y / x) *
        (qPochhammerInf (x * y) q * qPochhammerInf (q / (x * y)) q *
          qPochhammerInf (y * q / x) q * qPochhammerInf (x * q / y) q *
          qPochhammerInf q q ^ 4) /
        (qPochhammerInf x q ^ 2 * qPochhammerInf (q / x) q ^ 2 *
          qPochhammerInf y q ^ 2 * qPochhammerInf (q / y) q ^ 2) := by
  by_cases hxy1 : x * y = 1
  · have hy_eq : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy1
    have hsum1 := (summable_norm_pow_div_one_sub_sq hq0 hq hx0 hx_ne).of_norm
    have hsum2 := (summable_norm_pow_div_one_sub_sq hq0 hq hy0 hy_ne).of_norm
    have hflip : ∀ k : ℤ, y * q ^ k / (1 - y * q ^ k) ^ 2 =
        x * q ^ (-k) / (1 - x * q ^ (-k)) ^ 2 := fun k ↦ by
      have hwinv : (y * q ^ k)⁻¹ = x * q ^ (-k) := by rw [hy_eq, mul_inv, inv_inv, zpow_neg]
      rw [div_one_sub_sq_eq_inv (mul_ne_zero hy0 (zpow_ne_zero k hq0))
        (sub_ne_zero.mpr (Ne.symm (hy_ne k))), hwinv]
    have hneg_tsum : (∑' k : ℤ, x * q ^ (-k) / (1 - x * q ^ (-k)) ^ 2) =
        ∑' k : ℤ, x * q ^ k / (1 - x * q ^ k) ^ 2 :=
      (Equiv.neg ℤ).tsum_eq (fun k ↦ x * q ^ k / (1 - x * q ^ k) ^ 2)
    have hzero : (∑' k : ℤ, (x * q ^ k / (1 - x * q ^ k) ^ 2 -
        y * q ^ k / (1 - y * q ^ k) ^ 2)) = 0 := by
      rw [hsum1.tsum_sub hsum2, tsum_congr hflip, hneg_tsum, sub_self]
    have hinf1 : qPochhammerInf 1 q = 0 := by
      rw [qPochhammerInf_eq_mul_shift hq 1, sub_self, zero_mul]
    rw [hzero, hxy1, hinf1]; simp
  · have hmul_ne : ∀ {a : ℂ}, (∀ n : ℤ, a * q ^ n ≠ 1) → qPochhammerInf (a * q) q ≠ 0 :=
      fun {a} ha ↦ qPochhammerInf_ne_zero hq fun k ↦ by
        rw [mul_assoc, ← pow_succ', ← zpow_natCast]; exact ha (k + 1 : ℕ)
    have hdiv_ne : ∀ {a : ℂ}, a ≠ 0 → (∀ n : ℤ, a * q ^ n ≠ 1) → qPochhammerInf (q / a) q ≠ 0 :=
      fun {a} ha0 ha ↦ qPochhammerInf_ne_zero hq fun k hk ↦ ha (-((k + 1 : ℕ) : ℤ)) (by
        have h1 : q * q ^ k = a := by
          have := congrArg (a * ·) hk
          rwa [mul_one, ← mul_assoc, mul_div_cancel₀ _ ha0] at this
        rw [zpow_neg, zpow_natCast, pow_succ' q k, h1, mul_inv_cancel₀ ha0])
    have hxq := hmul_ne hx_ne; have hyq := hmul_ne hy_ne
    have hqx := hdiv_ne hx0 hx_ne; have hqy := hdiv_ne hy0 hy_ne
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hx_ne 0))
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hy_ne 0))
    rw [tsum_agarwal_bilateral_diff hq0 hx0 hxy1 hx_ne hy_ne,
      tsum_weierstrass_bailey66 hq0 hq hx0 hy0 hxy1 hxq hyq hqx hqy,
      qPochhammerInf_eq_mul_shift hq x, qPochhammerInf_eq_mul_shift hq y,
      qPochhammerInf_eq_mul_shift hq (x * y)]
    field_simp [h1x, h1y, hxq, hyq, hqx, hqy]

end AgarwalBilateralDiff

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete nonzero evaluation witness for Agarwal's bilateral difference product identity over
$\mathbb{C}$ at $x = 1 / 2$, $y = 1 / 3$, and $q = 1 / 4$. -/
theorem tsum_agarwal_bilateral_diff_witness :
    (∑' k : ℤ, ((1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2 -
        (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2)) =
      (1 / 6 : ℂ) * qPochhammerInf (1 / 6 : ℂ) (1 / 4) * qPochhammerInf (3 / 2 : ℂ) (1 / 4) *
          qPochhammerInf (1 / 6 : ℂ) (1 / 4) * qPochhammerInf (3 / 8 : ℂ) (1 / 4) *
          qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 4 /
        (qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 *
          qPochhammerInf (1 / 3 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (3 / 4 : ℂ) (1 / 4) ^ 2) ∧
      (∑' k : ℤ, ((1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2 -
        (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2)) ≠ 0 := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hpow_ne : ∀ (a : ℝ), a = 1 / 2 ∨ a = 1 / 3 →
      ∀ n : ℤ, ((a : ℂ) * (1 / 4 : ℂ) ^ n) ≠ 1 := by
    intro a ha n h
    have ha_le : a ≤ 1 / 2 := by rcases ha with rfl | rfl <;> norm_num
    have ha_ge : 1 / 3 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    have hre1 : a * (1 / 4 : ℝ) ^ n = 1 := Complex.ofReal_injective (by push_cast; exact h)
    rcases le_or_gt 0 n with hn | hn
    · have hpow : (1 / 4 : ℝ) ^ n ≤ 1 := by
        rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    · have hpow : 4 ≤ (1 / 4 : ℝ) ^ n := by
        rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast,
          one_div, inv_pow, inv_inv]
        exact (by norm_num : (4 : ℝ) ≤ 4 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith
  have hx_ne := hpow_ne (1 / 2) (Or.inl rfl)
  have hy_ne := hpow_ne (1 / 3) (Or.inr rfl)
  have h1 := tsum_agarwal_bilateral_diff_eq_prod (x := (1 / 2 : ℂ)) (y := (1 / 3 : ℂ))
    (q := (1 / 4 : ℂ)) (by norm_num) hq (by norm_num) (by norm_num) (by simpa using hx_ne)
    (by simpa using hy_ne)
  norm_num at h1
  have h32 : qPochhammerInf (3 / 2 : ℂ) (1 / 4) ≠ 0 := by
    rw [qPochhammerInf_eq_mul_shift hq (3 / 2 : ℂ)]
    exact mul_ne_zero (by norm_num)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num : ‖(3 / 2 : ℂ) * (1 / 4)‖ < 1))
  have hne : ∀ z : ℂ, ‖z‖ < 1 → qPochhammerInf z (1 / 4) ≠ 0 :=
    fun _ hz ↦ qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hrhs : (1 / 6 : ℂ) * qPochhammerInf (1 / 6 : ℂ) (1 / 4) *
        qPochhammerInf (3 / 2 : ℂ) (1 / 4) * qPochhammerInf (1 / 6 : ℂ) (1 / 4) *
        qPochhammerInf (3 / 8 : ℂ) (1 / 4) * qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 4 /
      (qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 *
        qPochhammerInf (1 / 3 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (3 / 4 : ℂ) (1 / 4) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (hne _ (by norm_num))) h32) (hne _ (by norm_num))) (hne _ (by norm_num)))
      (pow_ne_zero 4 (hne _ (by norm_num))))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hne _ (by norm_num)))
        (pow_ne_zero 2 (hne _ (by norm_num)))) (pow_ne_zero 2 (hne _ (by norm_num))))
        (pow_ne_zero 2 (hne _ (by norm_num))))
  have heq : (∑' k : ℤ, ((1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2 -
      (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k / (1 - (1 / 3 : ℂ) * (1 / 4 : ℂ) ^ k) ^ 2)) =
      (1 / 6 : ℂ) * qPochhammerInf (1 / 6 : ℂ) (1 / 4) * qPochhammerInf (3 / 2 : ℂ) (1 / 4) *
          qPochhammerInf (1 / 6 : ℂ) (1 / 4) * qPochhammerInf (3 / 8 : ℂ) (1 / 4) *
          qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 4 /
        (qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (1 / 2 : ℂ) (1 / 4) ^ 2 *
          qPochhammerInf (1 / 3 : ℂ) (1 / 4) ^ 2 * qPochhammerInf (3 / 4 : ℂ) (1 / 4) ^ 2) := by
    rw [h1]; ring
  exact ⟨heq, heq ▸ hrhs⟩

/-- Sharpness of the boundary condition $\lVert q \rVert < 1$: at $x = 2$, $y = 3$, and $q = 1$
over $\mathbb{C}$, the bilateral difference series fails to be summable because every summand
equals $5 / 4 \ne 0$. -/
theorem not_summable_agarwal_bilateral_diff_at_boundary :
    ¬ Summable fun k : ℤ ↦
      (2 : ℂ) * (1 : ℂ) ^ k / (1 - (2 : ℂ) * (1 : ℂ) ^ k) ^ 2 -
        (3 : ℂ) * (1 : ℂ) ^ k / (1 - (3 : ℂ) * (1 : ℂ) ^ k) ^ 2 := by
  intro hs
  have hzero := (hs.comp_injective Int.ofNat_injective).tendsto_atTop_zero
  have hconst : ((fun k : ℤ ↦
      (2 : ℂ) * (1 : ℂ) ^ k / (1 - (2 : ℂ) * (1 : ℂ) ^ k) ^ 2 -
        (3 : ℂ) * (1 : ℂ) ^ k / (1 - (3 : ℂ) * (1 : ℂ) ^ k) ^ 2) ∘ Int.ofNat) =
      fun _ : ℕ ↦ (5 / 4 : ℂ) := by
    ext m; simp; norm_num
  rw [hconst] at hzero
  exact (by norm_num : (5 / 4 : ℂ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hzero)

end Witnesses

end QCalculus
