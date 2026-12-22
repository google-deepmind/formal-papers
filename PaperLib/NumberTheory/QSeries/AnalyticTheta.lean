module

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.LaurentDissection
public import TauCeti.Analysis.Complex.Laurent.Expansion

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Analytic Theta Brackets, Quintuple Product, Liu--Yang Identity, and Laurent Evaluation Bridge

This module develops the analytic counterpart to
`PaperLib.NumberTheory.QSeries.LaurentDissection` over normed fields `𝕜` and the
formal-to-analytic evaluation bridge from integer Laurent series `ℤ⸨X⸩` to convergent Laurent
series on complete normed fields and on the punctured open unit disk in `ℂ`:

1. **Analytic bilateral theta brackets and quintuple products** (`QSeries`):
   `QSeries.thetaBracket` and `QSeries.quintupleProd` via `TauCeti.qPochhammerInf`, bridges to
   `TauCeti.qTheta` and `QCalculus.quintupleProduct`, bilateral series expansions via Jacobi's
   triple product and Watson's quintuple product, reflection/inversion/shift/vanishing identities,
   and the analytic Liu--Yang two-square identity for $p = m^2 + n^2$ with $\gcd(m, n) = 1$.
2. **Formal-to-analytic Laurent evaluation bridge** (`QSeries.HasAbsLaurentSum`):
   algebraic closure under addition, subtraction, finite sums, Cauchy products, powers, expansion,
   and $d$-dissection components, evaluation bridges for `LaurentSeries.thetaBracket`,
   `LaurentSeries.quintupleSeries`, and `Nat.Partition.partitionSeries`, and uniqueness of formal
   integer Laurent series from complex analytic values on $0 < \lVert q \rVert < 1$ via
   `TauCeti.HasLaurentSeriesOnAnnulus`.

## Main declarations

* Analytic theta brackets and quintuple products (`QSeries`): `QSeries.thetaBracket`,
  `QSeries.thetaBracket_def`, `QSeries.thetaBracket_one`, `QSeries.thetaBracket_div`,
  `QSeries.quintupleProd`, `QSeries.quintupleProd_def`, `QSeries.quintupleProd_eq_QCalculus`,
  `QSeries.thetaBracket_eq_qPochhammerInf_mul_qTheta`, `QSeries.hasSum_thetaBracket`,
  `QSeries.tsum_thetaBracket`, `QSeries.thetaBracket_mul_base`, `QSeries.thetaBracket_inv`,
  `QSeries.thetaBracket_zpow_shift`, `QSeries.thetaBracket_zpow_eq_zero`,
  `QSeries.quintupleProd_eq_thetaBracket_sub`, `QSeries.hasSum_quintupleProd`,
  `QSeries.quintupleProd_zpow_shift`, `QSeries.quintupleProd_zpow_eq_zero`.
* Analytic Liu--Yang two-square identities (`QSeries`): `QSeries.thetaBracket_liuYang`,
  `QSeries.thetaBracket_liuYang_zpow`.
* Formal-to-analytic Laurent bridge and complex uniqueness (`QSeries`):
  `QSeries.HasAbsLaurentSum`, `QSeries.hasAbsLaurentSum_def`, `QSeries.hasAbsLaurentSum_zero`,
  `QSeries.hasAbsLaurentSum_one`, `QSeries.hasAbsLaurentSum_single`,
  `QSeries.hasAbsLaurentSum_add`, `QSeries.hasAbsLaurentSum_neg`, `QSeries.hasAbsLaurentSum_sub`,
  `QSeries.hasAbsLaurentSum_sum`, `QSeries.hasAbsLaurentSum_mul`, `QSeries.hasAbsLaurentSum_pow`,
  `QSeries.hasAbsLaurentSum_thetaBracket`, `QSeries.hasAbsLaurentSum_quintupleSeries`,
  `QSeries.hasAbsLaurentSum_expand`, `QSeries.hasAbsLaurentSum_dissectComponent`,
  `QSeries.hasAbsLaurentSum_partitionSeries`,
  `QSeries.hasLaurentSeriesOnAnnulus_of_hasAbsLaurentSum`,
  `QSeries.eq_of_hasAbsLaurentSum_complex`.
* Concrete non-vacuity witnesses (`QSeries`): `QSeries.thetaBracket_witness`,
  `QSeries.quintupleSeries_witness`.

## References

* Taylor Daniels, Timothy Huber, James McLaughlin, Dongxi Ye, *The $p$-Dissection of a Product
  of Quintuple Products*, arXiv:2603.04666 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LaurentSeries PowerSeries

namespace QSeries

/-! ### Part 1: Analytic Theta Bracket and Quintuple Product -/

section AnalyticThetaDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The analytic bilateral theta bracket
$\langle z; q \rangle_\infty = (z; q)_\infty (q / z; q)_\infty (q; q)_\infty$ over a normed
field `𝕜`. -/
noncomputable def thetaBracket (z q : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q * TauCeti.qPochhammerInf q q

/-- Definitional unfolding of `QSeries.thetaBracket`. -/
theorem thetaBracket_def (z q : 𝕜) :
    thetaBracket z q =
      TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q *
        TauCeti.qPochhammerInf q q :=
  rfl

/-- Vanishing of `QSeries.thetaBracket` at `z = 1`. -/
@[simp, grind =]
theorem thetaBracket_one (q : 𝕜) : thetaBracket 1 q = 0 := by
  simp [thetaBracket_def]

/-- Reflection symmetry for `QSeries.thetaBracket`: for `q ≠ 0`,
$\langle q / z; q \rangle_\infty = \langle z; q \rangle_\infty$. -/
theorem thetaBracket_div {z q : 𝕜} (hq0 : q ≠ 0) :
    thetaBracket (q / z) q = thetaBracket z q := by
  rw [thetaBracket_def, thetaBracket_def, div_div_cancel₀ hq0]
  ring

/-- The analytic quintuple product
$Q(z, q) = \langle z; q \rangle_\infty (q z^2; q^2)_\infty (q / z^2; q^2)_\infty$ over a normed
field `𝕜`. -/
noncomputable def quintupleProd (z q : 𝕜) : 𝕜 :=
  thetaBracket z q * TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
    TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2)

/-- Definitional unfolding of `QSeries.quintupleProd`. -/
theorem quintupleProd_def (z q : 𝕜) :
    quintupleProd z q =
      thetaBracket z q * TauCeti.qPochhammerInf (q * z ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2) :=
  rfl

/-- Bridge to `QCalculus.quintupleProduct`:
`QSeries.quintupleProd z q = QCalculus.quintupleProduct (-z) q`. -/
theorem quintupleProd_eq_QCalculus (z q : 𝕜) :
    quintupleProd z q = QCalculus.quintupleProduct (-z) q := by
  rw [quintupleProd_def, thetaBracket_def, QCalculus.quintupleProduct_def]
  simp only [neg_neg, neg_sq, neg_div_neg_eq]
  ring

end AnalyticThetaDefs

section AnalyticThetaComplete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_pnat {q : 𝕜} (hq : ‖q‖ < 1) (y : ℕ+) : ‖q ^ (y : ℕ)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq y.ne_zero

/-- Relation to `TauCeti.qTheta`: for `‖q‖ < 1`,
$\langle z; q \rangle_\infty = (q; q)_\infty \theta_q(z)$. -/
theorem thetaBracket_eq_qPochhammerInf_mul_qTheta {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    thetaBracket z q = TauCeti.qPochhammerInf q q * TauCeti.qTheta q z := by
  rw [thetaBracket_def, TauCeti.qTheta_eq_qPochhammerInf_mul hq z, div_eq_mul_inv]; ring

/-- Analytic Jacobi triple product (`HasSum` form) for `QSeries.thetaBracket`: for `‖q‖ < 1` and
`z ≠ 0`, $\sum_{k \in \mathbb{Z}} (-z)^k q^{k(k - 1)/2} = \langle z; q \rangle_\infty$. -/
theorem hasSum_thetaBracket {z q : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun k : ℤ ↦ (-z) ^ k * q ^ (k * (k - 1) / 2)) (thetaBracket z q) := by
  have h := QCalculus.hasSum_jacobi_triple_product hq hz
  have hrhs : TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
      TauCeti.qPochhammerInf (q / z) q = thetaBracket z q := by
    rw [thetaBracket_def]; ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_zpow]; ring

/-- Analytic Jacobi triple product (`tsum` form) for `QSeries.thetaBracket`. -/
theorem tsum_thetaBracket {z q : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2)) = thetaBracket z q :=
  (hasSum_thetaBracket hq hz).tsum_eq

/-- Base-shift law for `QSeries.thetaBracket`: for `‖q‖ < 1`, `q ≠ 0`, and `z ≠ 0`,
$\langle q z; q \rangle_\infty = -z^{-1} \langle z; q \rangle_\infty$. -/
theorem thetaBracket_mul_base {z q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    thetaBracket (q * z) q = -z⁻¹ * thetaBracket z q := by
  rw [thetaBracket_eq_qPochhammerInf_mul_qTheta hq, thetaBracket_eq_qPochhammerInf_mul_qTheta hq,
    TauCeti.qTheta_mul_left hq hq0 hz]; ring

/-- Inversion symmetry for `QSeries.thetaBracket`: for `‖q‖ < 1`, `q ≠ 0`, and `z ≠ 0`,
$\langle z^{-1}; q \rangle_\infty = -z^{-1} \langle z; q \rangle_\infty$. -/
theorem thetaBracket_inv {z q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    thetaBracket z⁻¹ q = -z⁻¹ * thetaBracket z q := by
  rw [← thetaBracket_div hq0, div_inv_eq_mul, thetaBracket_mul_base hq hq0 hz]

/-- Analytic shift law for `QSeries.thetaBracket`: for `‖q‖ < 1`, `q ≠ 0`, `u ≠ 0`, `x t : ℤ`,
and `y : ℕ+`,
$\langle u q^{x + t y}; q^y \rangle_\infty =
(-u)^{-t} q^{-(t x + y t(t - 1)/2)} \langle u q^x; q^y \rangle_\infty$. -/
theorem thetaBracket_zpow_shift {u q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0)
    (x : ℤ) (y : ℕ+) (t : ℤ) :
    thetaBracket (u * q ^ (x + t * (y : ℤ))) (q ^ (y : ℕ)) =
      (-u) ^ (-t) * q ^ (-(t * x + (y : ℤ) * (t * (t - 1) / 2))) *
        thetaBracket (u * q ^ x) (q ^ (y : ℕ)) := by
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq y
  have hz1 : u * q ^ (x + t * (y : ℤ)) ≠ 0 := mul_ne_zero hu (zpow_ne_zero _ hq0)
  have hz2 : u * q ^ x ≠ 0 := mul_ne_zero hu (zpow_ne_zero _ hq0)
  rw [← tsum_thetaBracket hqy hz1, ← tsum_thetaBracket hqy hz2, ← tsum_mul_left]
  nth_rw 2 [← (Equiv.addRight t).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Equiv.coe_addRight]
  have htri : (k + t) * (k + t - 1) / 2 = k * (k - 1) / 2 + t * (t - 1) / 2 + k * t := by
    have h1 := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
    have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self (k + t)).two_dvd
    have h3 := Int.mul_ediv_cancel' (Int.even_mul_pred_self t).two_dvd
    linarith
  have hneg_u : -u ≠ 0 := neg_ne_zero.mpr hu
  have hleft : (-(u * q ^ (x + t * (y : ℤ)))) ^ k * (q ^ (y : ℕ)) ^ (k * (k - 1) / 2) =
      (-u) ^ k * q ^ (k * (x + t * (y : ℤ)) + (y : ℤ) * (k * (k - 1) / 2)) := by
    rw [← neg_mul, mul_zpow, ← zpow_mul, ← zpow_natCast q (y : ℕ), ← zpow_mul, mul_assoc,
      ← zpow_add₀ hq0]
    congr 2; ring
  have hright : (-u) ^ (-t) * q ^ (-(t * x + (y : ℤ) * (t * (t - 1) / 2))) *
      ((-(u * q ^ x)) ^ (k + t) * (q ^ (y : ℕ)) ^ ((k + t) * (k + t - 1) / 2)) =
      (-u) ^ k * q ^ (-(t * x + (y : ℤ) * (t * (t - 1) / 2)) +
        ((k + t) * x + (y : ℤ) * ((k + t) * (k + t - 1) / 2))) := by
    rw [← neg_mul, mul_zpow, ← zpow_mul, ← zpow_natCast q (y : ℕ), ← zpow_mul,
      show (-u) ^ (-t) * q ^ (-(t * x + (y : ℤ) * (t * (t - 1) / 2))) *
          ((-u) ^ (k + t) * q ^ (x * (k + t)) * q ^ ((y : ℤ) * ((k + t) * (k + t - 1) / 2))) =
        ((-u) ^ (-t) * (-u) ^ (k + t)) *
          (q ^ (-(t * x + (y : ℤ) * (t * (t - 1) / 2))) *
            (q ^ (x * (k + t)) * q ^ ((y : ℤ) * ((k + t) * (k + t - 1) / 2)))) by ring,
      ← zpow_add₀ hneg_u, show -t + (k + t) = k by ring, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 2; ring
  rw [hleft, hright, htri]
  congr 2; ring

/-- Analytic vanishing of `QSeries.thetaBracket`: if `(y : ℤ) ∣ x`, then
$\langle q^x; q^y \rangle_\infty = 0$. -/
theorem thetaBracket_zpow_eq_zero {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {x : ℤ} {y : ℕ+}
    (hdiv : (y : ℤ) ∣ x) : thetaBracket (q ^ x) (q ^ (y : ℕ)) = 0 := by
  obtain ⟨t, rfl⟩ := hdiv
  have h := thetaBracket_zpow_shift hq hq0 (one_ne_zero : (1 : 𝕜) ≠ 0) 0 y t
  rw [zero_add, zpow_zero, mul_one, one_mul, thetaBracket_one, mul_zero] at h
  rwa [mul_comm] at h

/-- Analytic quintuple product trisection: for `‖q‖ < 1`, `q ≠ 0`, `z ≠ 0`,
$Q(z, q) = \langle -q z^3; q^3 \rangle_\infty - z \langle -q^2 z^3; q^3 \rangle_\infty$. -/
theorem quintupleProd_eq_thetaBracket_sub {z q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    quintupleProd z q =
      thetaBracket (-q * z ^ 3) (q ^ 3) - z * thetaBracket (-q ^ 2 * z ^ 3) (q ^ 3) := by
  rw [quintupleProd_eq_QCalculus,
    QCalculus.quintupleProduct_eq_jacobi_trisection hq hq0 (neg_ne_zero.mpr hz)]
  rw [thetaBracket_def, thetaBracket_def]
  have h1 : q ^ 3 / (-q * z ^ 3) = -(q ^ 2 / z ^ 3) := by field_simp [hq0, hz]
  have h2 : q ^ 3 / (-q ^ 2 * z ^ 3) = -(q / z ^ 3) := by field_simp [hq0, hz]
  have h3 : q * (-z) ^ 3 = -q * z ^ 3 := by ring
  have h4 : q ^ 2 / (-z) ^ 3 = -(q ^ 2 / z ^ 3) := by field_simp [hz]
  have h5 : q ^ 2 * (-z) ^ 3 = -q ^ 2 * z ^ 3 := by ring
  have h6 : q / (-z) ^ 3 = -(q / z ^ 3) := by field_simp [hz]
  rw [h1, h2, h3, h4, h5, h6]; ring

/-- Analytic bilateral series expansion for `QSeries.quintupleProd`: for `‖q‖ < 1` and `z ≠ 0`,
$\sum_{k \in \mathbb{Z}} q^{k(3 k - 1)/2} z^{3 k} (1 - z q^k) = Q(z, q)$. -/
theorem hasSum_quintupleProd {z q : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun k : ℤ ↦ q ^ (k * (3 * k - 1) / 2) * z ^ (3 * k) * (1 - z * q ^ k))
      (quintupleProd z q) := by
  have h1 := (QCalculus.summable_norm_quintuple_product_left hq (neg_ne_zero.mpr hz)).of_norm
  have h2 := (QCalculus.summable_norm_quintuple_product_right hq (neg_ne_zero.mpr hz)).of_norm
  have hsum : HasSum (fun k : ℤ ↦
      ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * (-z) ^ (3 * k)) +
      ((-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * (-z) ^ (3 * k + 1)))
      (QCalculus.quintupleProduct (-z) q) := by
    rw [← QCalculus.tsum_quintuple_product_add hq (neg_ne_zero.mpr hz)]
    exact h1.hasSum.add h2.hasSum
  rw [← quintupleProd_eq_QCalculus] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hneg3 : (-z) ^ (3 * k) = (-1 : 𝕜) ^ k * z ^ (3 * k) := by
    rw [neg_eq_neg_one_mul z, mul_zpow, zpow_mul]
    congr 1
    rw [show (-1 : 𝕜) ^ (3 : ℤ) = (-1 : 𝕜) by norm_num]
  have hneg31 : (-z) ^ (3 * k + 1) = -((-1 : 𝕜) ^ k * z ^ (3 * k) * z) := by
    rw [zpow_add₀ (neg_ne_zero.mpr hz), zpow_one, hneg3]; ring
  have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two]; norm_num
  have hqp : q ^ (k * (3 * k + 1) / 2) = q ^ (k * (3 * k - 1) / 2) * q ^ k := by
    have hpent : k * (3 * k + 1) / 2 = k * (3 * k - 1) / 2 + k := by
      have hd1 : (2 : ℤ) ∣ k * (3 * k - 1) := by
        rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
        exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
      have hd2 : (2 : ℤ) ∣ k * (3 * k + 1) := by
        rw [show k * (3 * k + 1) = k * (3 * k - 1) + 2 * k by ring]
        exact dvd_add hd1 (dvd_mul_right 2 _)
      have h1' := Int.mul_ediv_cancel' hd1
      have h2' := Int.mul_ediv_cancel' hd2
      linarith
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hk : k = 0
      · subst hk; simp
      · have hpos1 : 0 < k * (3 * k - 1) / 2 := by
          have : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
          omega
        have hpos2 : 0 < k * (3 * k + 1) / 2 := by
          have : 2 ≤ k * (3 * k + 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
          omega
        rw [zero_zpow _ hpos1.ne', zero_zpow _ hpos2.ne', zero_mul]
    · rw [hpent, zpow_add₀ hq0]
  rw [hneg3, hneg31, hqp]
  symm
  calc (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * ((-1 : 𝕜) ^ k * z ^ (3 * k)) +
        (-1 : 𝕜) ^ k * (q ^ (k * (3 * k - 1) / 2) * q ^ k) * -((-1 : 𝕜) ^ k * z ^ (3 * k) * z)
      = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) *
          (q ^ (k * (3 * k - 1) / 2) * z ^ (3 * k) * (1 - z * q ^ k)) := by ring
    _ = q ^ (k * (3 * k - 1) / 2) * z ^ (3 * k) * (1 - z * q ^ k) := by rw [hsq, one_mul]

/-- Analytic shift law for `QSeries.quintupleProd`: for `‖q‖ < 1`, `q ≠ 0`, `x t : ℤ`, and
`y : ℕ+`, $Q(q^{x + t y}, q^y) = q^{-(3 t x + y t(3 t - 1)/2)} Q(q^x, q^y)$. -/
theorem quintupleProd_zpow_shift {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (x : ℤ) (y : ℕ+) (t : ℤ) :
    quintupleProd (q ^ (x + t * (y : ℤ))) (q ^ (y : ℕ)) =
      q ^ (-(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2))) *
        quintupleProd (q ^ x) (q ^ (y : ℕ)) := by
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq y
  have hqy0 : q ^ (y : ℕ) ≠ 0 := pow_ne_zero _ hq0
  rw [quintupleProd_eq_thetaBracket_sub hqy hqy0 (zpow_ne_zero _ hq0),
    quintupleProd_eq_thetaBracket_sub hqy hqy0 (zpow_ne_zero _ hq0)]
  have hq3y : (q ^ (y : ℕ)) ^ 3 = q ^ ((3 * y : ℕ+) : ℕ) := by
    rw [← pow_mul]; congr 1; push_cast; ring
  have harg1 : ∀ a : ℤ,
      -(q ^ (y : ℕ)) * (q ^ a) ^ 3 = (-1 : 𝕜) * q ^ (3 * a + (y : ℤ)) := fun a ↦ by
    rw [← zpow_natCast q (y : ℕ), ← zpow_natCast (q ^ a) 3, ← zpow_mul, Nat.cast_ofNat,
      show -(q ^ (y : ℤ)) * q ^ (a * 3) = (-1 : 𝕜) * (q ^ (y : ℤ) * q ^ (a * 3)) by ring,
      ← zpow_add₀ hq0]
    congr 2; ring
  have harg2 : ∀ a : ℤ, -((q ^ (y : ℕ)) ^ 2) * (q ^ a) ^ 3 =
      (-1 : 𝕜) * q ^ (3 * a + 2 * (y : ℤ)) := fun a ↦ by
    rw [← pow_mul, ← zpow_natCast q ((y : ℕ) * 2), ← zpow_natCast (q ^ a) 3, ← zpow_mul,
      Nat.cast_ofNat,
      show -(q ^ (((y : ℕ) * 2 : ℕ) : ℤ)) * q ^ (a * 3) =
        (-1 : 𝕜) * (q ^ (((y : ℕ) * 2 : ℕ) : ℤ) * q ^ (a * 3)) by ring,
      ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  rw [hq3y, harg1, harg1, harg2, harg2]
  have hs1 : 3 * (x + t * (y : ℤ)) + (y : ℤ) = (3 * x + (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) := by
    push_cast; ring
  have hs2 : 3 * (x + t * (y : ℤ)) + 2 * (y : ℤ) =
      (3 * x + 2 * (y : ℤ)) + t * ((3 * y : ℕ+) : ℤ) := by
    push_cast; ring
  rw [hs1, hs2,
    thetaBracket_zpow_shift hq hq0 (by norm_num : (-1 : 𝕜) ≠ 0) (3 * x + (y : ℤ)) (3 * y) t,
    thetaBracket_zpow_shift hq hq0 (by norm_num : (-1 : 𝕜) ≠ 0) (3 * x + 2 * (y : ℤ)) (3 * y) t]
  simp only [neg_neg, one_zpow, one_mul]
  have ht := Int.mul_ediv_cancel' (Int.even_mul_pred_self t).two_dvd
  have hdp : (2 : ℤ) ∣ t * (3 * t - 1) := by
    rw [show t * (3 * t - 1) = t * (t - 1) + 2 * t ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self t).two_dvd (dvd_mul_right 2 _)
  have hp := Int.mul_ediv_cancel' hdp
  have hsub : t * (3 * t - 1) / 2 = 3 * (t * (t - 1) / 2) + t := by linarith
  have he1 : -(t * (3 * x + (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (t * (t - 1) / 2)) =
      -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) := by
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y, hsub]; ring
  have he2 : (x + t * (y : ℤ)) +
      -(t * (3 * x + 2 * (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (t * (t - 1) / 2)) =
      -(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2)) + x := by
    have h3y : ((3 * y : ℕ+) : ℤ) = 3 * (y : ℤ) := by push_cast; rfl
    rw [h3y, hsub]; ring
  have hterm2 : q ^ (x + t * (y : ℤ)) *
      (q ^ (-(t * (3 * x + 2 * (y : ℤ)) + ((3 * y : ℕ+) : ℤ) * (t * (t - 1) / 2))) *
        thetaBracket ((-1 : 𝕜) * q ^ (3 * x + 2 * (y : ℤ))) (q ^ ((3 * y : ℕ+) : ℕ))) =
      q ^ (-(3 * t * x + (y : ℤ) * (t * (3 * t - 1) / 2))) *
        (q ^ x *
          thetaBracket ((-1 : 𝕜) * q ^ (3 * x + 2 * (y : ℤ))) (q ^ ((3 * y : ℕ+) : ℕ))) := by
    rw [← mul_assoc, ← zpow_add₀ hq0, he2, zpow_add₀ hq0]; ring
  rw [he1, hterm2]
  ring

/-- Analytic vanishing of `QSeries.quintupleProd`: if `(y : ℤ) ∣ x`, then
$Q(q^x, q^y) = 0$. -/
theorem quintupleProd_zpow_eq_zero {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {x : ℤ} {y : ℕ+}
    (hdiv : (y : ℤ) ∣ x) : quintupleProd (q ^ x) (q ^ (y : ℕ)) = 0 := by
  rw [quintupleProd_def, thetaBracket_zpow_eq_zero hq hq0 hdiv, zero_mul, zero_mul]

/-! ### Part 2: Analytic Liu--Yang Identity -/

omit [CompleteSpace 𝕜] in
private lemma liuYang_summand_eq {q u v : 𝕜} (hq0 : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    {m n : ℤ} {p : ℕ+} (hp : (p : ℤ) = m ^ 2 + n ^ 2) (k : Fin p) (r s : ℤ) :
    u ^ ((k : ℤ) + m * r + n * s) * v ^ (n * r - m * s) *
        q ^ (((k : ℤ) + m * r + n * s) ^ 2 + (n * r - m * s) ^ 2) =
      q ^ ((k : ℕ) ^ 2) * u ^ (k : ℕ) *
        ((-(-u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ)))) ^ r *
          (q ^ (2 * (p : ℕ))) ^ (r * (r - 1) / 2) *
         ((-(-u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ)))) ^ s *
          (q ^ (2 * (p : ℕ))) ^ (s * (s - 1) / 2))) := by
  have hr2 : (2 * (k : ℤ) * m + (p : ℤ)) * r + 2 * (p : ℤ) * (r * (r - 1) / 2) =
      2 * (k : ℤ) * m * r + (p : ℤ) * r ^ 2 := by
    linear_combination (p : ℤ) * Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
  have hs2 : (2 * (k : ℤ) * n + (p : ℤ)) * s + 2 * (p : ℤ) * (s * (s - 1) / 2) =
      2 * (k : ℤ) * n * s + (p : ℤ) * s ^ 2 := by
    linear_combination (p : ℤ) * Int.mul_ediv_cancel' (Int.even_mul_pred_self s).two_dvd
  have hq_exp : ((k : ℤ) + m * r + n * s) ^ 2 + (n * r - m * s) ^ 2 =
      ((k : ℕ) ^ 2 : ℤ) + (2 * (k : ℤ) * m * r + (p : ℤ) * r ^ 2) +
        (2 * (k : ℤ) * n * s + (p : ℤ) * s ^ 2) := by
    linear_combination -(r ^ 2 + s ^ 2) * hp
  have hneg1 : -(-u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ))) =
      u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ)) := by ring
  have hneg2 : -(-u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ))) =
      u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ)) := by ring
  rw [hneg1, hneg2, mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_natCast q (2 * (p : ℕ)),
    ← zpow_mul, ← zpow_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hu_exp : u ^ ((k : ℤ) + m * r + n * s) = u ^ (k : ℕ) * u ^ (m * r) * u ^ (n * s) := by
    rw [zpow_add₀ hu, zpow_add₀ hu, zpow_natCast]
  have hv_exp : v ^ (n * r - m * s) = v ^ (n * r) * v ^ (-m * s) := by
    rw [sub_eq_add_neg, zpow_add₀ hv, neg_mul]
  have hq_split : q ^ (((k : ℤ) + m * r + n * s) ^ 2 + (n * r - m * s) ^ 2) =
      q ^ ((k : ℕ) ^ 2) *
        (q ^ ((2 * (k : ℤ) * m + (p : ℤ)) * r) * q ^ (2 * (p : ℤ) * (r * (r - 1) / 2))) *
        (q ^ ((2 * (k : ℤ) * n + (p : ℤ)) * s) * q ^ (2 * (p : ℤ) * (s * (s - 1) / 2))) := by
    rw [hq_exp, ← zpow_add₀ hq0, ← zpow_add₀ hq0, hr2, hs2, zpow_add₀ hq0, zpow_add₀ hq0,
      ← zpow_natCast q ((k : ℕ) ^ 2)]
    push_cast; rfl
  rw [hu_exp, hv_exp, hq_split]
  ring

private lemma summable_norm_jtp_neg {a q : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable fun k : ℤ ↦ ‖a ^ k * q ^ (k * (k - 1) / 2)‖ := by
  refine (QCalculus.summable_norm_jacobi_triple_product hq (neg_ne_zero.mpr ha)).congr fun k ↦ ?_
  congr 1
  rw [neg_eq_neg_one_mul a, mul_zpow (-1 : 𝕜)]
  have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two]; norm_num
  calc (-1 : 𝕜) ^ k * q ^ (k * (k - 1) / 2) * ((-1 : 𝕜) ^ k * a ^ k)
      = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (a ^ k * q ^ (k * (k - 1) / 2)) := by ring
    _ = a ^ k * q ^ (k * (k - 1) / 2) := by rw [hsq, one_mul]

/-- **Analytic Liu--Yang identity**: for $\lVert q \rVert < 1$, $q \ne 0$, $u \ne 0$, $v \ne 0$,
and $p = m^2 + n^2$ with $\gcd(m, n) = 1$,
$$\langle -u q; q^2 \rangle_\infty \langle -v q; q^2 \rangle_\infty =
\sum_{k = 0}^{p - 1} q^{k^2} u^k
\langle -u^m v^n q^{2 k m + p}; q^{2 p} \rangle_\infty
\langle -u^n v^{-m} q^{2 k n + p}; q^{2 p} \rangle_\infty.$$ -/
theorem thetaBracket_liuYang {q u v : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (m n : ℤ) (p : ℕ+) (hp : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n) :
    thetaBracket (-u * q) (q ^ 2) * thetaBracket (-v * q) (q ^ 2) =
      ∑ k ∈ Finset.range p,
        q ^ (k ^ 2) * u ^ k *
          thetaBracket (-u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ))) (q ^ (2 * (p : ℕ))) *
          thetaBracket (-u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ)))
            (q ^ (2 * (p : ℕ))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq2p : ‖q ^ (2 * (p : ℕ))‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (mul_ne_zero two_ne_zero p.ne_zero)
  have huq : -u * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu) hq0
  have hvq : -v * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hv) hq0
  let fA : ℤ → 𝕜 := fun i ↦ (u * q) ^ i * (q ^ 2) ^ (i * (i - 1) / 2)
  let fB : ℤ → 𝕜 := fun j ↦ (v * q) ^ j * (q ^ 2) ^ (j * (j - 1) / 2)
  have hA_norm : Summable fun i : ℤ ↦ ‖fA i‖ := summable_norm_jtp_neg hq2 (mul_ne_zero hu hq0)
  have hB_norm : Summable fun j : ℤ ↦ ‖fB j‖ := summable_norm_jtp_neg hq2 (mul_ne_zero hv hq0)
  have hL1 : thetaBracket (-u * q) (q ^ 2) = ∑' i : ℤ, fA i := by
    rw [← tsum_thetaBracket hq2 huq]
    refine tsum_congr fun i ↦ by dsimp only [fA]; rw [neg_mul, neg_neg]
  have hL2 : thetaBracket (-v * q) (q ^ 2) = ∑' j : ℤ, fB j := by
    rw [← tsum_thetaBracket hq2 hvq]
    refine tsum_congr fun j ↦ by dsimp only [fB]; rw [neg_mul, neg_neg]
  let P : ℤ × ℤ → 𝕜 := fun ij ↦ fA ij.1 * fB ij.2
  let e : Fin p × ℤ × ℤ ≃ ℤ × ℤ := LaurentSeries.liuYangEquiv hp hcop
  have hP_sum : Summable P := summable_mul_of_summable_norm hA_norm hB_norm
  have hPe_sum : Summable fun c ↦ P (e c) := e.summable_iff.mpr hP_sum
  have hterm_simp : ∀ (i j : ℤ),
      P (i, j) = u ^ i * v ^ j * q ^ (i ^ 2 + j ^ 2) := fun i j ↦ by
    dsimp only [P, fA, fB]
    have hi : i + 2 * (i * (i - 1) / 2) = i ^ 2 := by
      have := Int.mul_ediv_cancel' (Int.even_mul_pred_self i).two_dvd; linarith
    have hj : j + 2 * (j * (j - 1) / 2) = j ^ 2 := by
      have := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd; linarith
    rw [mul_zpow, mul_zpow, ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul, Nat.cast_ofNat]
    calc u ^ i * q ^ i * q ^ (2 * (i * (i - 1) / 2)) *
          (v ^ j * q ^ j * q ^ (2 * (j * (j - 1) / 2)))
        = u ^ i * v ^ j *
            ((q ^ i * q ^ (2 * (i * (i - 1) / 2))) *
              (q ^ j * q ^ (2 * (j * (j - 1) / 2)))) := by ring
      _ = u ^ i * v ^ j * q ^ (i ^ 2 + j ^ 2) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hi, hj, ← zpow_add₀ hq0]
  have hR_factor : ∀ k : Fin p,
      ∑' rs : ℤ × ℤ, P (e (k, rs)) =
        q ^ ((k : ℕ) ^ 2) * u ^ (k : ℕ) *
          thetaBracket (-u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ))) (q ^ (2 * (p : ℕ))) *
          thetaBracket (-u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ)))
            (q ^ (2 * (p : ℕ))) := fun k ↦ by
    let z₁ : 𝕜 := -u ^ m * v ^ n * q ^ (2 * (k : ℤ) * m + (p : ℤ))
    let z₂ : 𝕜 := -u ^ n * v ^ (-m) * q ^ (2 * (k : ℤ) * n + (p : ℤ))
    have hz₁ : z₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero m hu)) (zpow_ne_zero n hv))
        (zpow_ne_zero _ hq0)
    have hz₂ : z₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero n hu)) (zpow_ne_zero (-m) hv))
        (zpow_ne_zero _ hq0)
    have h1_norm : Summable fun r : ℤ ↦ ‖(-z₁) ^ r * (q ^ (2 * (p : ℕ))) ^ (r * (r - 1) / 2)‖ :=
      summable_norm_jtp_neg hq2p (neg_ne_zero.mpr hz₁)
    have h2_norm : Summable fun s : ℤ ↦ ‖(-z₂) ^ s * (q ^ (2 * (p : ℕ))) ^ (s * (s - 1) / 2)‖ :=
      summable_norm_jtp_neg hq2p (neg_ne_zero.mpr hz₂)
    have hprod_rhs :
        thetaBracket z₁ (q ^ (2 * (p : ℕ))) * thetaBracket z₂ (q ^ (2 * (p : ℕ))) =
          ∑' rs : ℤ × ℤ,
            ((-z₁) ^ rs.1 * (q ^ (2 * (p : ℕ))) ^ (rs.1 * (rs.1 - 1) / 2)) *
            ((-z₂) ^ rs.2 * (q ^ (2 * (p : ℕ))) ^ (rs.2 * (rs.2 - 1) / 2)) := by
      rw [← tsum_thetaBracket hq2p hz₁, ← tsum_thetaBracket hq2p hz₂]
      exact tsum_mul_tsum_of_summable_norm h1_norm h2_norm
    rw [mul_assoc (q ^ ((k : ℕ) ^ 2) * u ^ (k : ℕ)), hprod_rhs, ← tsum_mul_left]
    refine tsum_congr fun rs ↦ ?_
    rcases rs with ⟨r, s⟩
    rw [LaurentSeries.liuYangEquiv_apply hp hcop k r s, hterm_simp]
    exact liuYang_summand_eq hq0 hu hv hp k r s
  rw [hL1, hL2, tsum_mul_tsum_of_summable_norm hA_norm hB_norm, ← e.tsum_eq P,
    hPe_sum.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ hR_factor k

/-- Specialized analytic Liu--Yang identity for powers of `q`: for $\lVert q \rVert < 1$,
$q \ne 0$, $p = m^2 + n^2$ with $\gcd(m, n) = 1$, $A, B \in \mathbb{Z}$, and $c \in \mathbb{N}_+$,
letting $S = 2 A - c$ and $T = 2 B - c$,
$$\langle -q^A; q^c \rangle_\infty \langle -q^B; q^c \rangle_\infty =
\sum_{k = 0}^{p - 1} q^{k A + c k(k - 1)/2}
\langle -q^{c k m + (m S + n T + c p)/2}; q^{c p} \rangle_\infty
\langle -q^{c k n + (n S - m T + c p)/2}; q^{c p} \rangle_\infty.$$ -/
theorem thetaBracket_liuYang_zpow {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (m n : ℤ) (p : ℕ+) (hp : (p : ℤ) = m ^ 2 + n ^ 2) (hcop : IsCoprime m n)
    (A B : ℤ) (c : ℕ+) :
    thetaBracket (-q ^ A) (q ^ (c : ℕ)) * thetaBracket (-q ^ B) (q ^ (c : ℕ)) =
      ∑ k ∈ Finset.range p,
        q ^ ((k : ℤ) * A + (c : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2)) *
          thetaBracket (-q ^ ((c : ℤ) * (k : ℤ) * m +
            (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2))
            (q ^ ((c * p : ℕ+) : ℕ)) *
          thetaBracket (-q ^ ((c : ℤ) * (k : ℤ) * n +
            (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2))
            (q ^ ((c * p : ℕ+) : ℕ)) := by
  have hqc : ‖q ^ (c : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq c
  have hqcp : ‖q ^ ((c * p : ℕ+) : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq (c * p)
  have hqA : -q ^ A ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero A hq0)
  have hqB : -q ^ B ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero B hq0)
  let fA : ℤ → 𝕜 := fun i ↦ (q ^ A) ^ i * (q ^ (c : ℕ)) ^ (i * (i - 1) / 2)
  let fB : ℤ → 𝕜 := fun j ↦ (q ^ B) ^ j * (q ^ (c : ℕ)) ^ (j * (j - 1) / 2)
  have hA_norm : Summable fun i : ℤ ↦ ‖fA i‖ := summable_norm_jtp_neg hqc (zpow_ne_zero A hq0)
  have hB_norm : Summable fun j : ℤ ↦ ‖fB j‖ := summable_norm_jtp_neg hqc (zpow_ne_zero B hq0)
  have hL1 : thetaBracket (-q ^ A) (q ^ (c : ℕ)) = ∑' i : ℤ, fA i := by
    rw [← tsum_thetaBracket hqc hqA]; exact tsum_congr fun i ↦ by dsimp only [fA]; rw [neg_neg]
  have hL2 : thetaBracket (-q ^ B) (q ^ (c : ℕ)) = ∑' j : ℤ, fB j := by
    rw [← tsum_thetaBracket hqc hqB]; exact tsum_congr fun j ↦ by dsimp only [fB]; rw [neg_neg]
  let P : ℤ × ℤ → 𝕜 := fun ij ↦ fA ij.1 * fB ij.2
  let e : Fin p × ℤ × ℤ ≃ ℤ × ℤ := LaurentSeries.liuYangEquiv hp hcop
  have hPe_sum : Summable fun c ↦ P (e c) :=
    e.summable_iff.mpr (summable_mul_of_summable_norm hA_norm hB_norm)
  rw [hL1, hL2, tsum_mul_tsum_of_summable_norm hA_norm hB_norm, ← e.tsum_eq P,
    hPe_sum.tsum_prod, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let x₁ : ℤ := (c : ℤ) * (k : ℤ) * m +
    (m * (2 * A - (c : ℤ)) + n * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2
  let x₂ : ℤ := (c : ℤ) * (k : ℤ) * n +
    (n * (2 * A - (c : ℤ)) - m * (2 * B - (c : ℤ)) + (c : ℤ) * (p : ℤ)) / 2
  have hz₁ : -q ^ x₁ ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero x₁ hq0)
  have hz₂ : -q ^ x₂ ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero x₂ hq0)
  have h1_norm :
      Summable fun r : ℤ ↦ ‖(-(-q ^ x₁)) ^ r * (q ^ ((c * p : ℕ+) : ℕ)) ^ (r * (r - 1) / 2)‖ := by
    refine (QCalculus.summable_norm_jacobi_triple_product hqcp hz₁).congr fun r ↦ ?_
    congr 1; rw [neg_eq_neg_one_mul (-q ^ x₁), mul_zpow]; ring
  have h2_norm :
      Summable fun s : ℤ ↦ ‖(-(-q ^ x₂)) ^ s * (q ^ ((c * p : ℕ+) : ℕ)) ^ (s * (s - 1) / 2)‖ := by
    refine (QCalculus.summable_norm_jacobi_triple_product hqcp hz₂).congr fun s ↦ ?_
    congr 1; rw [neg_eq_neg_one_mul (-q ^ x₂), mul_zpow]; ring
  rw [mul_assoc (q ^ ((k : ℤ) * A + (c : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) / 2))),
    ← tsum_thetaBracket hqcp hz₁, ← tsum_thetaBracket hqcp hz₂,
    tsum_mul_tsum_of_summable_norm h1_norm h2_norm, ← tsum_mul_left]
  refine tsum_congr fun ⟨r, s⟩ ↦ ?_
  have he_val : e (k, r, s) = ((k : ℤ) + m * r + n * s, n * r - m * s) :=
    LaurentSeries.liuYangEquiv_apply hp hcop k r s
  dsimp only [P, fA, fB]
  rw [he_val, neg_neg, neg_neg, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_natCast q (c : ℕ), ← zpow_natCast q ((c * p : ℕ+) : ℕ),
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
    ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
  congr 1
  have h1 := LaurentSeries.liuYang_exp_identity m n A B c p hp k r s
  dsimp only [x₁, x₂]
  linarith

end AnalyticThetaComplete

/-! ### Part 3: Formal-to-Analytic Laurent Bridge -/

section HasAbsLaurentSum

variable {𝕜 : Type*} [NormedField 𝕜]

/-- `HasAbsLaurentSum f q v` asserts that evaluating the formal integer Laurent series
`f : ℤ⸨X⸩` at `q : 𝕜` converges absolutely to `v : 𝕜`: both
`Summable (fun n : ℤ ↦ ‖(f.coeff n : 𝕜) * q ^ n‖)` and
`HasSum (fun n : ℤ ↦ (f.coeff n : 𝕜) * q ^ n) v`. -/
def HasAbsLaurentSum (f : ℤ⸨X⸩) (q : 𝕜) (v : 𝕜) : Prop :=
  Summable (fun n : ℤ ↦ ‖(f.coeff n : 𝕜) * q ^ n‖) ∧
    HasSum (fun n : ℤ ↦ (f.coeff n : 𝕜) * q ^ n) v

/-- Definitional unfolding of `QSeries.HasAbsLaurentSum`. -/
theorem hasAbsLaurentSum_def (f : ℤ⸨X⸩) (q v : 𝕜) :
    HasAbsLaurentSum f q v ↔
      Summable (fun n : ℤ ↦ ‖(f.coeff n : 𝕜) * q ^ n‖) ∧
        HasSum (fun n : ℤ ↦ (f.coeff n : 𝕜) * q ^ n) v :=
  Iff.rfl

/-- Evaluation of `0 : ℤ⸨X⸩` at `q`. -/
theorem hasAbsLaurentSum_zero (q : 𝕜) : HasAbsLaurentSum (0 : ℤ⸨X⸩) q (0 : 𝕜) := by
  refine ⟨by simp [summable_zero], ?_⟩
  simp

/-- Evaluation of a single Laurent monomial `HahnSeries.single e c` at `q`. -/
theorem hasAbsLaurentSum_single (e c : ℤ) (q : 𝕜) :
    HasAbsLaurentSum (HahnSeries.single e c) q ((c : 𝕜) * q ^ e) := by
  constructor
  · refine summable_of_ne_finset_zero (s := {e}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [HahnSeries.coeff_single_of_ne hn]
  · refine (hasSum_ite_eq e ((c : 𝕜) * q ^ e)).congr_fun fun n ↦ ?_
    by_cases h : n = e
    · subst h; simp
    · rw [HahnSeries.coeff_single_of_ne h, ite_eq_right h, Int.cast_zero, zero_mul]

/-- Evaluation of `1 : ℤ⸨X⸩` at `q`. -/
theorem hasAbsLaurentSum_one (q : 𝕜) : HasAbsLaurentSum (1 : ℤ⸨X⸩) q (1 : 𝕜) := by
  simpa [HahnSeries.single_zero_one] using hasAbsLaurentSum_single (0 : ℤ) 1 q

/-- Additive compatibility for `QSeries.HasAbsLaurentSum`. -/
theorem hasAbsLaurentSum_add {f g : ℤ⸨X⸩} {q u v : 𝕜}
    (hf : HasAbsLaurentSum f q u) (hg : HasAbsLaurentSum g q v) :
    HasAbsLaurentSum (f + g) q (u + v) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf.1.add hg.1), ?_⟩
  · simp only [HahnSeries.coeff_add, Int.cast_add, add_mul]
    exact norm_add_le _ _
  · simpa only [HahnSeries.coeff_add, Int.cast_add, add_mul] using hf.2.add hg.2

/-- Negation compatibility for `QSeries.HasAbsLaurentSum`. -/
theorem hasAbsLaurentSum_neg {f : ℤ⸨X⸩} {q v : 𝕜} (hf : HasAbsLaurentSum f q v) :
    HasAbsLaurentSum (-f) q (-v) := by
  refine ⟨hf.1.congr fun n ↦ by simp, ?_⟩
  simpa only [HahnSeries.coeff_neg, Int.cast_neg, neg_mul] using hf.2.neg

/-- Subtraction compatibility for `QSeries.HasAbsLaurentSum`. -/
theorem hasAbsLaurentSum_sub {f g : ℤ⸨X⸩} {q u v : 𝕜}
    (hf : HasAbsLaurentSum f q u) (hg : HasAbsLaurentSum g q v) :
    HasAbsLaurentSum (f - g) q (u - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hasAbsLaurentSum_add hf (hasAbsLaurentSum_neg hg)

/-- Finite-sum compatibility for `QSeries.HasAbsLaurentSum`. -/
theorem hasAbsLaurentSum_sum {ι : Type*} (s : Finset ι) {f : ι → ℤ⸨X⸩} {q : 𝕜} {v : ι → 𝕜}
    (h : ∀ i ∈ s, HasAbsLaurentSum (f i) q (v i)) :
    HasAbsLaurentSum (∑ i ∈ s, f i) q (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasAbsLaurentSum_zero q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasAbsLaurentSum_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Expansion compatibility for `QSeries.HasAbsLaurentSum`: if `f` evaluates absolutely at `q ^ d`
to `v`, then `LaurentSeries.expand ℤ d f` evaluates absolutely at `q` to `v`. -/
theorem hasAbsLaurentSum_expand {f : ℤ⸨X⸩} {q v : 𝕜} (d : ℕ+)
    (hf : HasAbsLaurentSum f (q ^ (d : ℕ)) v) :
    HasAbsLaurentSum (LaurentSeries.expand ℤ d f) q v := by
  let g : ℤ → ℤ := fun k ↦ (d : ℤ) * k
  have hg_inj : Function.Injective g := mul_right_injective₀ (by exact_mod_cast d.ne_zero)
  have hterm : ∀ k : ℤ,
      ((LaurentSeries.expand ℤ d f).coeff (g k) : 𝕜) * q ^ (g k) =
        (f.coeff k : 𝕜) * (q ^ (d : ℕ)) ^ k := fun k ↦ by
    dsimp only [g]
    rw [LaurentSeries.coeff_expand_mul, ← zpow_natCast q (d : ℕ), ← zpow_mul]
  have hzero : ∀ n : ℤ, n ∉ Set.range g →
      ((LaurentSeries.expand ℤ d f).coeff n : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    have hndvd : ¬ (d : ℤ) ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    rw [LaurentSeries.coeff_expand_of_not_dvd d f hndvd, Int.cast_zero, zero_mul]
  constructor
  · rw [← hg_inj.summable_iff (fun n hn ↦ by rw [hzero n hn, norm_zero])]
    exact hf.1.congr fun k ↦ (congrArg norm (hterm k)).symm
  · rw [← hg_inj.hasSum_iff hzero]
    exact hf.2.congr_fun hterm

variable [CompleteSpace 𝕜]

/-- Cauchy-product compatibility for `QSeries.HasAbsLaurentSum` when `q ≠ 0`. -/
theorem hasAbsLaurentSum_mul {f g : ℤ⸨X⸩} {q u v : 𝕜} (hq0 : q ≠ 0)
    (hf : HasAbsLaurentSum f q u) (hg : HasAbsLaurentSum g q v) :
    HasAbsLaurentSum (f * g) q (u * v) := by
  let a : ℤ → 𝕜 := fun n ↦ (f.coeff n : 𝕜) * q ^ n
  let b : ℤ → 𝕜 := fun n ↦ (g.coeff n : 𝕜) * q ^ n
  let P : ℤ × ℤ → 𝕜 := fun ij ↦ a ij.1 * b ij.2
  have hP_norm : Summable fun ij : ℤ × ℤ ↦ ‖P ij‖ := by
    have h := hf.1.mul_of_nonneg hg.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact h.congr fun ij ↦ (norm_mul _ _).symm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun ⟨n, i⟩ ↦ (i, n - i)
      invFun := fun ⟨i, j⟩ ↦ (i + j, i)
      left_inv := fun ⟨n, i⟩ ↦ Prod.ext (add_sub_cancel i n) rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext rfl (add_sub_cancel_left i j) }
  have hPe_norm : Summable fun ni : ℤ × ℤ ↦ ‖P (e ni)‖ := e.summable_iff.mpr hP_norm
  have hPe : Summable fun ni : ℤ × ℤ ↦ P (e ni) := hPe_norm.of_norm
  have hbdd (h : ℤ⸨X⸩) : BddBelow h.support := by
    by_cases hne : h.support.Nonempty
    · exact ⟨h.isPWO_support.isWF.min hne, fun a ha ↦ h.isPWO_support.isWF.min_le hne ha⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact bddBelow_empty
  obtain ⟨M₁, hM₁⟩ := hbdd f
  obtain ⟨M₂, hM₂⟩ := hbdd g
  have hinner : ∀ n : ℤ, ∑' i : ℤ, P (e (n, i)) = ((f * g).coeff n : 𝕜) * q ^ n := fun n ↦ by
    have hcoeff := LaurentSeries.coeff_mul_eq_sum_Icc f g M₁ M₂ n
      (fun i hi ↦ hM₁ hi) (fun j hj ↦ hM₂ hj)
    rw [hcoeff, Int.cast_sum, Finset.sum_mul, tsum_eq_sum (s := Finset.Icc M₁ (n - M₂))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [P, a, b, e, Equiv.coe_fn_mk]
      rw [Int.cast_mul, show ((f.coeff i : 𝕜) * q ^ i) * ((g.coeff (n - i) : 𝕜) * q ^ (n - i)) =
        (f.coeff i : 𝕜) * (g.coeff (n - i) : 𝕜) * (q ^ i * q ^ (n - i)) by ring,
        ← zpow_add₀ hq0, add_sub_cancel]
    · intro i hi
      dsimp only [P, a, b, e, Equiv.coe_fn_mk]
      rw [Finset.mem_Icc] at hi
      by_cases h1 : f.coeff i = 0
      · simp [h1]
      · have hge1 : M₁ ≤ i := hM₁ h1
        have hlt2 : n - i < M₂ := by omega
        have h2 : g.coeff (n - i) = 0 := by
          by_contra hne; exact not_le.mpr hlt2 (hM₂ hne)
        simp [h2]
  constructor
  · have hnorm_prod : Summable fun n : ℤ ↦ ∑' i : ℤ, ‖P (e (n, i))‖ := hPe_norm.prod
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_prod
    rw [← hinner n]
    exact norm_tsum_le_tsum_norm (hPe_norm.prod_factor n)
  · have hsum_prod : HasSum (fun n : ℤ ↦ ∑' i : ℤ, P (e (n, i))) (u * v) := by
      have huv : u * v = ∑' ni : ℤ × ℤ, P (e ni) := by
        rw [← hf.2.tsum_eq, ← hg.2.tsum_eq, tsum_mul_tsum_of_summable_norm hf.1 hg.1,
          ← e.tsum_eq P]
      rw [huv, hPe.tsum_prod]
      exact hPe.prod.hasSum
    exact hsum_prod.congr_fun fun n ↦ (hinner n).symm

/-- Power compatibility for `QSeries.HasAbsLaurentSum` when `q ≠ 0`. -/
theorem hasAbsLaurentSum_pow {f : ℤ⸨X⸩} {q v : 𝕜} (hq0 : q ≠ 0)
    (hf : HasAbsLaurentSum f q v) (n : ℕ) :
    HasAbsLaurentSum (f ^ n) q (v ^ n) := by
  induction n with
  | zero => simpa using hasAbsLaurentSum_one q
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasAbsLaurentSum_mul hq0 ih hf

/-- Formal-to-analytic bridge for `LaurentSeries.thetaBracket`: for `‖q‖ < 1`, `q ≠ 0`,
`u : ℤˣ`, `x : ℤ`, and `y : ℕ+`, `LaurentSeries.thetaBracket u x y` evaluates absolutely at `q`
to `QSeries.thetaBracket ((u.val : 𝕜) * q ^ x) (q ^ (y : ℕ))`. -/
theorem hasAbsLaurentSum_thetaBracket {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (u : ℤˣ) (x : ℤ) (y : ℕ+) :
    HasAbsLaurentSum (LaurentSeries.thetaBracket u x y) q
      (QSeries.thetaBracket ((u.val : 𝕜) * q ^ x) (q ^ (y : ℕ))) := by
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq y
  have hu_ne : (u.val : 𝕜) ≠ 0 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hz_ne : (u.val : 𝕜) * q ^ x ≠ 0 := mul_ne_zero hu_ne (zpow_ne_zero x hq0)
  let e : ℤ → ℤ := fun k ↦ k * x + (y : ℤ) * (k * (k - 1) / 2)
  let term : ℤ → 𝕜 := fun k ↦ (-((u.val : 𝕜) * q ^ x)) ^ k * (q ^ (y : ℕ)) ^ (k * (k - 1) / 2)
  have hterm_eq : ∀ k : ℤ, term k = ((((-u) ^ k : ℤˣ).val : ℤ) : 𝕜) * q ^ (e k) := fun k ↦ by
    dsimp only [term, e]
    have hucast : ((((-u) ^ k : ℤˣ).val : ℤ) : 𝕜) = (-(u.val : 𝕜)) ^ k := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · have h1 : ((((-1 : ℤˣ) ^ k : ℤˣ).val : ℤ) : 𝕜) = (-1 : 𝕜) ^ k := by
          cases k with
          | ofNat n =>
            simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
              Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
          | negSucc n =>
            rw [zpow_negSucc, zpow_negSucc,
              show ((-1 : ℤˣ) ^ (n + 1))⁻¹ = (-1 : ℤˣ) ^ (n + 1) by
                rw [← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 by decide],
              ← inv_pow, inv_neg, inv_one]
            simp
        simpa using h1
      · simp [show -(-1 : ℤˣ) = 1 by decide]
    rw [hucast, ← neg_mul, mul_zpow, ← zpow_mul, ← zpow_natCast q (y : ℕ), ← zpow_mul,
      mul_assoc, ← zpow_add₀ hq0]
    congr 2; ring
  have hterm_norm : Summable fun k : ℤ ↦ ‖term k‖ := by
    refine (QCalculus.summable_norm_jacobi_triple_product hqy hz_ne).congr fun k ↦ ?_
    dsimp only [term]
    congr 1; rw [neg_eq_neg_one_mul ((u.val : 𝕜) * q ^ x), mul_zpow (-1 : 𝕜)]; ring
  have hterm_hasSum : HasSum term (QSeries.thetaBracket ((u.val : 𝕜) * q ^ x) (q ^ (y : ℕ))) :=
    hasSum_thetaBracket hqy hz_ne
  have hfiber_sum : ∀ n : ℤ,
      ∑' k : {k : ℤ // e k = n}, term k.val =
        ((LaurentSeries.thetaBracket u x y).coeff n : 𝕜) * q ^ n := fun n ↦ by
    have hfin := LaurentSeries.finite_support_thetaBracket_term u x y n
    let S : Finset ℤ := hfin.toFinset
    let emb : {j // j ∈ S.filter (fun j ↦ e j = n)} ↪ {k : ℤ // e k = n} :=
      ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
        fun a b h ↦ by cases a; cases b; simp only [Subtype.mk.injEq] at h ⊢; exact h⟩
    let Sf : Finset {k : ℤ // e k = n} := (S.filter (fun j ↦ e j = n)).attach.map emb
    have hSf_univ : ∀ k : {k : ℤ // e k = n}, k ∈ Sf := fun ⟨k, hk⟩ ↦ by
      have hk_mem : k ∈ S := by
        refine hfin.mem_toFinset.mpr ?_
        rw [Function.mem_support, ite_eq_left hk]
        exact Units.ne_zero _
      exact Finset.mem_map.mpr
        ⟨⟨k, Finset.mem_filter.mpr ⟨hk_mem, hk⟩⟩, Finset.mem_attach _ _, rfl⟩
    rw [tsum_eq_sum (s := Sf) (fun k hk ↦ absurd (hSf_univ k) hk)]
    rw [LaurentSeries.coeff_thetaBracket,
      finsum_eq_sum_of_support_subset _ (s := S) (by simp [S]), Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_map]
    change ∑ x ∈ (S.filter (fun j ↦ e j = n)).attach, term x.val = _
    rw [Finset.sum_attach (f := term), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [hterm_eq k, hk]
    · simp
  have hsigma_norm : Summable fun p : Σ n : ℤ, {k : ℤ // e k = n} ↦ ‖term p.2.val‖ := by
    let eqv : (Σ n : ℤ, {k : ℤ // e k = n}) ≃ ℤ := Equiv.sigmaFiberEquiv e
    exact eqv.summable_iff.mpr hterm_norm
  have hsigma : Summable fun p : Σ n : ℤ, {k : ℤ // e k = n} ↦ term p.2.val := hsigma_norm.of_norm
  constructor
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsigma_norm.sigma
    rw [← hfiber_sum n]
    exact norm_tsum_le_tsum_norm (hsigma_norm.sigma_factor n)
  · have htot : HasSum (fun n : ℤ ↦ ∑' k : {k : ℤ // e k = n}, term k.val)
        (QSeries.thetaBracket ((u.val : 𝕜) * q ^ x) (q ^ (y : ℕ))) := by
      have heq : (∑' n : ℤ, ∑' k : {k : ℤ // e k = n}, term k.val) =
          QSeries.thetaBracket ((u.val : 𝕜) * q ^ x) (q ^ (y : ℕ)) := by
        rw [← hsigma.tsum_sigma, ← hterm_hasSum.tsum_eq]
        exact (Equiv.sigmaFiberEquiv e).tsum_eq term
      rw [← heq]
      exact hsigma.sigma.hasSum
    exact htot.congr_fun fun n ↦ (hfiber_sum n).symm

/-- Formal-to-analytic bridge for `LaurentSeries.quintupleSeries`: for `‖q‖ < 1`, `q ≠ 0`,
`x : ℤ`, and `y : ℕ+`, `LaurentSeries.quintupleSeries x y` evaluates absolutely at `q` to
`QSeries.quintupleProd (q ^ x) (q ^ (y : ℕ))`. -/
theorem hasAbsLaurentSum_quintupleSeries {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (x : ℤ) (y : ℕ+) :
    HasAbsLaurentSum (LaurentSeries.quintupleSeries x y) q
      (QSeries.quintupleProd (q ^ x) (q ^ (y : ℕ))) := by
  have hqy : ‖q ^ (y : ℕ)‖ < 1 := norm_pow_lt_one_pnat hq y
  have hqy0 : q ^ (y : ℕ) ≠ 0 := pow_ne_zero _ hq0
  rw [LaurentSeries.quintupleSeries_def,
    quintupleProd_eq_thetaBracket_sub hqy hqy0 (zpow_ne_zero x hq0)]
  have h1 := hasAbsLaurentSum_thetaBracket hq hq0 (-1 : ℤˣ) (3 * x + (y : ℤ)) (3 * y)
  have h2 := hasAbsLaurentSum_thetaBracket hq hq0 (-1 : ℤˣ) (3 * x + 2 * (y : ℤ)) (3 * y)
  have hs := hasAbsLaurentSum_single x 1 q
  have hmul := hasAbsLaurentSum_mul hq0 hs h2
  have hsub := hasAbsLaurentSum_sub h1 hmul
  convert hsub using 1
  have hq3y : (q ^ (y : ℕ)) ^ 3 = q ^ ((3 * y : ℕ+) : ℕ) := by
    rw [← pow_mul]; congr 1; push_cast; ring
  have harg1 : -(q ^ (y : ℕ)) * (q ^ x) ^ 3 =
      (((-1 : ℤˣ).val : ℤ) : 𝕜) * q ^ (3 * x + (y : ℤ)) := by
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ← zpow_natCast q (y : ℕ),
      ← zpow_natCast (q ^ x) 3, ← zpow_mul, Nat.cast_ofNat,
      show -(q ^ (y : ℤ)) * q ^ (x * 3) = (-1 : 𝕜) * (q ^ (y : ℤ) * q ^ (x * 3)) by ring,
      ← zpow_add₀ hq0]
    congr 2; ring
  have harg2 : -((q ^ (y : ℕ)) ^ 2) * (q ^ x) ^ 3 =
      (((-1 : ℤˣ).val : ℤ) : 𝕜) * q ^ (3 * x + 2 * (y : ℤ)) := by
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, ← pow_mul,
      ← zpow_natCast q ((y : ℕ) * 2), ← zpow_natCast (q ^ x) 3, ← zpow_mul, Nat.cast_ofNat,
      show -(q ^ (((y : ℕ) * 2 : ℕ) : ℤ)) * q ^ (x * 3) =
        (-1 : 𝕜) * (q ^ (((y : ℕ) * 2 : ℕ) : ℤ) * q ^ (x * 3)) by ring,
      ← zpow_add₀ hq0]
    congr 2; push_cast; ring
  rw [hq3y, harg1, harg2]
  simp only [Int.cast_one, one_mul]

/-- Dissection-component compatibility for `QSeries.HasAbsLaurentSum`: if `f` evaluates absolutely
at `q` to `v`, then `LaurentSeries.dissectComponent d r f` evaluates absolutely at `q` to the
subseries over the residue class $r \pmod d$. -/
theorem hasAbsLaurentSum_dissectComponent {f : ℤ⸨X⸩} {q v : 𝕜} (d : ℕ+) (r : ℤ)
    (hf : HasAbsLaurentSum f q v) :
    HasAbsLaurentSum (LaurentSeries.dissectComponent d r f) q
      (∑' t : ℤ, (f.coeff ((d : ℤ) * t + r) : 𝕜) * q ^ ((d : ℤ) * t + r)) := by
  let g : ℤ → ℤ := fun t ↦ (d : ℤ) * t + r
  have hg_inj : Function.Injective g := fun a b h ↦ by
    dsimp only [g] at h
    exact mul_left_cancel₀ (by exact_mod_cast d.ne_zero : (d : ℤ) ≠ 0) (by linarith)
  have hcomp : ∀ n : ℤ,
      ((LaurentSeries.dissectComponent d r f).coeff n : 𝕜) * q ^ n =
        if (d : ℤ) ∣ (n - r) then (f.coeff n : 𝕜) * q ^ n else 0 := fun n ↦ by
    rw [LaurentSeries.coeff_dissectComponent]
    split_ifs <;> simp
  have hnorm :
      Summable fun n : ℤ ↦ ‖((LaurentSeries.dissectComponent d r f).coeff n : 𝕜) * q ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hf.1
    rw [hcomp n]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hzero : ∀ n : ℤ, n ∉ Set.range g →
      ((LaurentSeries.dissectComponent d r f).coeff n : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [hcomp n, ite_eq_right]
    rintro ⟨t, ht⟩
    exact hn ⟨t, by dsimp only [g]; linarith⟩
  refine ⟨hnorm, ?_⟩
  have hsum_g : Summable fun t : ℤ ↦ (f.coeff (g t) : 𝕜) * q ^ (g t) := by
    have h := hnorm.of_norm.comp_injective hg_inj
    refine h.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hcomp (g t), ite_eq_left ⟨t, by dsimp only [g]; ring⟩]
  rw [← hg_inj.hasSum_iff hzero]
  refine hsum_g.hasSum.congr_fun fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hcomp (g t), ite_eq_left ⟨t, by dsimp only [g]; ring⟩]

/-- Formal-to-analytic bridge for the partition generating series: for `‖q‖ < 1`,
`(Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩)` evaluates absolutely at `q` to
`(TauCeti.qPochhammerInf q q)⁻¹`. -/
theorem hasAbsLaurentSum_partitionSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasAbsLaurentSum (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩) q
      (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hα := Combinatorics.hasPolyWeightGrowth_const_one
  have hnorm_nat : Summable fun n : ℕ ↦ ‖(Fintype.card n.Partition : 𝕜) * q ^ n‖ := by
    simpa only [Combinatorics.weightedPartitionCount_const_one] using
      Combinatorics.summable_norm_weightedPartitionCount_mul_pow hα hq
  have htsum_nat : (∑' n : ℕ, (Fintype.card n.Partition : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q q)⁻¹ := by
    have h1 : (∑' n : ℕ, (Fintype.card n.Partition : 𝕜) * q ^ n) =
        ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
      simpa only [Combinatorics.weightedPartitionCount_const_one, pow_one] using
        Combinatorics.tsum_weightedPartitionCount_eq_tprod hα hq
    rw [h1, qPochhammerInf_self_eq_tprod hq]
    have hm : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := by
      simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
    have hne : ∏' k : ℕ, (1 - q ^ (k + 1)) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
    exact (hm.hasProd.inv₀ hne).tprod_eq
  have hcoeff_nat : ∀ n : ℕ,
      (((Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩).coeff (n : ℤ) : ℤ) : 𝕜) * q ^ (n : ℤ) =
        (Fintype.card n.Partition : 𝕜) * q ^ n := fun n ↦ by
    rw [LaurentSeries.coeff_coe_powerSeries, Nat.Partition.coeff_partitionSeries, Int.cast_natCast,
      zpow_natCast]
  have hzero_off : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) →
      (((Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩).coeff n : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    have hcoeff : (Nat.Partition.partitionSeries ℤ : ℤ⸨X⸩).coeff n = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      simpa using hn
    rw [hcoeff, Int.cast_zero, zero_mul]
  constructor
  · rw [← Nat.cast_injective.summable_iff (fun n hn ↦ by rw [hzero_off n hn, norm_zero])]
    exact hnorm_nat.congr fun n ↦ (congrArg norm (hcoeff_nat n)).symm
  · rw [← Nat.cast_injective.hasSum_iff hzero_off]
    exact (htsum_nat ▸ hnorm_nat.of_norm.hasSum).congr_fun hcoeff_nat

end HasAbsLaurentSum

section ComplexUniqueness

/-- Any formal integer Laurent series `f : ℤ⸨X⸩` evaluating absolutely to `g q` on the punctured
open unit disk `0 < ‖q‖ < 1` in `ℂ` yields a `TauCeti.HasLaurentSeriesOnAnnulus` on
`Metric.eball 0 1 \ Metric.closedBall 0 0`. -/
theorem hasLaurentSeriesOnAnnulus_of_hasAbsLaurentSum {f : ℤ⸨X⸩} {g : ℂ → ℂ}
    (hf : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → HasAbsLaurentSum f q (g q)) :
    TauCeti.HasLaurentSeriesOnAnnulus g (fun n : ℤ ↦ (f.coeff n : ℂ)) 0 0 1 where
  r_nonneg := le_rfl
  r_lt := by simp
  hasSum {w} hw := by
    have hw_lt : ‖w‖ < 1 := by
      have h1 := Metric.mem_eball.mp hw.1
      rw [edist_zero_right, eNorm_eq_nnNorm] at h1
      exact_mod_cast h1
    have hw_pos : 0 < ‖w‖ := by
      have h2 := hw.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at h2
      exact h2
    refine (hf w hw_pos hw_lt).2.congr_fun fun n ↦ ?_
    rw [sub_zero, smul_eq_mul, mul_comm]

/-- **Uniqueness of formal Laurent series from complex analytic values**: if `f, g : ℤ⸨X⸩`
evaluate absolutely to the same complex value at every `q ∈ ℂ` with `0 < ‖q‖ < 1`, then `f = g`. -/
theorem eq_of_hasAbsLaurentSum_complex {f g : ℤ⸨X⸩} {h : ℂ → ℂ}
    (hf : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → HasAbsLaurentSum f q (h q))
    (hg : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → HasAbsLaurentSum g q (h q)) : f = g := by
  have h1 := hasLaurentSeriesOnAnnulus_of_hasAbsLaurentSum hf
  have h2 := hasLaurentSeriesOnAnnulus_of_hasAbsLaurentSum hg
  have hcoeff := h1.coeff_unique h2
  ext n
  exact Int.cast_injective (α := ℂ) (congrFun hcoeff n)

end ComplexUniqueness

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `LaurentSeries.thetaBracket` and `QSeries.thetaBracket` at
`u = -1`, `x = 1`, `y = 2`, `q = 1 / 2` over `ℝ`. -/
theorem thetaBracket_witness :
    HasAbsLaurentSum (LaurentSeries.thetaBracket (-1 : ℤˣ) 1 2) (1 / 2 : ℝ)
        (QSeries.thetaBracket (-1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2)) ∧
      QSeries.thetaBracket (-1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hq2 : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
  have h := hasAbsLaurentSum_thetaBracket hq hq0 (-1 : ℤˣ) 1 2
  have harg : (((-1 : ℤˣ).val : ℤ) : ℝ) * (1 / 2 : ℝ) ^ (1 : ℤ) = -1 / 2 := by norm_num
  rw [harg] at h
  refine ⟨h, ?_⟩
  rw [thetaBracket_def]
  have hf1 : TauCeti.qPochhammerInf (-1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num)
  have hf2 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2 / (-1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num)
  have hf3 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  exact mul_ne_zero (mul_ne_zero hf1 hf2) hf3

/-- Concrete non-vacuity witness for `LaurentSeries.quintupleSeries` and `QSeries.quintupleProd`
at `x = 1`, `y = 3`, `q = 1 / 2` over `ℝ`. -/
theorem quintupleSeries_witness :
    HasAbsLaurentSum (LaurentSeries.quintupleSeries 1 3) (1 / 2 : ℝ)
        (QSeries.quintupleProd (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3)) ∧
      QSeries.quintupleProd (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hq3 : ‖(1 / 2 : ℝ) ^ 3‖ < 1 := by norm_num
  have hq6 : ‖((1 / 2 : ℝ) ^ 3) ^ 2‖ < 1 := by norm_num
  have h := hasAbsLaurentSum_quintupleSeries hq hq0 1 3
  rw [zpow_one] at h
  refine ⟨h, ?_⟩
  rw [quintupleProd_def, thetaBracket_def]
  have hf1 : TauCeti.qPochhammerInf (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by norm_num)
  have hf2 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3 / (1 / 2 : ℝ)) ((1 / 2 : ℝ) ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by norm_num)
  have hf3 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  have hf4 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 2)
      (((1 / 2 : ℝ) ^ 3) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 (by norm_num)
  have hf5 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3 / (1 / 2 : ℝ) ^ 2)
      (((1 / 2 : ℝ) ^ 3) ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6 (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4) hf5

end Witnesses

end QSeries
