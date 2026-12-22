module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# The Jordan–Kronecker Bilateral Lambert Series Identity

This module proves the Jordan–Kronecker bilateral Lambert series identity (the $b = c q$
specialization of Ramanujan's ${}_1\psi_1$ bilateral summation theorem, Gasper–Rahman Eq. (5.2.1)):
for complex numbers $q, t, c \in \mathbb{C}$ with $0 < \lVert q \rVert < \lVert t \rVert < 1$,
$c \neq 0$, and $1 - c q^n \neq 0$ for every $n \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} \frac{t^n}{1 - c q^n} =
  \frac{\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)^2\,\theta_q(c t)}
    {\theta_q(c)\,\theta_q(t)},$$
where $\theta_q(w) = (1 - w)\prod_{n = 0}^\infty (1 - q^{n + 1} w)(1 - q^{n + 1} w^{-1})$ is
`TauCeti.qTheta q w`.

Uniformizing $q = e^{2\pi i \tau}$ ($\mathrm{Im}\,\tau > 0$), $t = e^{2\pi i w}$
($0 < \mathrm{Im}\,w < \mathrm{Im}\,\tau$), and $c = e^{2\pi i z}$, the product
$\Phi(z) = \theta_q(e^{2\pi i z}) \sum_{n \in \mathbb{Z}} \frac{t^n}{1 - e^{2\pi i z} q^n}$ has
removable singularities on the lattice $L = \mathbb{Z}\tau + \mathbb{Z}$ with value
$(q; q)_\infty^2$ at $z = 0$, vanishes at $z = -w$ by an absolutely convergent double-series
cancellation, and transforms under $z \mapsto z + 1$ and $z \mapsto z + \tau$ with the same
multipliers as $\Psi(z) = \theta_q(e^{2\pi i (z + w)})$. Because $\Psi$ has simple zeros along
$-w + L$, the quotient $\Phi / \Psi$ extends to a doubly periodic entire function, hence is
constant by Liouville's theorem; evaluating at $z = 0$ pins down the constant
$(q; q)_\infty^2 / \theta_q(t)$.

Taking differences of two parameters $c_1, c_2 \in \mathbb{C}^\times \setminus q^{\mathbb{Z}}$
improves the decay as $n \to \pm\infty$ to $O(\lVert q \rVert^{|n|})$, extending the identity to
the full open annulus $\lVert q \rVert < \lVert t \rVert < \lVert q \rVert^{-1}$ ($t \neq 1$) via
inversion $n \mapsto -n$ and radial dominated convergence at $\lVert t \rVert = 1$.

## Main declarations

- `JacobiTheta.qTheta_inv`, `JacobiTheta.qTheta_zpow_mul`: inversion law
  $\theta_q(w^{-1}) = -w^{-1} \theta_q(w)$ and iterated quasi-periodicity
  $\theta_q(q^k w) = (-1)^k q^{-k(k - 1)/2} w^{-k} \theta_q(w)$ over any complete normed field.
- `Complex.summable_zpow_div_one_sub_mul_zpow`, `Complex.hasSum_jordan_kronecker`,
  `Complex.tsum_jordan_kronecker`: summability and exact evaluation of the bilateral Lambert series
  $\sum_{n \in \mathbb{Z}} t^n / (1 - c q^n)$ for $0 < \lVert q \rVert < \lVert t \rVert < 1$.
- `Complex.summable_zpow_mul_sub_inv_one_sub`, `Complex.hasSum_jordan_kronecker_sub`,
  `Complex.tsum_jordan_kronecker_sub`: bilateral difference identity on the annulus
  $\lVert q \rVert < \lVert t \rVert < \lVert q \rVert^{-1}$ ($t \neq 1$), including the unit
  circle $\lVert t \rVert = 1$.
- `Complex.tsum_jordan_kronecker_one_fourth_one_half_neg_one_ne_zero`,
  `Complex.not_summable_jordan_kronecker_one`,
  `Complex.not_summable_jordan_kronecker_zero_c`: concrete non-vacuity and sharpness witnesses.

## References

* Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso, *Further study on MacMahon-type sums
  of divisors*, arXiv:2409.20400 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real

/-! ### Inversion and Iterated Quasi-Periodicity of `TauCeti.qTheta` -/

namespace JacobiTheta

section NormedField

open TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Inversion law for the theta product: for $w \neq 0$ in a normed field,
$\theta_q(w^{-1}) = -w^{-1} \theta_q(w)$. -/
theorem qTheta_inv (q : 𝕜) {w : 𝕜} (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def, inv_inv,
    tprod_congr (fun n ↦ mul_comm (1 - q ^ (n + 1) * w⁻¹) (1 - q ^ (n + 1) * w)), ← mul_assoc]
  congr 1; field_simp [hw]; ring

private lemma int_mul_pred_div_two_succ (m : ℤ) :
    (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd
  have h2 : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * (m + 1 - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (m + 1)).two_dvd
  linarith

variable [CompleteSpace 𝕜]

/-- Iterated quasi-periodicity of the theta product: for $0 < \lVert q \rVert < 1$, $w \neq 0$,
and $k \in \mathbb{Z}$,
$\theta_q(q^k w) = (-1)^k q^{-k(k - 1)/2} w^{-k} \theta_q(w)$. -/
theorem qTheta_zpow_mul {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {w : 𝕜} (hw : w ≠ 0) (k : ℤ) :
    qTheta q (q ^ k * w) =
      (-1 : 𝕜) ^ k * q ^ (-(k * (k - 1) / 2)) * w ^ (-k) * qTheta q w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ a ih =>
    have hpow : q ^ ((a : ℤ) + 1) * w = q * (q ^ (a : ℤ) * w) := by
      rw [zpow_add_one₀ hq₀]; ring
    rw [hpow, qTheta_mul_left hq hq₀ (mul_ne_zero (zpow_ne_zero _ hq₀) hw), ih,
      int_mul_pred_div_two_succ (a : ℤ), neg_add, zpow_add₀ hq₀,
      zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0),
      show -((a : ℤ) + 1) = -(a : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hw, zpow_neg_one,
      mul_inv, ← zpow_neg]
    ring
  | pred a ih =>
    set k : ℤ := -(a : ℤ) - 1
    have hk1 : k + 1 = -(a : ℤ) := by simp [k]
    have hstep := qTheta_mul_left hq hq₀ (mul_ne_zero (zpow_ne_zero k hq₀) hw)
    have hmul : q * (q ^ k * w) = q ^ (-(a : ℤ)) * w := by
      rw [← mul_assoc, ← zpow_one_add₀ hq₀, add_comm 1 k, hk1]
    rw [hmul, ih] at hstep
    apply mul_left_cancel₀
      (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero k hq₀) hw)))
    rw [← hstep]
    have hexp : -(k * (k - 1) / 2) = -((-(a : ℤ)) * (-(a : ℤ) - 1) / 2) + k := by
      have h := int_mul_pred_div_two_succ k; rw [hk1] at h; linarith
    have hsign : (-1 : 𝕜) ^ k = -((-1 : 𝕜) ^ (-(a : ℤ))) := by
      rw [← hk1, zpow_add_one₀ (by norm_num : (-1 : 𝕜) ≠ 0)]; ring
    have hwpow : w ^ (-k) = w * w ^ (-(-(a : ℤ))) := by
      rw [← hk1]; simp only [neg_add, zpow_add₀ hw, zpow_neg_one]; field_simp [hw]
    rw [hexp, zpow_add₀ hq₀, hsign, hwpow, mul_inv]
    have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq₀
    field_simp [hqk, hw]; ring

end NormedField

end JacobiTheta

/-! ### Summability, Vanishing at $c = t^{-1}$, and Holomorphy of the Bilateral Series -/

namespace Complex

private lemma norm_sub_mul_zpow_ge_half_of_ge {q c : ℂ} (hq : ‖q‖ < 1) {N : ℕ}
    (hN : ‖c‖ * ‖q‖ ^ N ≤ 1 / 2) {k : ℕ} :
    1 / 2 ≤ ‖1 - c * q ^ ((N + k : ℕ) : ℤ)‖ := by
  have hle : ‖c * q ^ ((N + k : ℕ) : ℤ)‖ ≤ 1 / 2 := by
    rw [zpow_natCast, norm_mul, norm_pow, pow_add, ← mul_assoc]
    calc ‖c‖ * ‖q‖ ^ N * ‖q‖ ^ k
        ≤ ‖c‖ * ‖q‖ ^ N * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
      _ ≤ 1 / 2 := by simpa using hN
  have htri := norm_sub_norm_le (1 : ℂ) (c * q ^ ((N + k : ℕ) : ℤ))
  rw [norm_one] at htri; linarith

private lemma norm_one_sub_mul_zpow_neg_ge {q c : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hc0 : c ≠ 0)
    {N : ℕ} (hN : ‖c‖⁻¹ * ‖q‖ ^ N ≤ 1 / 2) {k : ℕ} :
    (1 / 2) * ‖c‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ) ≤ ‖1 - c * q ^ (-(N + k : ℕ) : ℤ)‖ := by
  have hfac : 1 - c * q ^ (-(N + k : ℕ) : ℤ) =
      -(c * q ^ (-(N + k : ℕ) : ℤ)) * (1 - c⁻¹ * q ^ ((N + k : ℕ) : ℤ)) := by
    simp only [zpow_neg, zpow_natCast]
    field_simp [hc0, pow_ne_zero (N + k) hq0]; ring
  rw [hfac, norm_mul, norm_neg, norm_mul, norm_zpow]
  have h1 := norm_sub_mul_zpow_ge_half_of_ge hq (c := c⁻¹) (by simpa [norm_inv] using hN) (k := k)
  calc (1 / 2) * ‖c‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ)
      = ‖c‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ) * (1 / 2) := by ring
    _ ≤ ‖c‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ) * ‖1 - c⁻¹ * q ^ ((N + k : ℕ) : ℤ)‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma exists_mul_pow_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℝ) :
    ∃ N : ℕ, C * r ^ N ≤ 1 / 2 := by
  have htend : Tendsto (fun N : ℕ ↦ C * r ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  exact (htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists

/-- Summability of the Jordan–Kronecker bilateral Lambert series
$\sum_{n \in \mathbb{Z}} t^n / (1 - c q^n)$ for $0 < \lVert q \rVert < \lVert t \rVert < 1$
and $c \neq 0$. -/
theorem summable_zpow_div_one_sub_mul_zpow {q t c : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖)
    (ht1 : ‖t‖ < 1) (hc0 : c ≠ 0) :
    Summable fun n : ℤ ↦ t ^ n / (1 - c * q ^ n) := by
  have hq1 : ‖q‖ < 1 := hqt.trans ht1
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have ht0 : 0 < ‖t‖ := hq0.trans hqt
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨N, hN⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c‖
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg t) ht1).mul_left (2 * ‖t‖ ^ N)) fun k ↦ ?_
    have hden := norm_sub_mul_zpow_ge_half_of_ge hq1 hN (k := k)
    rw [add_comm k N, norm_div, norm_zpow, zpow_natCast, div_le_iff₀ (by linarith)]
    calc ‖t‖ ^ (N + k) = (2 * ‖t‖ ^ N * ‖t‖ ^ k) * (1 / 2) := by rw [pow_add]; ring
      _ ≤ (2 * ‖t‖ ^ N * ‖t‖ ^ k) * ‖1 - c * q ^ ((N + k : ℕ) : ℤ)‖ :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  · obtain ⟨N, hN⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c‖⁻¹
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht0).mpr hqt)).mul_left
        (2 * ‖c‖⁻¹ * (‖q‖ / ‖t‖) ^ N)) fun k ↦ ?_
    have hden := norm_one_sub_mul_zpow_neg_ge hqne hq1 hc0 hN (k := k)
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hqpow_pos : 0 < ‖q‖ ^ (-(N + k : ℕ) : ℤ) := zpow_pos hq0 _
    rw [add_comm k N, norm_div, norm_zpow, div_le_iff₀ (by nlinarith)]
    have hlhs : ‖t‖ ^ (-(N + k : ℕ) : ℤ) =
        (2 * ‖c‖⁻¹ * (‖q‖ / ‖t‖) ^ N * (‖q‖ / ‖t‖) ^ k) *
          ((1 / 2) * ‖c‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ)) := by
      simp only [zpow_neg, zpow_natCast, div_pow, pow_add]
      field_simp [hcpos.ne', ht0.ne', hq0.ne']
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hden (by positivity)

private lemma tsum_int_eq_nat_add_neg_succ {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (-(m + 1 : ℕ) : ℤ) := by
  have hpos : Summable fun m : ℕ ↦ f (m : ℤ) :=
    hf.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have hneg : Summable fun m : ℕ ↦ f (-(m + 1 : ℕ) : ℤ) :=
    hf.comp_injective (i := fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by dsimp only at h; omega
  have h1 := hf.hasSum.nat_add_neg_add_one.tsum_eq
  rw [show (fun m : ℕ ↦ f (m : ℤ) + f (-((m : ℤ) + 1))) =
      fun m : ℕ ↦ f (m : ℤ) + f (-(m + 1 : ℕ) : ℤ) by ext m; simp, hpos.tsum_add hneg] at h1
  exact h1.symm

private lemma tsum_jordan_kronecker_inv_eq_zero {q t : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖)
    (ht1 : ‖t‖ < 1) :
    ∑' n : ℤ, t ^ n / (1 - t⁻¹ * q ^ n) = 0 := by
  have hq1 : ‖q‖ < 1 := hqt.trans ht1
  have ht0 : 0 < ‖t‖ := hq0.trans hqt
  have htne : t ≠ 0 := norm_pos_iff.mp ht0
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at ht1; exact lt_irrefl 1 ht1
  have ht_sub1 : t - 1 ≠ 0 := fun h ↦ h1t (by linear_combination -h)
  set a : ℝ := ‖t‖
  set b : ℝ := ‖q‖ / ‖t‖
  have hb1 : b < 1 := (div_lt_one ht0).mpr hqt
  have hq_eq : ‖q‖ = a * b := by simp [a, b, mul_div_cancel₀ _ ht0.ne']
  let D : ℕ × ℕ → ℂ := fun p ↦ t ^ ((p.1 : ℤ) - (p.2 : ℤ)) * q ^ ((p.1 + 1) * (p.2 + 1))
  have hD : Summable D := by
    have hprod : Summable fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2 :=
      (summable_geometric_of_lt_one ht0.le ht1).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) hb1)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨k, j⟩ ↦ ?_) hprod).of_norm
    dsimp only [D]
    rw [norm_mul, norm_zpow, norm_pow, hq_eq, mul_pow]
    have ha_eq : a ^ ((k : ℤ) - (j : ℤ)) * a ^ ((k + 1) * (j + 1)) = a ^ (k * j + 2 * k + 1) := by
      rw [← zpow_natCast a ((k + 1) * (j + 1)), ← zpow_add₀ ht0.ne',
        show (k : ℤ) - (j : ℤ) + (((k + 1) * (j + 1) : ℕ) : ℤ) =
          ((k * j + 2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [← mul_assoc, ha_eq]
    exact mul_le_mul (pow_le_pow_of_le_one ht0.le ht1.le (by omega))
      (pow_le_pow_of_le_one (by positivity) hb1.le (by nlinarith))
      (by positivity) (by positivity)
  have hsum := summable_zpow_div_one_sub_mul_zpow hq0 hqt ht1 (inv_ne_zero htne)
  have hpos_sum : Summable fun m : ℕ ↦ t ^ (m : ℤ) / (1 - t⁻¹ * q ^ (m : ℤ)) :=
    hsum.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have hpos_term (k : ℕ) :
      t ^ ((k + 1 : ℕ) : ℤ) / (1 - t⁻¹ * q ^ ((k + 1 : ℕ) : ℤ)) =
        t ^ (k + 1) + ∑' j : ℕ, D (k, j) := by
    have hr : ‖t⁻¹ * q ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_inv, norm_pow]
      calc ‖t‖⁻¹ * ‖q‖ ^ (k + 1) ≤ ‖t‖⁻¹ * ‖q‖ ^ 1 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega))
              (by positivity)
        _ = b := by simp [b, div_eq_inv_mul, mul_comm]
        _ < 1 := hb1
    have hgeo := (hasSum_geometric_of_norm_lt_one hr).mul_left (t ^ (k + 1))
    rw [zpow_natCast, zpow_natCast, div_eq_mul_inv, ← hgeo.tsum_eq, hgeo.summable.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1
    refine tsum_congr fun j ↦ ?_
    dsimp only [D]
    rw [mul_pow, ← pow_mul, ← mul_assoc, inv_pow, ← zpow_natCast t (k + 1),
      ← zpow_natCast t (j + 1), ← zpow_neg, ← zpow_add₀ htne]
    congr 2; push_cast; ring
  have hzero_term : t ^ (0 : ℤ) / (1 - t⁻¹ * q ^ (0 : ℤ)) = -(∑' j : ℕ, t ^ (j + 1)) := by
    have hgeo := (hasSum_geometric_of_norm_lt_one ht1).mul_left t
    rw [show (∑' j : ℕ, t ^ (j + 1)) = t * (1 - t)⁻¹ by
      rw [← hgeo.tsum_eq]; exact tsum_congr fun j ↦ by rw [pow_succ']]
    simp only [zpow_zero, mul_one]
    have h1 : 1 - t⁻¹ = (t - 1) / t := by field_simp [htne]
    rw [h1]; field_simp [htne, h1t, ht_sub1]; ring
  have hneg_term (k : ℕ) :
      t ^ (-(k + 1 : ℕ) : ℤ) / (1 - t⁻¹ * q ^ (-(k + 1 : ℕ) : ℤ)) = -(∑' j : ℕ, D (j, k)) := by
    have hr : ‖t * q ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ * ‖q‖ ^ (k + 1) ≤ ‖t‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq1.le) (norm_nonneg t)
        _ < 1 := by simpa using ht1
    have h1tq : 1 - t * q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
    have htq_sub1 : t * q ^ (k + 1) - 1 ≠ 0 := fun h ↦ h1tq (by linear_combination -h)
    have hrew : t ^ (-(k + 1 : ℕ) : ℤ) / (1 - t⁻¹ * q ^ (-(k + 1 : ℕ) : ℤ)) =
        -(t ^ (-(k : ℤ)) * q ^ (k + 1) * (1 - t * q ^ (k + 1))⁻¹) := by
      simp only [zpow_neg, zpow_natCast]
      have hden : 1 - t⁻¹ * (q ^ (k + 1))⁻¹ = (t * q ^ (k + 1) - 1) / (t * q ^ (k + 1)) := by
        field_simp [htne, pow_ne_zero (k + 1) hqne]
      rw [hden, pow_succ]
      field_simp [htne, hqne, pow_ne_zero (k + 1) hqne, h1tq, htq_sub1]; ring
    rw [hrew, ← ((hasSum_geometric_of_norm_lt_one hr).mul_left
      (t ^ (-(k : ℤ)) * q ^ (k + 1))).tsum_eq]
    congr 1
    refine tsum_congr fun j ↦ ?_
    dsimp only [D]
    rw [mul_pow, ← pow_mul, ← zpow_natCast t j]
    calc t ^ (-(k : ℤ)) * q ^ (k + 1) * (t ^ (j : ℤ) * q ^ ((k + 1) * j))
        = (t ^ (-(k : ℤ)) * t ^ (j : ℤ)) * (q ^ (k + 1) * q ^ ((k + 1) * j)) := by ring
      _ = t ^ ((j : ℤ) - (k : ℤ)) * q ^ ((j + 1) * (k + 1)) := by
          rw [← zpow_add₀ htne, ← pow_add]; congr 2 <;> ring
  have hgeom_sum : Summable fun k : ℕ ↦ t ^ (k + 1) :=
    ((summable_geometric_of_norm_lt_one ht1).mul_left t).congr fun k ↦ by rw [pow_succ']
  rw [tsum_int_eq_nat_add_neg_succ hsum, hpos_sum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, hzero_term]
  simp_rw [hpos_term, hneg_term]
  rw [hgeom_sum.tsum_add hD.prod, tsum_neg,
    show (∑' k : ℕ, ∑' j : ℕ, D (j, k)) = ∑' k : ℕ, ∑' j : ℕ, D (k, j) from
      hD.tsum_comm (f := fun k j ↦ D (k, j))]
  ring

private lemma differentiableOn_bilateral_tails {q t : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖)
    (ht1 : ‖t‖ < 1) (z₀ : ℂ) :
    ∃ N : ℕ, 1 ≤ N ∧
      DifferentiableOn ℂ (fun z : ℂ ↦
        ∑' k : ℕ, t ^ ((N + k : ℕ) : ℤ) /
          (1 - cexp (2 * π * I * z) * q ^ ((N + k : ℕ) : ℤ))) (Metric.ball z₀ 1) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦
        ∑' k : ℕ, t ^ (-(N + k : ℕ) : ℤ) /
          (1 - cexp (2 * π * I * z) * q ^ (-(N + k : ℕ) : ℤ))) (Metric.ball z₀ 1) := by
  have hq1 : ‖q‖ < 1 := hqt.trans ht1
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have ht0 : 0 < ‖t‖ := hq0.trans hqt
  set M : ℝ := Real.exp (2 * π * (|z₀.im| + 1))
  have hexp_le : ∀ z ∈ Metric.ball z₀ 1,
      ‖cexp (2 * π * I * z)‖ ≤ M ∧ ‖cexp (2 * π * I * z)‖⁻¹ ≤ M := fun z hz ↦ by
    have hdist0 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have hdist : |z.im - z₀.im| < 1 :=
      hdist0.trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
    have him : |z.im| ≤ |z₀.im| + 1 := by linarith [abs_sub_abs_le_abs_sub z.im z₀.im]
    have hnorm : ‖cexp (2 * π * I * z)‖ = Real.exp (-2 * π * z.im) := by
      have hre : (2 * π * I * z).re = -2 * π * z.im := by
        rw [show 2 * π * I * z = ((2 * π : ℝ) * z) * I by push_cast; ring,
          mul_I_re, im_ofReal_mul]; ring
      rw [Complex.norm_exp, hre]
    rw [hnorm, ← Real.exp_neg]
    have hpi : 0 < 2 * π := by positivity
    constructor <;> apply Real.exp_le_exp.mpr <;>
      rcases abs_le.mp him with ⟨hlo, hhi⟩ <;> nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 M
  set N : ℕ := max N₀ 1
  have hNM : M * ‖q‖ ^ N ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (le_max_left N₀ 1))
      (Real.exp_pos _).le).trans hN₀
  have hden_pos : ∀ z ∈ Metric.ball z₀ 1, ∀ k : ℕ,
      1 / 2 ≤ ‖1 - cexp (2 * π * I * z) * q ^ ((N + k : ℕ) : ℤ)‖ := fun z hz k ↦
    norm_sub_mul_zpow_ge_half_of_ge hq1
      ((mul_le_mul_of_nonneg_right (hexp_le z hz).1 (pow_nonneg (norm_nonneg q) N)).trans hNM)
  have hden_neg : ∀ z ∈ Metric.ball z₀ 1, ∀ k : ℕ,
      (1 / 2) * ‖cexp (2 * π * I * z)‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ) ≤
        ‖1 - cexp (2 * π * I * z) * q ^ (-(N + k : ℕ) : ℤ)‖ := fun z hz k ↦
    norm_one_sub_mul_zpow_neg_ge hqne hq1 (Complex.exp_ne_zero _)
      ((mul_le_mul_of_nonneg_right (hexp_le z hz).2 (pow_nonneg (norm_nonneg q) N)).trans hNM)
  refine ⟨N, le_max_right N₀ 1, ?_, ?_⟩
  · refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (norm_nonneg t) ht1).mul_left (2 * ‖t‖ ^ N))
      (fun k z hz ↦ ((differentiableAt_const _).fun_div
        ((differentiableAt_const _).fun_sub
          (((differentiableAt_id.const_mul _).cexp).mul_const _))
        (norm_pos_iff.mp (by linarith [hden_pos z hz k]))).differentiableWithinAt)
      Metric.isOpen_ball fun k z hz ↦ ?_
    have hd := hden_pos z hz k
    rw [norm_div, norm_zpow, zpow_natCast, div_le_iff₀ (by linarith)]
    calc ‖t‖ ^ (N + k) = (2 * ‖t‖ ^ N * ‖t‖ ^ k) * (1 / 2) := by rw [pow_add]; ring
      _ ≤ (2 * ‖t‖ ^ N * ‖t‖ ^ k) * ‖1 - cexp (2 * π * I * z) * q ^ ((N + k : ℕ) : ℤ)‖ :=
          mul_le_mul_of_nonneg_left hd (by positivity)
  · refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht0).mpr hqt)).mul_left
        (2 * M * (‖q‖ / ‖t‖) ^ N))
      (fun k z hz ↦ ?_) Metric.isOpen_ball fun k z hz ↦ ?_
    · have hd := hden_neg z hz k
      have hepos : 0 < ‖cexp (2 * π * I * z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hqp : 0 < ‖q‖ ^ (-(N + k : ℕ) : ℤ) := zpow_pos hq0 _
      exact ((differentiableAt_const _).fun_div
        ((differentiableAt_const _).fun_sub
          (((differentiableAt_id.const_mul _).cexp).mul_const _))
        (norm_pos_iff.mp (by nlinarith))).differentiableWithinAt
    · have hd := hden_neg z hz k
      have hepos : 0 < ‖cexp (2 * π * I * z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hqp : 0 < ‖q‖ ^ (-(N + k : ℕ) : ℤ) := zpow_pos hq0 _
      rw [norm_div, norm_zpow, div_le_iff₀ (by nlinarith)]
      have hinv_le := (hexp_le z hz).2
      calc ‖t‖ ^ (-(N + k : ℕ) : ℤ)
          = (2 * ‖cexp (2 * π * I * z)‖⁻¹ * (‖q‖ / ‖t‖) ^ N * (‖q‖ / ‖t‖) ^ k) *
              ((1 / 2) * ‖cexp (2 * π * I * z)‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ)) := by
            simp only [zpow_neg, zpow_natCast, div_pow, pow_add]
            field_simp [hepos.ne', ht0.ne', hq0.ne']
        _ ≤ (2 * M * (‖q‖ / ‖t‖) ^ N * (‖q‖ / ‖t‖) ^ k) *
              ‖1 - cexp (2 * π * I * z) * q ^ (-(N + k : ℕ) : ℤ)‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
              hd (by positivity) (by positivity)

private lemma tsum_int_split_tail {f : ℤ → ℂ} (hf : Summable f) {N : ℕ} (hN : 1 ≤ N) :
    (∑' n : ℤ, f n) =
      (∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), f n) +
        (∑' k : ℕ, f ((N + k : ℕ) : ℤ)) + ∑' k : ℕ, f (-(N + k : ℕ) : ℤ) := by
  have hpos : Summable fun m : ℕ ↦ f (m : ℤ) := hf.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have hneg : Summable fun m : ℕ ↦ f (-(m + 1 : ℕ) : ℤ) :=
    hf.comp_injective (i := fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) fun _ _ h ↦ by dsimp only at h; omega
  rw [tsum_int_eq_nat_add_neg_succ hf, ← hpos.sum_add_tsum_nat_add N,
    ← hneg.sum_add_tsum_nat_add (N - 1)]
  have htail_pos : (∑' k : ℕ, f (((k + N : ℕ) : ℤ))) = ∑' k : ℕ, f ((N + k : ℕ) : ℤ) :=
    tsum_congr fun k ↦ by rw [add_comm k N]
  have htail_neg : (∑' k : ℕ, f (-(k + (N - 1) + 1 : ℕ) : ℤ)) =
      ∑' k : ℕ, f (-(N + k : ℕ) : ℤ) :=
    tsum_congr fun k ↦ by congr 2; omega
  have hfin : (∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), f n) =
      (∑ m ∈ Finset.range N, f (m : ℤ)) + ∑ m ∈ Finset.range (N - 1), f (-(m + 1 : ℕ) : ℤ) := by
    have hdisj : Disjoint ((Finset.range N).image fun m : ℕ ↦ (m : ℤ))
        ((Finset.range (N - 1)).image fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩; omega
    have hunion : Finset.Ioo (-(N : ℤ)) (N : ℤ) =
        ((Finset.range N).image fun m : ℕ ↦ (m : ℤ)) ∪
          ((Finset.range (N - 1)).image fun m : ℕ ↦ (-(m + 1 : ℕ) : ℤ)) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        by_cases hx : 0 ≤ x
        · exact Or.inl ⟨x.toNat, by omega, by omega⟩
        · exact Or.inr ⟨(-x - 1).toNat, by omega, by omega⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  rw [htail_pos, htail_neg, hfin]; ring

private lemma differentiableAt_bilateral_sum {q t : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖)
    (ht1 : ‖t‖ < 1) {z₀ : ℂ} (hz₀ : ∀ n : ℤ, 1 - cexp (2 * π * I * z₀) * q ^ n ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∑' n : ℤ, t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) z₀ := by
  obtain ⟨N, hN1, hdpos, hdneg⟩ := differentiableOn_bilateral_tails hq0 hqt ht1 z₀
  have hmid : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) z₀ :=
    DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_const _).fun_div
      ((differentiableAt_const _).fun_sub
        (((differentiableAt_id.const_mul _).cexp).mul_const _)) (hz₀ n)
  refine ((hmid.fun_add (hdpos.differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one))).fun_add
    (hdneg.differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦
        tsum_int_split_tail
          (summable_zpow_div_one_sub_mul_zpow hq0 hqt ht1 (Complex.exp_ne_zero _)) hN1)

private lemma differentiableAt_bilateral_rem_zero {q t : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖)
    (ht1 : ‖t‖ < 1) :
    DifferentiableAt ℂ (fun z : ℂ ↦
      ∑' n : ℤ, if n = 0 then (0 : ℂ) else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) 0 := by
  have hq1 : ‖q‖ < 1 := hqt.trans ht1
  obtain ⟨N, hN1, hdpos, hdneg⟩ := differentiableOn_bilateral_tails hq0 hqt ht1 0
  have hmid : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑ n ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        if n = 0 then (0 : ℂ) else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) 0 := by
    refine DifferentiableAt.fun_sum fun n _ ↦ ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact differentiableAt_const _
    · simp only [hn, ↓reduceIte]
      refine (differentiableAt_const _).fun_div
        ((differentiableAt_const _).fun_sub
          (((differentiableAt_id.const_mul _).cexp).mul_const _)) ?_
      simp only [mul_zero, Complex.exp_zero, one_mul]
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_zpow, norm_one] at hnorm
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have : 1 < ‖q‖ ^ n := by
          rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
          exact (one_lt_inv₀ (pow_pos hq0 _)).mpr (pow_lt_one₀ (norm_nonneg q) hq1 (by omega))
        linarith
      · have : ‖q‖ ^ n < 1 := by
          rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
        linarith
  refine ((hmid.fun_add (hdpos.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one))).fun_add
    (hdneg.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hsum_all := summable_zpow_div_one_sub_mul_zpow hq0 hqt ht1
    (Complex.exp_ne_zero (2 * π * I * z))
  have hsum_rem : Summable fun n : ℤ ↦
      if n = 0 then (0 : ℂ) else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n) :=
    Summable.of_norm_bounded hsum_all.norm fun n ↦ by
      split_ifs
      · simp only [norm_zero]; exact norm_nonneg _
      · exact le_rfl
  rw [tsum_int_split_tail hsum_rem hN1]
  congr 1
  · congr 1; exact tsum_congr fun k ↦ by rw [ite_eq_right (by omega)]
  · exact tsum_congr fun k ↦ by rw [ite_eq_right (by omega)]

private lemma mem_periodPair_lattice_iff_exp_eq_zpow {τ q : ℂ} (hτ : 0 < τ.im)
    (hexpq : cexp (2 * π * I * τ) = q) (u : ℂ) :
    u ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice ↔ ∃ k : ℤ, cexp (2 * π * I * u) = q ^ k := by
  have h2pi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · intro hu
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
    refine ⟨m, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    rw [mul_add, Complex.exp_add,
      show 2 * π * I * ((m : ℂ) * τ) = (m : ℂ) * (2 * π * I * τ) by ring,
      show 2 * π * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring,
      exp_intCast_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one, hexpq]
  · rintro ⟨k, hk⟩
    rw [← hexpq, ← exp_intCast_mul, ← mul_assoc, mul_comm (k : ℂ), mul_assoc] at hk
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hk
    refine PeriodPair.mem_lattice.mpr ⟨k, n, ?_⟩
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
    apply mul_left_cancel₀ h2pi
    linear_combination -hn

/-! ### Main Theorem: Jordan–Kronecker Bilateral Lambert Series Identity -/

/-- **Jordan–Kronecker bilateral Lambert series identity (`HasSum` form)**:
for $q, t, c \in \mathbb{C}$ with $0 < \lVert q \rVert < \lVert t \rVert < 1$, $c \neq 0$, and
$1 - c q^n \neq 0$ for all $n \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} \frac{t^n}{1 - c q^n} =
  \frac{\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)^2\,\theta_q(c t)}
    {\theta_q(c)\,\theta_q(t)}.$$ -/
theorem hasSum_jordan_kronecker {q t c : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖) (ht1 : ‖t‖ < 1)
    (hc0 : c ≠ 0) (hcq : ∀ n : ℤ, 1 - c * q ^ n ≠ 0) :
    HasSum (fun n : ℤ ↦ t ^ n / (1 - c * q ^ n))
      ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * TauCeti.qTheta q (c * t) /
        (TauCeti.qTheta q c * TauCeti.qTheta q t)) := by
  classical
  have hsummable := summable_zpow_div_one_sub_mul_zpow hq0 hqt ht1 hc0
  suffices htsum : (∑' n : ℤ, t ^ n / (1 - c * q ^ n)) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * TauCeti.qTheta q (c * t) /
        (TauCeti.qTheta q c * TauCeti.qTheta q t) by
    rw [← htsum]; exact hsummable.hasSum
  have hq1 : ‖q‖ < 1 := hqt.trans ht1
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have ht0 : 0 < ‖t‖ := hq0.trans hqt
  have htne : t ≠ 0 := norm_pos_iff.mp ht0
  have h2pi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have him_formula : ∀ u : ℂ, u ≠ 0 →
      (Complex.log u / (2 * π * I)).im = -Real.log ‖u‖ / (2 * π) := fun u hu ↦ by
    have hcast : Complex.log u / (2 * π * I) =
        ((-(1 / (2 * π)) : ℝ) : ℂ) * (Complex.log u * I) := by
      push_cast; field_simp [Real.pi_ne_zero, I_ne_zero]; rw [I_sq]; ring
    rw [hcast, im_ofReal_mul, mul_I_im, Complex.log_re]; ring
  obtain ⟨τ, hexpq, hτ_im⟩ : ∃ τ : ℂ, cexp (2 * π * I * τ) = q ∧ 0 < τ.im :=
    ⟨Complex.log q / (2 * π * I),
      by rw [show 2 * π * I * (Complex.log q / (2 * π * I)) = Complex.log q by field_simp [h2pi],
          Complex.exp_log hqne],
      by
        rw [him_formula q hqne]
        exact div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (by positivity)⟩
  obtain ⟨w, hexpt, hw_im_pos, hw_im_lt⟩ :
      ∃ w : ℂ, cexp (2 * π * I * w) = t ∧ 0 < w.im ∧ w.im < τ.im := by
    refine ⟨Complex.log t / (2 * π * I),
      by rw [show 2 * π * I * (Complex.log t / (2 * π * I)) = Complex.log t by field_simp [h2pi],
          Complex.exp_log htne],
      by
        rw [him_formula t htne]
        exact div_pos (neg_pos.mpr (Real.log_neg ht0 ht1)) (by positivity),
      ?_⟩
    have hτ_eq : τ.im = -Real.log ‖q‖ / (2 * π) := by
      have hnorm := congrArg norm hexpq
      rw [show 2 * π * I * τ = ((2 * π : ℝ) * τ) * I by push_cast; ring,
        Complex.norm_exp, mul_I_re, im_ofReal_mul] at hnorm
      have := congrArg Real.log hnorm
      rw [Real.log_exp] at this
      field_simp [Real.pi_ne_zero]; linarith
    rw [him_formula t htne, hτ_eq]
    exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hq0 hqt)) (by positivity)
  obtain ⟨z₀, hexpc⟩ : ∃ z₀ : ℂ, cexp (2 * π * I * z₀) = c :=
    ⟨Complex.log c / (2 * π * I),
      by rw [show 2 * π * I * (Complex.log c / (2 * π * I)) = Complex.log c by field_simp [h2pi],
          Complex.exp_log hc0]⟩
  let L : PeriodPair := UpperHalfPlane.periodPair ⟨τ, hτ_im⟩
  have hω₁ : L.ω₁ = τ := by simp [L]
  have hω₂ : L.ω₂ = 1 := by simp [L]
  have hmem_iff := mem_periodPair_lattice_iff_exp_eq_zpow hτ_im hexpq
  have hnot_mem_iff : ∀ u : ℂ, u ∉ L.lattice ↔ ∀ n : ℤ, 1 - cexp (2 * π * I * u) * q ^ n ≠ 0 := by
    intro u; rw [hmem_iff]; constructor
    · intro h n h0; apply h; refine ⟨-n, ?_⟩
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm
    · rintro h ⟨k, hk⟩
      exact h (-k) (by rw [hk, ← zpow_add₀ hqne, add_neg_cancel, zpow_zero, sub_self])
  have hw_not_mem : w ∉ L.lattice := by
    intro hwL; obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hwL
    rw [hω₁, hω₂, mul_one] at hmn
    have him := congrArg Complex.im hmn
    simp only [add_im, intCast_im, add_zero, mul_im, intCast_re, zero_mul] at him
    have hm1 : 0 < m := by
      by_contra hle; push Not at hle; have : (m : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith
    have hm2 : m < 1 := by
      by_contra hge; push Not at hge; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      nlinarith
    omega
  have hqt_ne : TauCeti.qTheta q t ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hw_not_mem ((hmem_iff w).mpr ⟨k, hexpt.trans hk⟩)
  set P : ℂ := (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2
  set b : ℂ := -(2 * π * I) * P
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2pi)
    (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
  let S : ℂ → ℂ := fun z ↦ ∑' n : ℤ, t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)
  let Φ : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (cexp (2 * π * I * z)) * S z
  let Ψ : ℂ → ℂ := fun z ↦ TauCeti.qTheta q (cexp (2 * π * I * (z + w)))
  have hΨ_diff : Differentiable ℂ Ψ := fun z ↦
    DifferentiableAt.comp (g := fun u : ℂ ↦ TauCeti.qTheta q (cexp (2 * π * I * u))) z
      (TauCeti.differentiable_qTheta_exp hq1 (z + w))
      (differentiableAt_id.fun_add (differentiableAt_const w))
  set c_w : ℂ := deriv Φ (-w) / b
  let H : ℂ → ℂ := fun z ↦
    if z ∈ L.lattice then P / TauCeti.qTheta q t
    else if z + w ∈ L.lattice then c_w
    else Φ z / Ψ z
  have hS_add_one (z : ℂ) : S (z + 1) = S z := by
    simp only [S, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hS_add_tau (z : ℂ) : S (z + τ) = t⁻¹ * S z := by
    have hshift : (fun n : ℤ ↦ t ^ n / (1 - cexp (2 * π * I * (z + τ)) * q ^ n)) =
        fun n : ℤ ↦ t⁻¹ * (t ^ (n + 1) / (1 - cexp (2 * π * I * z) * q ^ (n + 1))) := by
      ext n; rw [mul_add, Complex.exp_add, hexpq, zpow_add_one₀ hqne, zpow_add_one₀ htne]
      field_simp [htne]
    simp only [S, hshift, tsum_mul_left]
    exact congrArg _ ((Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ ↦ t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)))
  have hqθ_add_tau (u : ℂ) :
      TauCeti.qTheta q (cexp (2 * π * I * (u + τ))) =
        -cexp (-2 * π * I * u) * TauCeti.qTheta q (cexp (2 * π * I * u)) := by
    have h := TauCeti.qTheta_mul_left hq1 hqne (Complex.exp_ne_zero (2 * π * I * u))
    rw [show q * cexp (2 * π * I * u) = cexp (2 * π * I * (u + τ)) by
      rw [← hexpq, ← Complex.exp_add]; congr 1; ring] at h
    rw [h, ← Complex.exp_neg, show -(2 * π * I * u) = -2 * π * I * u by ring]
  have hΦ_add_one (z : ℂ) : Φ (z + 1) = Φ z := by
    simp only [Φ, hS_add_one, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hΨ_add_one (z : ℂ) : Ψ (z + 1) = Ψ z := by
    simp only [Ψ, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hΦ_add_tau (z : ℂ) : Φ (z + τ) = -cexp (-2 * π * I * (z + w)) * Φ z := by
    have htinv : t⁻¹ = cexp (-2 * π * I * w) := by
      rw [← hexpt, ← Complex.exp_neg]; congr 1; ring
    simp only [Φ, hqθ_add_tau z, hS_add_tau z, htinv]
    rw [show -2 * π * I * (z + w) = -2 * π * I * z + -2 * π * I * w by ring, Complex.exp_add]
    ring
  have hΨ_add_tau (z : ℂ) : Ψ (z + τ) = -cexp (-2 * π * I * (z + w)) * Ψ z := by
    simp only [Ψ, add_right_comm z τ w, hqθ_add_tau (z + w)]
  have hper₁ : Function.Periodic H 1 := fun z ↦ by
    have h1L : (1 : ℂ) ∈ L.lattice := hω₂ ▸ L.ω₂_mem_lattice
    simp only [H, add_right_comm z 1 w, L.lattice.add_mem_iff_left h1L, hΦ_add_one, hΨ_add_one]
  have hperτ : Function.Periodic H τ := fun z ↦ by
    have hτL : τ ∈ L.lattice := hω₁ ▸ L.ω₁_mem_lattice
    have hmul_ne : -cexp (-2 * π * I * (z + w)) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    simp only [H, add_right_comm z τ w, L.lattice.add_mem_iff_left hτL, hΦ_add_tau, hΨ_add_tau,
      mul_div_mul_left _ _ hmul_ne]
  have hperL (u : ℂ) (hu : u ∈ L.lattice) : Function.Periodic H u := by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
    rw [hω₁, hω₂]; exact hperτ.int_mul_add_int_mul hper₁ m n
  have hH₀ : DifferentiableAt ℂ H 0 := by
    let Q : ℂ → ℂ := fun z ↦
      (∏' n : ℕ, (1 - q ^ (n + 1) * cexp (2 * π * I * z))) *
        ∏' n : ℕ, (1 - q ^ (n + 1) * (cexp (2 * π * I * z))⁻¹)
    let R : ℂ → ℂ := fun z ↦
      ∑' n : ℤ, if n = 0 then (0 : ℂ) else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)
    have hQ : Differentiable ℂ Q := by
      have h1 := TauCeti.differentiableOn_tprod_one_sub_pow_mul (w := fun z : ℂ ↦
        cexp (2 * π * I * z)) isOpen_univ (differentiableOn_const q) (fun _ _ ↦ hq1) (by fun_prop)
      have h2 := TauCeti.differentiableOn_tprod_one_sub_pow_mul (w := fun z : ℂ ↦
        (cexp (2 * π * I * z))⁻¹) isOpen_univ (differentiableOn_const q) (fun _ _ ↦ hq1)
        fun z _ ↦ (((differentiableAt_id.const_mul _).cexp).inv
          (Complex.exp_ne_zero _)).differentiableWithinAt
      exact (differentiableOn_univ.mp h1).mul (differentiableOn_univ.mp h2)
    have hΨ₀ : Ψ 0 ≠ 0 := by simpa [Ψ, hexpt] using hqt_ne
    let G : ℂ → ℂ := fun z ↦ (Q z + TauCeti.qTheta q (cexp (2 * π * I * z)) * R z) / Ψ z
    have hG₀ : DifferentiableAt ℂ G 0 :=
      ((hQ 0).fun_add ((TauCeti.differentiable_qTheta_exp hq1 0).fun_mul
        (differentiableAt_bilateral_rem_zero hq0 hqt ht1))).fun_div (hΨ_diff 0) hΨ₀
    refine hG₀.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∉ L.lattice ∨ z = 0 := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
      exact if h0 : z = 0 then Or.inr h0 else Or.inl fun hL ↦ hz ⟨hL, h0⟩
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z + w ∉ L.lattice :=
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
        (by simpa using hw_not_mem)
    filter_upwards [h1, h2] with z hz1 hz2
    rcases hz1 with hzL | rfl
    · simp only [H, hzL, hz2, ↓reduceIte, G, Φ]
      congr 1
      have hsum_z :=
        summable_zpow_div_one_sub_mul_zpow hq0 hqt ht1 (Complex.exp_ne_zero (2 * π * I * z))
      have hne0 : 1 - cexp (2 * π * I * z) ≠ 0 := by simpa using (hnot_mem_iff z).mp hzL 0
      have hS_split : S z = (1 - cexp (2 * π * I * z))⁻¹ + R z := by
        have hterm0 : (fun n : ℤ ↦ t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) =
            fun n : ℤ ↦ (if n = 0 then (1 - cexp (2 * π * I * z))⁻¹ else 0) +
              (if n = 0 then 0 else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n)) := by
          ext n; split_ifs with hn <;> simp [hn]
        have hsR : Summable fun n : ℤ ↦
            if n = 0 then (0 : ℂ) else t ^ n / (1 - cexp (2 * π * I * z) * q ^ n) :=
          Summable.of_norm_bounded hsum_z.norm fun n ↦ by
            split_ifs
            · rw [norm_zero]; exact norm_nonneg _
            · exact le_rfl
        simp only [S, hterm0, ((hasSum_ite_eq (0 : ℤ) _).summable).tsum_add hsR, tsum_ite_eq, R]
      rw [hS_split, mul_add]
      congr 1
      rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq1, mul_comm _ (1 - cexp (2 * π * I * z))⁻¹,
        ← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
    · simp only [H, L.lattice.zero_mem, ↓reduceIte, G, Q, P, Ψ, zero_add, mul_zero,
        Complex.exp_zero, inv_one, mul_one, TauCeti.qTheta_one, zero_mul, add_zero, hexpt, sq]
  have hH_neg_w : DifferentiableAt ℂ H (-w) := by
    have hnegw_notL : -w ∉ L.lattice := fun h ↦ hw_not_mem (by simpa using L.lattice.neg_mem h)
    have hΦ_diff_on : DifferentiableOn ℂ Φ (L.lattice : Set ℂ)ᶜ := fun z hz ↦
      ((TauCeti.differentiable_qTheta_exp hq1 z).fun_mul
        (differentiableAt_bilateral_sum hq0 hqt ht1
          ((hnot_mem_iff z).mp hz))).differentiableWithinAt
    have hΦ_ana : AnalyticAt ℂ Φ (-w) :=
      hΦ_diff_on.analyticAt (L.isClosed_lattice.isOpen_compl.mem_nhds hnegw_notL)
    have hΦ_zero : Φ (-w) = 0 := by
      have hexp_nw : cexp (2 * π * I * (-w)) = t⁻¹ := by
        rw [← hexpt, ← Complex.exp_neg]; congr 1; ring
      simp only [Φ, S, hexp_nw, tsum_jordan_kronecker_inv_eq_zero hq0 hqt ht1, mul_zero]
    have hdΨ : HasDerivAt Ψ b (-w) := by
      have hcomp := (TauCeti.hasDerivAt_qTheta_exp_zero hq1).comp_of_eq (-w)
        ((hasDerivAt_id (-w)).add_const w) (neg_add_cancel w).symm
      simpa only [Function.comp_def, id_eq, mul_one, b, P] using hcomp
    have hdΦ : HasDerivAt Φ (c_w * b) (-w) := by
      rw [div_mul_cancel₀ _ hb]; exact hΦ_ana.differentiableAt.hasDerivAt
    have hH_ev : ∀ᶠ z in 𝓝[≠] (-w), H z = Φ z / Ψ z := by
      have h1 : ∀ᶠ z in 𝓝 (-w), z ∉ L.lattice :=
        L.isClosed_lattice.isOpen_compl.mem_nhds hnegw_notL
      have h2 : ∀ᶠ z in 𝓝[≠] (-w), z + w ∉ L.lattice := by
        have hcomp : Tendsto (fun z : ℂ ↦ z + w) (𝓝[≠] (-w)) (𝓝[≠] (0 : ℂ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa [neg_add_cancel] using
                (tendsto_id.mono_left nhdsWithin_le_nhds :
                  Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (-w)) (𝓝 (-w))).add
                  (tendsto_const_nhds (x := w)),
             by filter_upwards [self_mem_nhdsWithin] with z hz h0
                exact hz (eq_neg_of_add_eq_zero_left h0)⟩
        exact hcomp.eventually (L.eventually_notMem_lattice 0)
      filter_upwards [nhdsWithin_le_nhds h1, h2] with z hz1 hz2; simp [H, hz1, hz2]
    exact TauCeti.differentiableAt_of_eventuallyEq_div hΦ_ana (hΨ_diff.analyticAt (-w))
      hΦ_zero (by simp [Ψ]) hdΦ hdΨ hb (by simp [H, hnegw_notL, L.lattice.zero_mem]) hH_ev
  have hH : Differentiable ℂ H := L.differentiable_of_periodic hperL hH₀ fun z hzL ↦ by
    by_cases hzw : z + w ∈ L.lattice
    · have hcomp : H = fun y ↦ H (y - (z + w)) := funext fun y ↦ by
        rw [← hperL (z + w) hzw (y - (z + w)), sub_add_cancel]
      rw [hcomp]; exact differentiableAt_comp_sub_const.mpr (by simpa using hH_neg_w)
    · have hΨ_ne : Ψ z ≠ 0 :=
        TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hzw ((hmem_iff (z + w)).mpr ⟨k, hk⟩)
      have hΦ_z : DifferentiableAt ℂ Φ z :=
        (TauCeti.differentiable_qTheta_exp hq1 z).fun_mul
          (differentiableAt_bilateral_sum hq0 hqt ht1 ((hnot_mem_iff z).mp hzL))
      refine (hΦ_z.fun_div (hΨ_diff z) hΨ_ne).congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hzL,
        (L.isClosed_lattice.isOpen_compl.preimage
          (continuous_id.add continuous_const)).mem_nhds hzw] with y hy1 hy2
      simp only [Set.mem_compl_iff, Set.mem_preimage, SetLike.mem_coe, Pi.add_apply, id_eq]
        at hy1 hy2
      simp [H, hy1, hy2]
  have hconst (y : ℂ) : H y = P / TauCeti.qTheta q t := by
    have := hH.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice H
      hH.continuous fun z u hu ↦ hperL u hu z).isBounded y 0
    simpa [H, L.lattice.zero_mem] using this
  have hz₀_notL : z₀ ∉ L.lattice := (hnot_mem_iff z₀).mpr (by simpa [hexpc] using hcq)
  have hqc_ne : TauCeti.qTheta q c ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hz₀_notL ((hmem_iff z₀).mpr ⟨k, hexpc.trans hk⟩)
  by_cases hz₀w : z₀ + w ∈ L.lattice
  · obtain ⟨k, hk⟩ := (hmem_iff (z₀ + w)).mp hz₀w
    have hθct : TauCeti.qTheta q (c * t) = 0 := by
      have hct : c * t = q ^ k := by
        rw [← hexpc, ← hexpt, ← Complex.exp_add, ← mul_add]; exact hk
      rw [hct]; have h := JacobiTheta.qTheta_zpow_mul hq1 hqne one_ne_zero k
      simpa [TauCeti.qTheta_one] using h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz₀w
    rw [hω₁, hω₂, mul_one] at hmn
    have hz₀_eq : z₀ = -w + (m : ℂ) * τ + (n : ℂ) := by linear_combination -hmn
    have hS_step : ∀ j : ℤ, S (-w + (j : ℂ) * τ) = 0 := fun j ↦ by
      induction j using Int.induction_on with
      | zero =>
        have hexp_nw : cexp (2 * π * I * (-w)) = t⁻¹ := by
          rw [← hexpt, ← Complex.exp_neg]; congr 1; ring
        simp only [Int.cast_zero, zero_mul, add_zero, S, hexp_nw]
        exact tsum_jordan_kronecker_inv_eq_zero hq0 hqt ht1
      | succ a ih =>
        rw [show -w + (((a : ℤ) + 1 : ℤ) : ℂ) * τ = (-w + (a : ℤ) * τ) + τ by push_cast; ring,
          hS_add_tau, ih, mul_zero]
      | pred a ih =>
        have h' := hS_add_tau (-w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * τ)
        rw [show (-w + ((-(a : ℤ) - 1 : ℤ) : ℂ) * τ) + τ =
          -w + ((-(a : ℤ) : ℤ) : ℂ) * τ by push_cast; ring, ih] at h'
        exact (mul_eq_zero.mp h'.symm).resolve_left (inv_ne_zero htne)
    have hSz₀ : S z₀ = 0 := by
      rw [hz₀_eq]
      have hn := Function.Periodic.int_mul (f := S) (c := 1) hS_add_one n (-w + (m : ℂ) * τ)
      simp only [mul_one] at hn; rw [hn]; exact hS_step m
    simp only [S, hexpc] at hSz₀
    rw [hSz₀, hθct, mul_zero, zero_div]
  · have hval := hconst z₀
    have hexpct : cexp (2 * π * I * (z₀ + w)) = c * t := by
      rw [mul_add, Complex.exp_add, hexpc, hexpt]
    simp only [H, hz₀_notL, hz₀w, ↓reduceIte, Φ, Ψ, S, hexpc, hexpct] at hval
    have hθct_ne : TauCeti.qTheta q (c * t) ≠ 0 :=
      TauCeti.qTheta_ne_zero hq1 fun k hk ↦ hz₀w ((hmem_iff (z₀ + w)).mpr ⟨k, hexpct.trans hk⟩)
    field_simp [hqc_ne, hqt_ne, hθct_ne] at hval ⊢
    linear_combination hval

/-- **Jordan–Kronecker bilateral Lambert series identity (`tsum` form)**:
for $q, t, c \in \mathbb{C}$ with $0 < \lVert q \rVert < \lVert t \rVert < 1$, $c \neq 0$, and
$1 - c q^n \neq 0$ for all $n \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} \frac{t^n}{1 - c q^n} =
  \frac{\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)^2\,\theta_q(c t)}
    {\theta_q(c)\,\theta_q(t)}.$$ -/
theorem tsum_jordan_kronecker {q t c : ℂ} (hq0 : 0 < ‖q‖) (hqt : ‖q‖ < ‖t‖) (ht1 : ‖t‖ < 1)
    (hc0 : c ≠ 0) (hcq : ∀ n : ℤ, 1 - c * q ^ n ≠ 0) :
    ∑' n : ℤ, t ^ n / (1 - c * q ^ n) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 * TauCeti.qTheta q (c * t) /
        (TauCeti.qTheta q c * TauCeti.qTheta q t) :=
  (hasSum_jordan_kronecker hq0 hqt ht1 hc0 hcq).tsum_eq

/-! ### Bilateral Difference Corollary on the Annulus -/

/-- Summability of the bilateral Lambert difference series
$\sum_{n \in \mathbb{Z}} t^n \bigl((1 - c_1 q^n)^{-1} - (1 - c_2 q^n)^{-1}\bigr)$ on the open
annulus $\lVert q \rVert < \lVert t \rVert < \lVert q \rVert^{-1}$ for $0 < \lVert q \rVert < 1$
and $c_1, c_2 \neq 0$. -/
theorem summable_zpow_mul_sub_inv_one_sub {q t c₁ c₂ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hqt : ‖q‖ < ‖t‖) (htq : ‖t‖ < ‖q‖⁻¹) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Summable fun n : ℤ ↦ t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have ht0 : 0 < ‖t‖ := hq0.trans hqt
  have hinv_sub : ∀ {x y : ℂ}, 1 - x ≠ 0 → 1 - y ≠ 0 →
      (1 - x)⁻¹ - (1 - y)⁻¹ = (x - y) / ((1 - x) * (1 - y)) := fun hx hy ↦ by
    rw [inv_sub_inv hx hy]; ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · obtain ⟨N₁, hN₁⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c₁‖
    obtain ⟨N₂, hN₂⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c₂‖
    set N := max N₁ N₂
    have hN1 : ‖c₁‖ * ‖q‖ ^ N ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (le_max_left _ _)) (norm_nonneg _)).trans hN₁
    have hN2 : ‖c₂‖ * ‖q‖ ^ N ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (le_max_right _ _)) (norm_nonneg _)).trans hN₂
    rw [← summable_nat_add_iff N]
    have hr1 : ‖t‖ * ‖q‖ < 1 := by
      have := mul_lt_mul_of_pos_right htq hq0
      rwa [inv_mul_cancel₀ hq0.ne'] at this
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hr1).mul_left
        (4 * ‖c₁ - c₂‖ * (‖t‖ * ‖q‖) ^ N)) fun k ↦ ?_
    have hd1 := norm_sub_mul_zpow_ge_half_of_ge hq1 hN1 (k := k)
    have hd2 := norm_sub_mul_zpow_ge_half_of_ge hq1 hN2 (k := k)
    rw [add_comm k N, hinv_sub (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)),
      show c₁ * q ^ ((N + k : ℕ) : ℤ) - c₂ * q ^ ((N + k : ℕ) : ℤ) =
        (c₁ - c₂) * q ^ ((N + k : ℕ) : ℤ) by ring,
      norm_mul, norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow, zpow_natCast, zpow_natCast,
      ← mul_div_assoc, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    calc ‖t‖ ^ (N + k) * (‖c₁ - c₂‖ * ‖q‖ ^ (N + k))
        = (4 * ‖c₁ - c₂‖ * (‖t‖ * ‖q‖) ^ N * (‖t‖ * ‖q‖) ^ k) * ((1 / 2) * (1 / 2)) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ ≤ (4 * ‖c₁ - c₂‖ * (‖t‖ * ‖q‖) ^ N * (‖t‖ * ‖q‖) ^ k) *
            (‖1 - c₁ * q ^ ((N + k : ℕ) : ℤ)‖ * ‖1 - c₂ * q ^ ((N + k : ℕ) : ℤ)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (by norm_num) (by linarith)) (by positivity)
  · obtain ⟨N₁, hN₁⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c₁‖⁻¹
    obtain ⟨N₂, hN₂⟩ := exists_mul_pow_le_half (norm_nonneg q) hq1 ‖c₂‖⁻¹
    set N := max N₁ N₂
    have hN1 : ‖c₁‖⁻¹ * ‖q‖ ^ N ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (le_max_left _ _)) (by positivity)).trans hN₁
    have hN2 : ‖c₂‖⁻¹ * ‖q‖ ^ N ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (le_max_right _ _)) (by positivity)).trans hN₂
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht0).mpr hqt)).mul_left
        (4 * ‖c₁ - c₂‖ * (‖c₁‖ * ‖c₂‖)⁻¹ * (‖q‖ / ‖t‖) ^ N)) fun k ↦ ?_
    have hd1 := norm_one_sub_mul_zpow_neg_ge hqne hq1 hc₁ hN1 (k := k)
    have hd2 := norm_one_sub_mul_zpow_neg_ge hqne hq1 hc₂ hN2 (k := k)
    have hc1p : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
    have hc2p : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂
    have hqp : 0 < ‖q‖ ^ (-(N + k : ℕ) : ℤ) := zpow_pos hq0 _
    have hd1_pos : 0 < ‖1 - c₁ * q ^ (-(N + k : ℕ) : ℤ)‖ := by nlinarith
    have hd2_pos : 0 < ‖1 - c₂ * q ^ (-(N + k : ℕ) : ℤ)‖ := by nlinarith
    rw [add_comm k N, hinv_sub (norm_pos_iff.mp hd1_pos) (norm_pos_iff.mp hd2_pos),
      show c₁ * q ^ (-(N + k : ℕ) : ℤ) - c₂ * q ^ (-(N + k : ℕ) : ℤ) =
        (c₁ - c₂) * q ^ (-(N + k : ℕ) : ℤ) by ring,
      norm_mul, norm_div, norm_mul, norm_mul, norm_zpow, norm_zpow, ← mul_div_assoc,
      div_le_iff₀ (mul_pos hd1_pos hd2_pos)]
    have hlhs : ‖t‖ ^ (-(N + k : ℕ) : ℤ) * (‖c₁ - c₂‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ)) =
        (4 * ‖c₁ - c₂‖ * (‖c₁‖ * ‖c₂‖)⁻¹ * (‖q‖ / ‖t‖) ^ N * (‖q‖ / ‖t‖) ^ k) *
          (((1 / 2) * ‖c₁‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ)) *
            ((1 / 2) * ‖c₂‖ * ‖q‖ ^ (-(N + k : ℕ) : ℤ))) := by
      simp only [zpow_neg, zpow_natCast, div_pow, pow_add]
      field_simp [hc1p.ne', hc2p.ne', ht0.ne', hq0.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hd1 hd2 (by positivity) (by nlinarith)) (by positivity)

/-- **Bilateral difference corollary of the Jordan–Kronecker identity (`HasSum` form)**:
for $0 < \lVert q \rVert < 1$, $\lVert q \rVert < \lVert t \rVert < \lVert q \rVert^{-1}$ with
$t \neq 1$, and $c_1, c_2 \in \mathbb{C}^\times$ with $1 - c_i q^n \neq 0$ for all
$n \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} t^n \left(\frac{1}{1 - c_1 q^n} - \frac{1}{1 - c_2 q^n}\right) =
  \frac{\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)^2}{\theta_q(t)}
  \left(\frac{\theta_q(c_1 t)}{\theta_q(c_1)} - \frac{\theta_q(c_2 t)}{\theta_q(c_2)}\right).$$ -/
theorem hasSum_jordan_kronecker_sub {q t c₁ c₂ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hqt : ‖q‖ < ‖t‖) (htq : ‖t‖ < ‖q‖⁻¹) (ht_ne_one : t ≠ 1) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc₁q : ∀ n : ℤ, 1 - c₁ * q ^ n ≠ 0) (hc₂q : ∀ n : ℤ, 1 - c₂ * q ^ n ≠ 0) :
    HasSum (fun n : ℤ ↦ t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹))
      ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q t *
        (TauCeti.qTheta q (c₁ * t) / TauCeti.qTheta q c₁ -
          TauCeti.qTheta q (c₂ * t) / TauCeti.qTheta q c₂)) := by
  have hsum := summable_zpow_mul_sub_inv_one_sub hq0 hq1 hqt htq hc₁ hc₂
  suffices htsum : (∑' n : ℤ, t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q t *
        (TauCeti.qTheta q (c₁ * t) / TauCeti.qTheta q c₁ -
          TauCeti.qTheta q (c₂ * t) / TauCeti.qTheta q c₂) by
    rw [← htsum]; exact hsum.hasSum
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hθ_ne_ann : ∀ {u : ℂ}, ‖q‖ < ‖u‖ → ‖u‖ < ‖q‖⁻¹ → u ≠ 1 → TauCeti.qTheta q u ≠ 0 :=
    fun {u} hqu huq hu1 ↦ TauCeti.qTheta_ne_zero hq1 fun k hk ↦ by
      have hn := congrArg norm hk; rw [norm_zpow] at hn
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have hle : ‖q‖⁻¹ ≤ ‖q‖ ^ k := by
          rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
          have h1 : ‖q‖ ^ (-k).toNat ≤ ‖q‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
          rw [pow_one] at h1; exact inv_anti₀ (pow_pos hq0 _) h1
        linarith
      · exact hu1 (by simpa using hk)
      · have hle : ‖q‖ ^ k ≤ ‖q‖ := by
          rw [show k = (k.toNat : ℤ) by omega, zpow_natCast]
          exact (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)).trans_eq (pow_one _)
        linarith
  have hlt1 : ∀ {u : ℂ}, ‖q‖ < ‖u‖ → ‖u‖ < 1 →
      (∑' n : ℤ, u ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)) =
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q u *
          (TauCeti.qTheta q (c₁ * u) / TauCeti.qTheta q c₁ -
            TauCeti.qTheta q (c₂ * u) / TauCeti.qTheta q c₂) := fun {u} hqu hu1 ↦ by
    have hsub := ((hasSum_jordan_kronecker hq0 hqu hu1 hc₁ hc₁q).sub
      (hasSum_jordan_kronecker hq0 hqu hu1 hc₂ hc₂q)).tsum_eq
    rw [show (fun n : ℤ ↦ u ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)) =
      fun n : ℤ ↦ u ^ n / (1 - c₁ * q ^ n) - u ^ n / (1 - c₂ * q ^ n) by ext n; ring, hsub]
    ring
  rcases lt_trichotomy ‖t‖ 1 with ht1 | ht1 | ht1
  · exact hlt1 hqt ht1
  · set r₀ : ℝ := (‖q‖ + 1) / 2
    have hr₀_gt : ‖q‖ < r₀ := by dsimp [r₀]; linarith
    have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
    have hr₀_pos : 0 < r₀ := hq0.trans hr₀_gt
    let g : ℤ → ℝ := fun n ↦
      (if 0 ≤ n then (1 : ℝ) else r₀ ^ n) * ‖(1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹‖
    have hg_sum : Summable g := by
      have h1 := (summable_zpow_mul_sub_inv_one_sub hq0 hq1 (t := 1) (by simpa using hq1)
        (by rw [norm_one]; exact (one_lt_inv₀ hq0).mpr hq1) hc₁ hc₂).norm
      have h2 := (summable_zpow_mul_sub_inv_one_sub hq0 hq1 (t := (r₀ : ℂ))
        (by rwa [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le])
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
            exact hr₀_lt.trans ((one_lt_inv₀ hq0).mpr hq1))
        hc₁ hc₂).norm
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨(h1.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h).congr fun n ↦ by simp [g],
        (h2.comp_injective (i := fun n : ℕ ↦ -(n : ℤ))
          fun _ _ h ↦ by dsimp only at h; omega).congr fun n ↦ ?_⟩
      dsimp only [Function.comp_apply, g]
      rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      rcases n with _ | n
      · simp
      · rw [ite_eq_right (by omega)]
    have htne : t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hrt : Tendsto (fun r : ℝ ↦ (r : ℂ) * t) (𝓝[<] 1) (𝓝 t) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const t
    have hdom : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ n : ℤ,
        ‖((r : ℂ) * t) ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)‖ ≤ g n := by
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r ⟨hrlo, hrhi⟩ n
      have hrpos : 0 < r := hr₀_pos.trans hrlo
      rw [norm_mul, norm_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        ht1, mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      split_ifs with hn
      · rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]; exact pow_le_one₀ hrpos.le hrhi.le
      · rw [show n = -((-n).toNat : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hr₀_pos _) (pow_le_pow_left₀ hr₀_pos.le hrlo.le _)
    have hlhs_lim := tendsto_tsum_of_dominated_convergence hg_sum
      (fun n ↦ ((continuousAt_zpow₀ t n (Or.inl htne)).tendsto.comp hrt).mul_const _) hdom
    have hev_eq : (fun r : ℝ ↦ ∑' n : ℤ, ((r : ℂ) * t) ^ n *
        ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q ((r : ℂ) * t) *
          (TauCeti.qTheta q (c₁ * ((r : ℂ) * t)) / TauCeti.qTheta q c₁ -
            TauCeti.qTheta q (c₂ * ((r : ℂ) * t)) / TauCeti.qTheta q c₂) := by
      filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r ⟨hrlo, hrhi⟩
      have hnorm : ‖(r : ℂ) * t‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₀_pos.trans hrlo).le, ht1, mul_one]
      have h1 : ‖q‖ < ‖(r : ℂ) * t‖ := by rw [hnorm]; exact hr₀_gt.trans hrlo
      have h2 : ‖(r : ℂ) * t‖ < 1 := by rw [hnorm]; exact hrhi
      exact hlt1 h1 h2
    have hcont_qθ : ∀ {u : ℂ}, u ≠ 0 → ContinuousAt (TauCeti.qTheta q) u := fun {u} hu ↦
      ((TauCeti.differentiableOn_qTheta hq1).differentiableAt
        (isOpen_compl_singleton.mem_nhds hu)).continuousAt
    have hrhs_lim : Tendsto (fun r : ℝ ↦
        (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q ((r : ℂ) * t) *
          (TauCeti.qTheta q (c₁ * ((r : ℂ) * t)) / TauCeti.qTheta q c₁ -
            TauCeti.qTheta q (c₂ * ((r : ℂ) * t)) / TauCeti.qTheta q c₂))
        (𝓝[<] 1)
        (𝓝 ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q t *
          (TauCeti.qTheta q (c₁ * t) / TauCeti.qTheta q c₁ -
            TauCeti.qTheta q (c₂ * t) / TauCeti.qTheta q c₂))) :=
      (tendsto_const_nhds.div ((hcont_qθ htne).tendsto.comp hrt)
        (hθ_ne_ann hqt htq ht_ne_one)).mul
        ((((hcont_qθ (mul_ne_zero hc₁ htne)).tendsto.comp (hrt.const_mul c₁)).div_const _).sub
          (((hcont_qθ (mul_ne_zero hc₂ htne)).tendsto.comp (hrt.const_mul c₂)).div_const _))
    exact tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim
  · have htne : t ≠ 0 := norm_pos_iff.mp (by linarith)
    have ht0 : 0 < ‖t‖ := by linarith
    have htinv_gt : ‖q‖ < ‖t⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hq0 ht0]
      exact htq
    have htinv_lt : ‖t⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ht1
    have hcinv : ∀ {c : ℂ}, c ≠ 0 → (∀ n : ℤ, 1 - c * q ^ n ≠ 0) →
        ∀ n : ℤ, 1 - c⁻¹ * q ^ n ≠ 0 := fun {c} hc hcq n h0 ↦ hcq (-n) <| by
      have h1 : c⁻¹ * q ^ n = 1 := (sub_eq_zero.mp h0).symm
      rw [zpow_neg, show c * (q ^ n)⁻¹ = 1 by
        have hqn : q ^ n ≠ 0 := zpow_ne_zero n hqne
        field_simp [hc, hqn] at h1 ⊢; exact h1.symm, sub_self]
    have hsub := ((hasSum_jordan_kronecker hq0 htinv_gt htinv_lt (inv_ne_zero hc₁)
      (hcinv hc₁ hc₁q)).sub (hasSum_jordan_kronecker hq0 htinv_gt htinv_lt (inv_ne_zero hc₂)
      (hcinv hc₂ hc₂q))).tsum_eq
    have hreindex : (∑' n : ℤ, t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)) =
        -(∑' n : ℤ, (t⁻¹ ^ n / (1 - c₁⁻¹ * q ^ n) - t⁻¹ ^ n / (1 - c₂⁻¹ * q ^ n))) := by
      rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹)),
        ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      simp only [Equiv.neg_apply, zpow_neg, inv_zpow']
      have hflip : ∀ {c : ℂ}, c ≠ 0 → 1 - c * (q ^ n)⁻¹ ≠ 0 → 1 - c⁻¹ * q ^ n ≠ 0 →
          (1 - c * (q ^ n)⁻¹)⁻¹ = 1 - (1 - c⁻¹ * q ^ n)⁻¹ := fun {c} hc ha hb ↦ by
        have hqn : q ^ n ≠ 0 := zpow_ne_zero n hqne
        have hcqn : c - q ^ n ≠ 0 := fun h ↦ hb <| by
          rw [show q ^ n = c from (sub_eq_zero.mp h).symm, inv_mul_cancel₀ hc, sub_self]
        refine inv_eq_of_mul_eq_one_right ?_
        have h1 : 1 - c⁻¹ * q ^ n = (c - q ^ n) / c := by field_simp [hc]
        have h2 : 1 - c * (q ^ n)⁻¹ = (q ^ n - c) / q ^ n := by field_simp [hqn]
        rw [h1, h2]
        field_simp [hc, hqn, hcqn]; ring
      rw [hflip hc₁ (by simpa [zpow_neg] using hc₁q (-n)) (hcinv hc₁ hc₁q n),
        hflip hc₂ (by simpa [zpow_neg] using hc₂q (-n)) (hcinv hc₂ hc₂q n)]
      ring
    rw [hreindex, hsub, ← mul_inv, ← mul_inv,
      JacobiTheta.qTheta_inv q (mul_ne_zero hc₁ htne),
      JacobiTheta.qTheta_inv q (mul_ne_zero hc₂ htne),
      JacobiTheta.qTheta_inv q hc₁, JacobiTheta.qTheta_inv q hc₂,
      JacobiTheta.qTheta_inv q htne]
    have hθt := hθ_ne_ann hqt htq ht_ne_one
    have hθc₁ : TauCeti.qTheta q c₁ ≠ 0 := TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      hc₁q (-k) (by rw [hk, ← zpow_add₀ hqne, add_neg_cancel, zpow_zero, sub_self])
    have hθc₂ : TauCeti.qTheta q c₂ ≠ 0 := TauCeti.qTheta_ne_zero hq1 fun k hk ↦
      hc₂q (-k) (by rw [hk, ← zpow_add₀ hqne, add_neg_cancel, zpow_zero, sub_self])
    field_simp [hc₁, hc₂, htne, hθt, hθc₁, hθc₂]; ring

/-- **Bilateral difference corollary of the Jordan–Kronecker identity (`tsum` form)**:
for $0 < \lVert q \rVert < 1$, $\lVert q \rVert < \lVert t \rVert < \lVert q \rVert^{-1}$ with
$t \neq 1$, and $c_1, c_2 \in \mathbb{C}^\times$ with $1 - c_i q^n \neq 0$ for all
$n \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} t^n \left(\frac{1}{1 - c_1 q^n} - \frac{1}{1 - c_2 q^n}\right) =
  \frac{\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)^2}{\theta_q(t)}
  \left(\frac{\theta_q(c_1 t)}{\theta_q(c_1)} - \frac{\theta_q(c_2 t)}{\theta_q(c_2)}\right).$$ -/
theorem tsum_jordan_kronecker_sub {q t c₁ c₂ : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hqt : ‖q‖ < ‖t‖) (htq : ‖t‖ < ‖q‖⁻¹) (ht_ne_one : t ≠ 1) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc₁q : ∀ n : ℤ, 1 - c₁ * q ^ n ≠ 0) (hc₂q : ∀ n : ℤ, 1 - c₂ * q ^ n ≠ 0) :
    ∑' n : ℤ, t ^ n * ((1 - c₁ * q ^ n)⁻¹ - (1 - c₂ * q ^ n)⁻¹) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2 / TauCeti.qTheta q t *
        (TauCeti.qTheta q (c₁ * t) / TauCeti.qTheta q c₁ -
          TauCeti.qTheta q (c₂ * t) / TauCeti.qTheta q c₂) :=
  (hasSum_jordan_kronecker_sub hq0 hq1 hqt htq ht_ne_one hc₁ hc₂ hc₁q hc₂q).tsum_eq

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for the Jordan–Kronecker identity at $(q, t, c) = (1/4, 1/2, -1)$:
$\sum_{n \in \mathbb{Z}} (1/2)^n / (1 + (1/4)^n) \neq 0$. -/
theorem tsum_jordan_kronecker_one_fourth_one_half_neg_one_ne_zero :
    (∑' n : ℤ, (1 / 2 : ℂ) ^ n / (1 - (-1 : ℂ) * (1 / 4 : ℂ) ^ n)) ≠ 0 := by
  have hcast_q : ∀ k : ℤ, ((1 / 4 : ℂ) ^ k) = (((1 / 4 : ℝ) ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [Complex.ofReal_zpow]; norm_num
  have hcq : ∀ n : ℤ, 1 - (-1 : ℂ) * (1 / 4 : ℂ) ^ n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [hcast_q n] at hre
    simp only [sub_re, one_re, neg_mul, one_mul, neg_re, ofReal_re, zero_re] at hre
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 4) n]
  rw [tsum_jordan_kronecker (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcq]
  have hq1 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hneg_ne : ∀ {w : ℂ}, w.re < 0 → TauCeti.qTheta (1 / 4 : ℂ) w ≠ 0 := fun {w} hw ↦
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ by
      have hre := congrArg Complex.re hk; rw [hcast_q k, ofReal_re] at hre
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]
  have hden2 : TauCeti.qTheta (1 / 4 : ℂ) (1 / 2 : ℂ) ≠ 0 :=
    TauCeti.qTheta_ne_zero hq1 fun k hk ↦ by
      have hn := congrArg norm hk; rw [norm_zpow] at hn; norm_num at hn
      rcases lt_or_ge k 1 with hlt | hge
      · have hge1 : (1 : ℝ) ≤ (4⁻¹ : ℝ) ^ k := by
          rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow, inv_inv]
          exact one_le_pow₀ (by norm_num)
        linarith
      · have hle : (4⁻¹ : ℝ) ^ k ≤ 4⁻¹ := by
          rw [show k = (k.toNat : ℤ) by omega, zpow_natCast]
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_eq (pow_one _)
        linarith
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hq1))
    (hneg_ne (by norm_num))) (mul_ne_zero (hneg_ne (by norm_num)) hden2)

/-- Boundary sharpness of $\lVert t \rVert < 1$ in the Jordan–Kronecker identity: at $t = 1$,
$q = 1/2$, $c = -1$, the bilateral Lambert series $\sum_{n \in \mathbb{Z}} 1 / (1 + (1/2)^n)$ is
not summable. -/
theorem not_summable_jordan_kronecker_one :
    ¬ Summable fun n : ℤ ↦ (1 : ℂ) ^ n / (1 - (-1 : ℂ) * (1 / 2 : ℂ) ^ n) := by
  intro hsum
  have hnat : Summable fun k : ℕ ↦ (1 : ℂ) / (1 + (1 / 2 : ℂ) ^ k) :=
    (hsum.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h).congr fun k ↦ by
      simp [sub_eq_add_neg]
  have hlim : Tendsto (fun k : ℕ ↦ (1 : ℂ) / (1 + (1 / 2 : ℂ) ^ k)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℂ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℂ))).add hpow).inv₀ (by norm_num)
  exact one_ne_zero (tendsto_nhds_unique hlim hnat.tendsto_atTop_zero)

/-- Sharpness of $c \neq 0$ in the Jordan–Kronecker identity: at $(q, t, c) = (1/4, 1/2, 0)$, the
bilateral series $\sum_{n \in \mathbb{Z}} (1/2)^n / (1 - 0 \cdot (1/4)^n)$ is not summable. -/
theorem not_summable_jordan_kronecker_zero_c :
    ¬ Summable fun n : ℤ ↦ (1 / 2 : ℂ) ^ n / (1 - (0 : ℂ) * (1 / 4 : ℂ) ^ n) := by
  intro hsum
  have hneg : Summable fun k : ℕ ↦ (2 : ℂ) ^ k :=
    (hsum.comp_injective (i := fun k : ℕ ↦ -(k : ℤ))
      fun _ _ h ↦ by dsimp only at h; omega).congr fun k ↦ by
      simp only [Function.comp_apply, zero_mul, sub_zero, div_one, zpow_neg, zpow_natCast, one_div,
        inv_pow, inv_inv]
  have htend : Tendsto (fun k : ℕ ↦ ‖(2 : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hneg.tendsto_atTop_zero.norm
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ‖(2 : ℂ) ^ k‖ := fun k ↦ by
    rw [norm_pow]; norm_num; exact one_le_pow₀ (by norm_num)
  linarith [ge_of_tendsto htend (Eventually.of_forall hge)]

end Complex

end
