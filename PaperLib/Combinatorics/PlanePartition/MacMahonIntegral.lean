module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MacMahon Log-Generating Function and Circle Integral for Plane Partitions

This module develops the analytic machinery underlying the saddle-point (circle-method) analysis
of the plane partition counting function $pp(n) = \mathrm{card}\{\pi : \mathrm{volume}(\pi) = n\}$.
Working strictly under standard Lean axioms, it defines the complex MacMahon log-generating
function
$$F(z) = \sum_{k=1}^{\infty} (-k) \log(1 - e^{-k z})$$
on the right half-plane $\mathrm{Re}(z) > 0$, proves the Cauchy/Fourier circle integral
representation
$$pp(n) = \frac{1}{2\pi} \int_{-\pi}^{\pi} \exp\bigl(n(t + i\theta) + F(t +
i\theta)\bigr)\,d\theta$$
for every $t > 0$, establishes a global cubic Taylor approximation in $\theta$ along
$\mathrm{Re}(z) = t$ controlled by the real derivative series $g_1(t), g_2(t), g_3(t)$, derives
asymptotic expansions and explicit bounds for $g_1, g_2, g_3$ in terms of $\zeta(3)$, and proves
an explicit minor-arc exponential decay bound for $|\theta| \in [t^{7/4}, \pi]$.

## Main declarations

- `PlanePartition.macMahonLogC`, `PlanePartition.macMahonLogC_def`,
  `PlanePartition.macMahonLogC_ofReal`, `PlanePartition.cexp_macMahonLogC_eq_tprod`: complex
  MacMahon log-generating function, real-axis specialization, and product identity.
- `PlanePartition.natCard_volume_eq_integral`: Fourier/Cauchy circle integral formula for $pp(n)$.
- `PlanePartition.macMahonD1`, `PlanePartition.macMahonD2`, `PlanePartition.macMahonD3` (and
  `_def` lemmas): real derivative series along $\mathrm{Re}(z) = t > 0$.
- `PlanePartition.norm_macMahonLogC_taylor_sub_le`: global cubic Taylor remainder bound in $\theta$.
- `PlanePartition.exists_abs_macMahonD1_add_le`, `PlanePartition.exists_abs_macMahonD2_sub_le`,
  `PlanePartition.macMahonD2_pos`, `PlanePartition.macMahonD3_le`: asymptotics, positivity, and
  explicit upper bound for the derivative series.
- `PlanePartition.norm_cexp_macMahonLogC_sub_le`,
  `PlanePartition.norm_cexp_macMahonLogC_minor_arc_le`: pointwise and minor-arc exponential decay
  bounds.
-/

public section

namespace PlanePartition

/-! ### Definitions -/

/-- The complex MacMahon log-generating function
$$F(z) = \sum_{k=0}^{\infty} -(k + 1) \log\bigl(1 - e^{-(k + 1)z}\bigr)$$
for plane partitions. -/
noncomputable def macMahonLogC (z : ℂ) : ℂ :=
  ∑' k : ℕ, -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z))

/-- Unfolding identity for `PlanePartition.macMahonLogC`. -/
theorem macMahonLogC_def (z : ℂ) :
    macMahonLogC z =
      ∑' k : ℕ, -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z)) := by
  rfl

/-- The first real derivative series of the MacMahon log-generating function along
$\mathrm{Re}(z) = t > 0$:
$$g_1(t) = -\sum_{m=1}^{\infty} \frac{e^{-mt}(1 + e^{-mt})}{(1 - e^{-mt})^3}.$$ -/
noncomputable def macMahonD1 (t : ℝ) : ℝ :=
  -∑' m : ℕ, Real.exp (-((m + 1 : ℝ)) * t) * (1 + Real.exp (-((m + 1 : ℝ)) * t)) /
    (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 3

/-- Unfolding identity for `PlanePartition.macMahonD1`. -/
theorem macMahonD1_def (t : ℝ) :
    macMahonD1 t =
      -∑' m : ℕ, Real.exp (-((m + 1 : ℝ)) * t) * (1 + Real.exp (-((m + 1 : ℝ)) * t)) /
        (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 3 := by
  rfl

/-- The second real derivative series of the MacMahon log-generating function along
$\mathrm{Re}(z) = t > 0$:
$$g_2(t) = \sum_{m=1}^{\infty} m \frac{e^{-mt}(1 + 4e^{-mt} + e^{-2mt})}{(1 - e^{-mt})^4}.$$ -/
noncomputable def macMahonD2 (t : ℝ) : ℝ :=
  ∑' m : ℕ, (m + 1 : ℝ) *
    (Real.exp (-((m + 1 : ℝ)) * t) *
      (1 + 4 * Real.exp (-((m + 1 : ℝ)) * t) + Real.exp (-2 * ((m + 1 : ℝ)) * t)) /
      (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 4)

/-- Unfolding identity for `PlanePartition.macMahonD2`. -/
theorem macMahonD2_def (t : ℝ) :
    macMahonD2 t =
      ∑' m : ℕ, (m + 1 : ℝ) *
        (Real.exp (-((m + 1 : ℝ)) * t) *
          (1 + 4 * Real.exp (-((m + 1 : ℝ)) * t) + Real.exp (-2 * ((m + 1 : ℝ)) * t)) /
          (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 4) := by
  rfl

/-- The third real derivative bound series of the MacMahon log-generating function along
$\mathrm{Re}(z) = t > 0$:
$$g_3(t) = \sum_{m=1}^{\infty} m^2
  \frac{e^{-mt}(1 + 11e^{-mt} + 11e^{-2mt} + e^{-3mt})}{(1 - e^{-mt})^5}.$$ -/
noncomputable def macMahonD3 (t : ℝ) : ℝ :=
  ∑' m : ℕ, (m + 1 : ℝ) ^ 2 *
    (Real.exp (-((m + 1 : ℝ)) * t) *
      (1 + 11 * Real.exp (-((m + 1 : ℝ)) * t) + 11 * Real.exp (-2 * ((m + 1 : ℝ)) * t) +
        Real.exp (-3 * ((m + 1 : ℝ)) * t)) /
      (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 5)

/-- Unfolding identity for `PlanePartition.macMahonD3`. -/
theorem macMahonD3_def (t : ℝ) :
    macMahonD3 t =
      ∑' m : ℕ, (m + 1 : ℝ) ^ 2 *
        (Real.exp (-((m + 1 : ℝ)) * t) *
          (1 + 11 * Real.exp (-((m + 1 : ℝ)) * t) + 11 * Real.exp (-2 * ((m + 1 : ℝ)) * t) +
            Real.exp (-3 * ((m + 1 : ℝ)) * t)) /
          (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 5) := by
  rfl

/-! ### Private Helpers: Geometric Derivative Series and Double Sums -/

private lemma tsum_prod_swap {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) = ∑' m : ℕ, ∑' k : ℕ, f (k, m) := by
  have hswap : Summable (fun p : ℕ × ℕ ↦ f (Equiv.prodComm ℕ ℕ p)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  exact hswap.tsum_prod' (fun m ↦ hswap.comp_injective (Prod.mk_right_injective m))

private lemma summable_succ_pow_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (p : ℕ) {w : 𝕜} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : 𝕜) ^ p * w ^ (k + 1)) := by
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ p) * ‖w‖ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by simpa using hw)
  have h2 := (summable_nat_add_iff 1).mpr h1
  refine Summable.of_norm_bounded h2 fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_pow, show (k + 1 : 𝕜) = ((k + 1 : ℕ) : 𝕜) by push_cast; rfl]
  have hle : ‖((k + 1 : ℕ) : 𝕜)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa using Nat.norm_cast_le (α := 𝕜) (k + 1)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle p)
    (pow_nonneg (norm_nonneg _) _)

private lemma tsum_pow_succ_eq {𝕜 : Type*} [NormedField 𝕜]
    {w : 𝕜} (hw : ‖w‖ < 1) :
    (∑' k : ℕ, w ^ (k + 1)) = w / (1 - w) := by
  rw [show (fun k : ℕ ↦ w ^ (k + 1)) = fun k ↦ w * w ^ k by ext k; ring,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hw, div_eq_mul_inv]

private lemma one_sub_mul_tsum_succ_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (p : ℕ) {w : 𝕜} (hw : ‖w‖ < 1) :
    (1 - w) * (∑' k : ℕ, (k + 1 : 𝕜) ^ p * w ^ (k + 1)) =
      w + w * ∑' k : ℕ, ((k + 2 : 𝕜) ^ p - (k + 1 : 𝕜) ^ p) * w ^ (k + 1) := by
  have hs := summable_succ_pow_mul_pow p hw
  have hs1 : Summable (fun k : ℕ ↦ (k + 2 : 𝕜) ^ p * w ^ (k + 1)) := by
    by_cases hw0 : w = 0
    · subst hw0; simp [summable_zero]
    · refine (((summable_nat_add_iff 1).mpr hs).mul_left w⁻¹).congr fun k ↦ ?_
      push_cast; field_simp [hw0]; ring
  have hsplit :
      (∑' k : ℕ, (k + 1 : 𝕜) ^ p * w ^ (k + 1)) =
        w + w * ∑' k : ℕ, (k + 2 : 𝕜) ^ p * w ^ (k + 1) := by
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_pow, pow_one, one_mul]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; push_cast; ring
  rw [sub_mul, one_mul]
  nth_rw 1 [hsplit]
  rw [add_sub_assoc, ← mul_sub, ← hs1.tsum_sub hs]
  exact congrArg (w + w * ·) (tsum_congr fun k ↦ by ring)

private lemma tsum_succ_mul_pow_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {w : 𝕜} (hw : ‖w‖ < 1) :
    (∑' k : ℕ, (k + 1 : 𝕜) * w ^ (k + 1)) = w / (1 - w) ^ 2 := by
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hw)
  have h := one_sub_mul_tsum_succ_pow 1 hw
  simp only [pow_one, add_sub_add_left_eq_sub] at h
  have h1 : (∑' k : ℕ, ((2 : 𝕜) - 1) * w ^ (k + 1)) = w / (1 - w) := by
    convert tsum_pow_succ_eq hw using 2; ring
  rw [h1] at h
  apply mul_left_cancel₀ hne; rw [h]; field_simp [hne]; ring

private lemma tsum_succ_sq_mul_pow_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) ^ 2 * r ^ (k + 1)) = r * (1 + r) / (1 - r) ^ 3 := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hne : 1 - r ≠ 0 := by linarith
  have h := one_sub_mul_tsum_succ_pow 2 hnorm
  have h0 : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by simpa using summable_succ_pow_mul_pow 0 hnorm
  have h1 : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * r ^ (k + 1)) := by
    simpa using summable_succ_pow_mul_pow 1 hnorm
  have hsum :
      (∑' k : ℕ, ((k + 2 : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2) * r ^ (k + 1)) =
        2 * (∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1)) + ∑' k : ℕ, r ^ (k + 1) := by
    rw [← tsum_mul_left, ← (h1.mul_left 2).tsum_add h0]; refine tsum_congr fun k ↦ ?_; ring
  rw [hsum, tsum_succ_mul_pow_eq hnorm, tsum_pow_succ_eq hnorm] at h
  apply mul_left_cancel₀ hne; rw [h]; field_simp [hne]; ring

private lemma tsum_succ_cube_mul_pow_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) ^ 3 * r ^ (k + 1)) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hne : 1 - r ≠ 0 := by linarith
  have h := one_sub_mul_tsum_succ_pow 3 hnorm
  have h0 : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by simpa using summable_succ_pow_mul_pow 0 hnorm
  have h1 : Summable (fun k : ℕ ↦ 3 * ((k + 1 : ℝ) * r ^ (k + 1))) := by
    simpa using (summable_succ_pow_mul_pow 1 hnorm).mul_left 3
  have h2 := (summable_succ_pow_mul_pow 2 hnorm).mul_left 3
  have hsum :
      (∑' k : ℕ, ((k + 2 : ℝ) ^ 3 - (k + 1 : ℝ) ^ 3) * r ^ (k + 1)) =
        3 * (∑' k : ℕ, (k + 1 : ℝ) ^ 2 * r ^ (k + 1)) +
        3 * (∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1)) + ∑' k : ℕ, r ^ (k + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_add h1, ← (h2.add h1).tsum_add h0]
    refine tsum_congr fun k ↦ ?_; ring
  rw [hsum, tsum_succ_sq_mul_pow_eq hr0 hr1, tsum_succ_mul_pow_eq hnorm,
    tsum_pow_succ_eq hnorm] at h
  apply mul_left_cancel₀ hne; rw [h]; field_simp [hne]; ring

private lemma tsum_succ_pow_four_mul_pow_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) ^ 4 * r ^ (k + 1)) =
      r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5 := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hne : 1 - r ≠ 0 := by linarith
  have h := one_sub_mul_tsum_succ_pow 4 hnorm
  have h0 : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by simpa using summable_succ_pow_mul_pow 0 hnorm
  have h1 : Summable (fun k : ℕ ↦ 4 * ((k + 1 : ℝ) * r ^ (k + 1))) := by
    simpa using (summable_succ_pow_mul_pow 1 hnorm).mul_left 4
  have h2 := (summable_succ_pow_mul_pow 2 hnorm).mul_left 6
  have h3 := (summable_succ_pow_mul_pow 3 hnorm).mul_left 4
  have hsum :
      (∑' k : ℕ, ((k + 2 : ℝ) ^ 4 - (k + 1 : ℝ) ^ 4) * r ^ (k + 1)) =
        4 * (∑' k : ℕ, (k + 1 : ℝ) ^ 3 * r ^ (k + 1)) +
        6 * (∑' k : ℕ, (k + 1 : ℝ) ^ 2 * r ^ (k + 1)) +
        4 * (∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1)) + ∑' k : ℕ, r ^ (k + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← h3.tsum_add h2, ← (h3.add h2).tsum_add h1, ← ((h3.add h2).add h1).tsum_add h0]
    refine tsum_congr fun k ↦ ?_; ring
  rw [hsum, tsum_succ_cube_mul_pow_eq hr0 hr1, tsum_succ_sq_mul_pow_eq hr0 hr1,
    tsum_succ_mul_pow_eq hnorm, tsum_pow_succ_eq hnorm] at h
  apply mul_left_cancel₀ hne; rw [h]; field_simp [hne]; ring

private lemma summable_prod_pow_mul_pow (a b : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ a * (p.2 + 1 : ℝ) ^ b * r ^ ((p.1 + 1) * (p.2 + 1))) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have ha := summable_succ_pow_mul_pow a hnorm
  have hb : Summable (fun m : ℕ ↦ (m + 1 : ℝ) ^ b * r ^ m) := by
    by_cases hr : r = 0
    · subst hr
      exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hm)]
    · refine ((summable_succ_pow_mul_pow b hnorm).mul_left r⁻¹).congr fun m ↦ ?_
      rw [pow_succ]; field_simp [hr]
  have hprod := Summable.mul_of_nonneg ha hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
  have hle : (p.1 + 1) + p.2 ≤ (p.1 + 1) * (p.2 + 1) := by
    have : (p.1 + 1) * (p.2 + 1) = p.1 * p.2 + (p.1 + 1) + p.2 := by ring
    omega
  calc
    (p.1 + 1 : ℝ) ^ a * (p.2 + 1 : ℝ) ^ b * r ^ ((p.1 + 1) * (p.2 + 1))
      ≤ (p.1 + 1 : ℝ) ^ a * (p.2 + 1 : ℝ) ^ b * r ^ ((p.1 + 1) + p.2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hle) (by positivity)
    _ = ((p.1 + 1 : ℝ) ^ a * r ^ (p.1 + 1)) * ((p.2 + 1 : ℝ) ^ b * r ^ p.2) := by
        rw [pow_add]; ring

private lemma norm_cexp_neg_nat_mul {z : ℂ} (n : ℕ) :
    ‖Complex.exp (-((n : ℂ)) * z)‖ = Real.exp (-z.re) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul]; congr 1; simp [Complex.mul_re]

private lemma summable_macMahon_double {z : ℂ} (hz : 0 < z.re) :
    Summable (fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
        Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * z)) := by
  have hr1 : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_norm_bounded (summable_prod_pow_mul_pow 1 0 (Real.exp_pos _).le hr1) fun p ↦ ?_
  rw [norm_mul, norm_div, norm_cexp_neg_nat_mul]
  have h1 : ‖(p.1 + 1 : ℂ)‖ = (p.1 + 1 : ℝ) := by
    rw [show (p.1 + 1 : ℂ) = ((p.1 + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  have h2 : ‖(p.2 + 1 : ℂ)‖ = (p.2 + 1 : ℝ) := by
    rw [show (p.2 + 1 : ℂ) = ((p.2 + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [h1, h2, pow_one, pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by linarith)) (by positivity)

private lemma macMahonLogC_term_eq_tsum {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z)) =
      ∑' m : ℕ, ((k + 1 : ℂ) / (m + 1 : ℂ)) *
        Complex.exp (-(((k + 1) * (m + 1) : ℕ) : ℂ) * z) := by
  have hw : ‖Complex.exp (-((k + 1 : ℂ)) * z)‖ < 1 := by
    have hnorm := norm_cexp_neg_nat_mul (z := z) (k + 1)
    push_cast at hnorm; rw [hnorm]
    exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      (Nat.succ_ne_zero k)
  rw [show -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z)) =
      (k + 1 : ℂ) * (-Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z))) by ring,
    ← (Complex.hasSum_taylorSeries_neg_log' hw).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← Complex.exp_natCast_mul,
    show (m + 1 : ℕ) * (-((k + 1 : ℂ)) * z) = -(((k + 1) * (m + 1) : ℕ) : ℂ) * z by
      push_cast; ring]
  ring

private lemma macMahonLogC_eq_tsum_prod {z : ℂ} (hz : 0 < z.re) :
    macMahonLogC z =
      ∑' p : ℕ × ℕ, ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
        Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * z) := by
  have hs := summable_macMahon_double hz
  rw [hs.tsum_prod' (fun k ↦ hs.comp_injective (Prod.mk_right_injective k)), macMahonLogC_def]
  exact tsum_congr fun k ↦ macMahonLogC_term_eq_tsum hz k

private lemma summable_macMahonLogC_terms {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ ↦
      -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z))) :=
  (summable_macMahon_double hz).prod.congr fun k ↦ (macMahonLogC_term_eq_tsum hz k).symm

/-! ### Part 1: Real-Axis Specialization, Product Identity, and Circle Integral -/

/-- On the positive real axis $z = t > 0$, the complex MacMahon log-generating function coincides
with the real series $\sum_{k=0}^{\infty} -(k + 1) \log(1 - e^{-(k + 1)t})$. -/
theorem macMahonLogC_ofReal {t : ℝ} (ht : 0 < t) :
    macMahonLogC (t : ℂ) =
      ((∑' k : ℕ, -((k + 1 : ℝ)) * Real.log (1 - Real.exp (-((k + 1 : ℝ)) * t)) : ℝ) : ℂ) := by
  rw [macMahonLogC_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  have hpos : 0 < 1 - Real.exp (-((k + 1 : ℝ)) * t) := by
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -((k + 1 : ℝ)) * t < 0)]
  have harg : (1 : ℂ) - Complex.exp (-((k + 1 : ℂ)) * (t : ℂ)) =
      ((1 - Real.exp (-((k + 1 : ℝ)) * t) : ℝ) : ℂ) := by
    rw [show -((k + 1 : ℂ)) * (t : ℂ) = ((-((k + 1 : ℝ)) * t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; rfl
  rw [harg, ← Complex.ofReal_log hpos.le]; push_cast; ring

/-- On the positive real axis $z = t > 0$, the complex MacMahon log-generating function has
vanishing imaginary part. -/
@[simp] theorem im_macMahonLogC_ofReal {t : ℝ} (ht : 0 < t) :
    (macMahonLogC (t : ℂ)).im = 0 := by
  rw [macMahonLogC_ofReal ht, Complex.ofReal_im]

/-- Periodicity of `PlanePartition.macMahonLogC` under translation by $2\pi i$. -/
@[simp] theorem macMahonLogC_add_two_pi_mul_I (z : ℂ) :
    macMahonLogC (z + 2 * (Real.pi : ℂ) * Complex.I) = macMahonLogC z := by
  rw [macMahonLogC_def, macMahonLogC_def]
  refine tsum_congr fun k ↦ ?_
  have hper : Complex.exp (-((k + 1 : ℂ)) * (z + 2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.exp (-((k + 1 : ℂ)) * z) := by
    rw [show -((k + 1 : ℂ)) * (z + 2 * (Real.pi : ℂ) * Complex.I) =
        -((k + 1 : ℂ)) * z + ((-(k + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]

/-- Exponential product identity: for $\mathrm{Re}(z) > 0$,
$$\exp(F(z)) = \prod_{k=0}^{\infty} \bigl((1 - (e^{-z})^{k + 1})^{k + 1}\bigr)^{-1}.$$ -/
theorem cexp_macMahonLogC_eq_tprod {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (macMahonLogC z) =
      ∏' k : ℕ, ((1 - (Complex.exp (-z)) ^ (k + 1)) ^ (k + 1))⁻¹ := by
  have hs := summable_macMahonLogC_terms hz
  have hhas : HasProd (fun k : ℕ ↦
      Complex.exp (-((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z))))
      (Complex.exp (macMahonLogC z)) := by
    rw [macMahonLogC_def, HasProd]
    exact ((Complex.continuous_exp.continuousAt.tendsto).comp hs.hasSum).congr fun s ↦ by
      simp [Complex.exp_sum]
  rw [← hhas.tprod_eq]
  refine tprod_congr fun k ↦ ?_
  have hpow : (Complex.exp (-z)) ^ (k + 1) = Complex.exp (-((k + 1 : ℂ)) * z) := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  rw [hpow]
  have hne : 1 - Complex.exp (-((k + 1 : ℂ)) * z) ≠ 0 := by
    intro h0
    have hnorm := norm_cexp_neg_nat_mul (z := z) (k + 1)
    push_cast at hnorm
    have hlt : ‖Complex.exp (-((k + 1 : ℂ)) * z)‖ < 1 := by
      rw [hnorm]
      exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
        (Nat.succ_ne_zero k)
    have heq : Complex.exp (-((k + 1 : ℂ)) * z) = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt; exact lt_irrefl _ hlt
  rw [show -((k + 1 : ℂ)) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z)) =
      -(((k + 1 : ℕ) : ℂ) * Complex.log (1 - Complex.exp (-((k + 1 : ℂ)) * z))) by
        push_cast; ring,
    Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log hne]

private lemma integral_cexp_int_mul_I (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]; push_cast; ring
  · have hm' : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦
      Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * (x : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_assoc] using this
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hm'] at h2
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_neg]
    have hper : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * (-(Real.pi : ℂ)) * Complex.I) := by
      rw [show (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m : ℂ) * (-(Real.pi : ℂ)) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Fourier/Cauchy circle integral representation of the plane partition count $pp(n)$: for every
$n \in \mathbb{N}$ and $t > 0$,
$$pp(n) = \frac{1}{2\pi} \int_{-\pi}^{\pi}
  \exp\bigl(n(t + i\theta) + F(t + i\theta)\bigr)\,d\theta.$$ -/
theorem natCard_volume_eq_integral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ((Nat.card {π : PlanePartition // π.volume = n} : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I) +
            macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)) := by
  let F : ℕ → ℝ → ℂ := fun d θ ↦
    ((Nat.card {π : PlanePartition // π.volume = d} : ℝ) : ℂ) *
      Complex.exp (((n : ℤ) - (d : ℤ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I))
  have hpoint : ∀ θ : ℝ,
      Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I) +
        macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)) = ∑' d : ℕ, F d θ := by
    intro θ
    set z : ℂ := (t : ℂ) + (θ : ℂ) * Complex.I
    have hzre : 0 < z.re := by simp [z, ht]
    have hq : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr (by simp [z]; linarith)
    rw [Complex.exp_add, cexp_macMahonLogC_eq_tprod hzre,
      ← Combinatorics.tsum_complex_natCard_planePartition_eq_tprod hq, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    simp only [F, z, Complex.ofReal_natCast]
    rw [← Complex.exp_natCast_mul]
    calc
      Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          ((Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            Complex.exp ((d : ℂ) * -((t : ℂ) + (θ : ℂ) * Complex.I)))
        = (Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            (Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              Complex.exp ((d : ℂ) * -((t : ℂ) + (θ : ℂ) * Complex.I))) := by ring
      _ = (Nat.card {π : PlanePartition // π.volume = d} : ℂ) *
            Complex.exp (((n : ℤ) - (d : ℤ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_int : ∀ d : ℕ,
      MeasureTheory.Integrable (F d)
        (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    fun d ↦ (by simp only [F]; fun_prop : Continuous (F d)).integrableOn_Ioc
  have hF_sum : Summable (fun d : ℕ ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F d θ‖) := by
    have hq : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hbase := (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_id hq).mul_left ((2 * Real.pi) * Real.exp ((n : ℝ) * t))
    refine hbase.congr fun d ↦ ?_
    have hnorm_d : ∀ θ : ℝ, ‖F d θ‖ =
        (Nat.card {π : PlanePartition // π.volume = d} : ℝ) *
          Real.exp ((n : ℝ) * t) * (Real.exp (-t)) ^ d := fun θ ↦ by
      simp only [F, norm_mul, Complex.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_exp]
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; simp [Complex.mul_re]; ring
    simp_rw [hnorm_d]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      Combinatorics.weightedPartitionCount_id, norm_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hterm_int : ∀ d : ℕ,
      (∫ θ in (-Real.pi)..Real.pi, F d θ) =
        if d = n then
          ((Nat.card {π : PlanePartition // π.volume = n} : ℝ) : ℂ) * (2 * Real.pi : ℂ)
        else 0 := by
    intro d
    have hfac : ∀ θ : ℝ, F d θ =
        (((Nat.card {π : PlanePartition // π.volume = d} : ℝ) : ℂ) *
          Complex.exp (((n : ℤ) - (d : ℤ) : ℂ) * (t : ℂ))) *
          Complex.exp ((((n : ℤ) - (d : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
      simp only [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hdn : d = n
    · subst hdn; simp
    · have hne : (n : ℤ) - (d : ℤ) ≠ 0 := by omega
      simp [hdn, hne]
  have hmain :
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((n : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I) +
          macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I))) =
        ((Nat.card {π : PlanePartition // π.volume = n} : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
    simp_rw [hpoint, intervalIntegral.integral_of_le hpi]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp_rw [← intervalIntegral.integral_of_le hpi, hterm_int, tsum_ite_eq]
  rw [hmain]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]

/-! ### Part 2: Global Cubic Taylor Approximation Along $\mathrm{Re}(z) = t$ -/

private lemma norm_integral_le_pow {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (hb : ∀ s : ℝ, ‖f s‖ ≤ C * |s| ^ k) (u : ℝ) :
    ‖∫ s in (0 : ℝ)..u, f s‖ ≤ C * |u| ^ (k + 1) / (k + 1 : ℝ) := by
  have hint_norm : Continuous (fun s ↦ ‖f s‖) := hf.norm
  rcases le_total 0 u with hu | hu
  · calc
      ‖∫ s in (0 : ℝ)..u, f s‖ ≤ ∫ s in (0 : ℝ)..u, ‖f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in (0 : ℝ)..u, C * s ^ k :=
        intervalIntegral.integral_mono_on hu (hint_norm.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun s : ℝ ↦ C * s ^ k)).intervalIntegrable _ _) fun s hs ↦ by
            simpa [abs_of_nonneg hs.1] using hb s
      _ = C * |u| ^ (k + 1) / (k + 1 : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg hu]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    calc
      ‖∫ s in u..0, f s‖ ≤ ∫ s in u..0, ‖f s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in u..0, C * (-s) ^ k :=
        intervalIntegral.integral_mono_on hu (hint_norm.intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun s : ℝ ↦ C * (-s) ^ k)).intervalIntegrable _ _) fun s hs ↦
            by simpa [abs_of_nonpos hs.2] using hb s
      _ = C * |u| ^ (k + 1) / (k + 1 : ℝ) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_neg (fun y : ℝ ↦ y ^ k), neg_zero, integral_pow,
          abs_of_nonpos hu]
        ring

private lemma norm_cexp_I_sub_cubic_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 / 6 := by
  let g2 : ℝ → ℂ := fun u ↦ -(Complex.exp ((u : ℂ) * Complex.I) - 1)
  let g1 : ℝ → ℂ := fun u ↦
    Complex.I * (Complex.exp ((u : ℂ) * Complex.I) - 1 - (u : ℂ) * Complex.I)
  let g0 : ℝ → ℂ := fun u ↦
    Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)
  have h1d : ∀ s : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) Complex.I s := fun s ↦ by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
  have hg2_bound : ∀ u : ℝ, ‖g2 u‖ ≤ 1 * |u| ^ 1 := fun u ↦ by
    have hderiv : ∀ s ∈ Set.uIcc 0 u,
        HasDerivAt g2 (-Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ ↦ by
      convert ((h1d s).cexp.sub_const 1).neg using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hg20 : g2 0 = 0 := by simp [g2]
    rw [hg20, sub_zero] at hftc
    rw [← hftc]
    simpa using norm_integral_le_pow (by fun_prop) (C := 1) (k := 0) (fun s ↦ by
      simp [Complex.norm_exp_ofReal_mul_I]) u
  have hg1_bound : ∀ u : ℝ, ‖g1 u‖ ≤ (1 / 2 : ℝ) * |u| ^ 2 := fun u ↦ by
    have hderiv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt g1 (g2 s) s := fun s _ ↦ by
      convert (((h1d s).cexp.sub_const 1).sub (h1d s)).const_mul Complex.I using 1
      simp only [g2]; ring_nf; simp [Complex.I_sq]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous g2).intervalIntegrable _ _)
    have hg10 : g1 0 = 0 := by simp [g1]
    rw [hg10, sub_zero] at hftc
    rw [← hftc]
    have h := norm_integral_le_pow (by fun_prop : Continuous g2) (C := 1) (k := 1) hg2_bound u
    linarith [show (1 : ℝ) * |u| ^ (1 + 1) / (1 + 1 : ℝ) = (1 / 2 : ℝ) * |u| ^ 2 by ring]
  have hderiv0 : ∀ s ∈ Set.uIcc 0 x, HasDerivAt g0 (g1 s) s := fun s _ ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 / 2) (s : ℂ) s := by
      have hr : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) s s := by
        simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          (hasDerivAt_pow 2 s).div_const 2
      simpa [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using hr.ofReal_comp
    convert (h1d s).cexp.sub (((h1d s).const_add (1 : ℂ)).sub hsq) using 1
    simp only [g1]; ring_nf; simp [Complex.I_sq]
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0
    ((by fun_prop : Continuous g1).intervalIntegrable _ _)
  have hg00 : g0 0 = 0 := by simp [g0]
  rw [hg00, sub_zero] at hftc0
  change ‖g0 x‖ ≤ |x| ^ 3 / 6
  rw [← hftc0]
  have h := norm_integral_le_pow (by fun_prop : Continuous g1) (C := 1 / 2) (k := 2) hg1_bound x
  linarith [show (1 / 2 : ℝ) * |x| ^ (2 + 1) / (2 + 1 : ℝ) = |x| ^ 3 / 6 by ring]

private lemma summable_prod_exp_pow (a b : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ a * (p.2 + 1 : ℝ) ^ b *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_prod_pow_mul_pow a b (Real.exp_pos _).le hr1).congr fun p ↦ ?_
  rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring

private lemma macMahonD1_eq_neg_tsum_prod {t : ℝ} (ht : 0 < t) :
    macMahonD1 t =
      -∑' p : ℕ × ℕ, (p.1 + 1 : ℝ) ^ 2 * Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ 2 * Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
    simpa using summable_prod_exp_pow 2 0 ht
  rw [tsum_prod_swap hs, macMahonD1_def]
  congr 1; refine tsum_congr fun m ↦ ?_
  have hrm1 : Real.exp (-((m + 1 : ℝ)) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [← tsum_succ_sq_mul_pow_eq (Real.exp_pos _).le hrm1]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring

private lemma macMahonD2_eq_tsum_prod {t : ℝ} (ht : 0 < t) :
    macMahonD2 t =
      ∑' p : ℕ × ℕ, (p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) := by
  have hs : Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
    simpa using summable_prod_exp_pow 3 1 ht
  rw [tsum_prod_swap hs, macMahonD2_def]
  refine tsum_congr fun m ↦ ?_
  have hrm1 : Real.exp (-((m + 1 : ℝ)) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-2 * ((m + 1 : ℝ)) * t) = Real.exp (-((m + 1 : ℝ)) * t) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2, ← tsum_succ_cube_mul_pow_eq (Real.exp_pos _).le hrm1, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_natCast_mul,
    show (k + 1 : ℕ) * (-((m + 1 : ℝ)) * t) = -(((k + 1) * (m + 1) : ℕ) : ℝ) * t by
      push_cast; ring]
  ring

private lemma macMahonD3_eq_tsum_prod {t : ℝ} (ht : 0 < t) :
    macMahonD3 t =
      ∑' p : ℕ × ℕ, (p.1 + 1 : ℝ) ^ 4 * (p.2 + 1 : ℝ) ^ 2 *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) := by
  rw [tsum_prod_swap (summable_prod_exp_pow 4 2 ht), macMahonD3_def]
  refine tsum_congr fun m ↦ ?_
  have hrm1 : Real.exp (-((m + 1 : ℝ)) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-2 * ((m + 1 : ℝ)) * t) = Real.exp (-((m + 1 : ℝ)) * t) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-3 * ((m + 1 : ℝ)) * t) = Real.exp (-((m + 1 : ℝ)) * t) ^ 3 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2, h3, ← tsum_succ_pow_four_mul_pow_eq (Real.exp_pos _).le hrm1, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.exp_natCast_mul,
    show (k + 1 : ℕ) * (-((m + 1 : ℝ)) * t) = -(((k + 1) * (m + 1) : ℕ) : ℝ) * t by
      push_cast; ring]
  ring

/-- Global cubic Taylor approximation of $F(t + i\theta)$ in $\theta$ along
$\mathrm{Re}(z) = t > 0$:
$$\|F(t + i\theta) - (F(t) + i\theta g_1(t) - \tfrac{\theta^2}{2} g_2(t))\|
  \le \frac{|\theta|^3}{6} g_3(t).$$ -/
theorem norm_macMahonLogC_taylor_sub_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) -
      (macMahonLogC (t : ℂ) + Complex.I * (θ : ℂ) * (macMahonD1 t : ℂ) -
        ((θ : ℂ) ^ 2 / 2) * (macMahonD2 t : ℂ))‖ ≤
      |θ| ^ 3 / 6 * macMahonD3 t := by
  have hz1 : 0 < ((t : ℂ) + (θ : ℂ) * Complex.I).re := by simp [ht]
  have hz0 : 0 < (t : ℂ).re := by simp [ht]
  let c0 : ℕ × ℕ → ℂ := fun p ↦
    ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
      Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * (t : ℂ))
  let c1 : ℕ × ℕ → ℂ := fun p ↦
    ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
      Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I))
  let d1 : ℕ × ℕ → ℂ := fun p ↦
    -Complex.I * (θ : ℂ) *
      (((p.1 + 1 : ℝ) ^ 2 * Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ)
  let d2 : ℕ × ℕ → ℂ := fun p ↦
    ((θ : ℂ) ^ 2 / 2) *
      (((p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ)
  have hs0 : Summable c0 := summable_macMahon_double hz0
  have hs1 : Summable c1 := summable_macMahon_double hz1
  have hsd1_r : Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ 2 * Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) :=
    (summable_prod_exp_pow 2 0 ht).congr fun p ↦ by ring
  have hsd2_r : Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) :=
    (summable_prod_exp_pow 3 1 ht).congr fun p ↦ by ring
  have hsd1 : Summable d1 := (Complex.ofRealCLM.summable hsd1_r).mul_left _
  have hsd2 : Summable d2 := (Complex.ofRealCLM.summable hsd2_r).mul_left _
  have hdiff :
      macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) -
        (macMahonLogC (t : ℂ) + Complex.I * (θ : ℂ) * (macMahonD1 t : ℂ) -
          ((θ : ℂ) ^ 2 / 2) * (macMahonD2 t : ℂ)) =
        ∑' p : ℕ × ℕ, (c1 p - (c0 p + d1 p - d2 p)) := by
    rw [macMahonLogC_eq_tsum_prod hz1, macMahonLogC_eq_tsum_prod hz0,
      macMahonD1_eq_neg_tsum_prod ht, macMahonD2_eq_tsum_prod ht]
    have hD1 : Complex.I * (θ : ℂ) *
        ((-∑' p : ℕ × ℕ, (p.1 + 1 : ℝ) ^ 2 *
          Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, d1 p := by
      rw [Complex.ofReal_neg, mul_neg, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun p ↦ ?_; simp only [d1]; ring
    have hD2 : ((θ : ℂ) ^ 2 / 2) *
        ((∑' p : ℕ × ℕ, (p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
          Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, d2 p := by
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
    rw [hD1, hD2, ← hs0.tsum_add hsd1, ← (hs0.add hsd1).tsum_sub hsd2,
      ← hs1.tsum_sub ((hs0.add hsd1).sub hsd2)]
  rw [hdiff, macMahonD3_eq_tsum_prod ht, ← tsum_mul_left]
  have hterm : ∀ p : ℕ × ℕ,
      ‖c1 p - (c0 p + d1 p - d2 p)‖ ≤
        |θ| ^ 3 / 6 * ((p.1 + 1 : ℝ) ^ 4 * (p.2 + 1 : ℝ) ^ 2 *
          Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
    intro p
    set m : ℕ := (p.1 + 1) * (p.2 + 1)
    set x : ℝ := -((m : ℝ) * θ)
    have hrew :
        c1 p - (c0 p + d1 p - d2 p) =
          (((p.1 + 1 : ℝ) / (p.2 + 1 : ℝ) * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) *
            (Complex.exp ((x : ℂ) * Complex.I) -
              (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)) := by
      have hcexp0 :
          Complex.exp (-((m : ℂ)) * (t : ℂ)) = ((Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hcexp1 :
          Complex.exp (-((m : ℂ)) * ((t : ℂ) + (θ : ℂ) * Complex.I)) =
            ((Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [x]; push_cast; ring
      simp only [c1, c0, d1, d2]
      change ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
          Complex.exp (-((m : ℂ)) * ((t : ℂ) + (θ : ℂ) * Complex.I)) -
        (((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) * Complex.exp (-((m : ℂ)) * (t : ℂ)) +
          -Complex.I * (θ : ℂ) * (((p.1 + 1 : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) -
          (θ : ℂ) ^ 2 / 2 *
            (((p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ)) = _
      rw [hcexp1, hcexp0]
      have hp2 : ((p.2 + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.2
      simp only [x, m]; push_cast; field_simp [hp2]
    rw [hrew, norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hxabs : |x| ^ 3 = (m : ℝ) ^ 3 * |θ| ^ 3 := by
      simp only [x, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), mul_pow]
    calc
      (p.1 + 1 : ℝ) / (p.2 + 1 : ℝ) * Real.exp (-(m : ℝ) * t) *
          ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖
        ≤ (p.1 + 1 : ℝ) / (p.2 + 1 : ℝ) * Real.exp (-(m : ℝ) * t) * (|x| ^ 3 / 6) := by
          gcongr; exact norm_cexp_I_sub_cubic_le x
      _ = |θ| ^ 3 / 6 * ((p.1 + 1 : ℝ) ^ 4 * (p.2 + 1 : ℝ) ^ 2 *
            Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
          rw [hxabs]; simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hp2 : (p.2 + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hp2]
  have hbound_sum := (summable_prod_exp_pow 4 2 ht).mul_left (|θ| ^ 3 / 6)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hbound_sum
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hbound_sum)

/-! ### Part 3: Bounds and Asymptotics for `macMahonD1`, `macMahonD2`, `macMahonD3` -/

private lemma summable_succ_inv_cube : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 3)⁻¹) := by
  refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).congr
    fun m ↦ ?_
  push_cast; rfl

private lemma re_riemannZeta_three_eq_tsum_succ :
    (riemannZeta 3).re = ∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹ := by
  have hz := zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)
  norm_num at hz
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  have hof : riemannZeta 3 = ((∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
    rw [hz, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hof, Complex.ofReal_re, hs.tsum_eq_zero_add]
  simp

private lemma one_sub_exp_neg_ge_half_mul {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h2 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
  have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    have hne : 1 + u ≠ 0 := by linarith
    field_simp [hne]; ring
  have h4 : u / 2 ≤ u / (1 + u) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  linarith

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu : 1 ≤ u) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-u) := by
  have h2 : Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp u])
  linarith

/-- Strict positivity of the second derivative series `PlanePartition.macMahonD2`
for all $t > 0$. -/
theorem macMahonD2_pos {t : ℝ} (ht : 0 < t) : 0 < macMahonD2 t := by
  have hs_prod : Summable (fun p : ℕ × ℕ ↦
      (p.1 + 1 : ℝ) ^ 3 * (p.2 + 1 : ℝ) *
        Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t)) := by
    simpa using summable_prod_exp_pow 3 1 ht
  rw [macMahonD2_eq_tsum_prod ht]
  exact lt_of_lt_of_le (by positivity :
      0 < ((0 : ℕ) + 1 : ℝ) ^ 3 * ((0 : ℕ) + 1 : ℝ) *
        Real.exp (-((((0 : ℕ) + 1) * ((0 : ℕ) + 1) : ℕ) : ℝ) * t))
    (hs_prod.le_tsum (0, 0) fun _ _ ↦ by positivity)

/-- Explicit $O(t^{-5})$ upper bound for the third derivative series `PlanePartition.macMahonD3`:
$$g_3(t) \le \frac{100000\,\zeta(3)}{t^5} \qquad (t > 0).$$ -/
theorem macMahonD3_le {t : ℝ} (ht : 0 < t) :
    macMahonD3 t ≤ 100000 * (riemannZeta 3).re / t ^ 5 := by
  have hpoint : ∀ u : ℝ, 0 < u → u ^ 5 * Real.exp (-u) / (1 - Real.exp (-u)) ^ 5 ≤ 4000 :=
    fun u hu ↦ by
      have hden_pos : 0 < 1 - Real.exp (-u) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]
      rw [div_le_iff₀ (pow_pos hden_pos 5)]
      rcases le_total u 1 with hu1 | hu1
      · have hpow := pow_le_pow_left₀ (by positivity) (one_sub_exp_neg_ge_half_mul hu hu1) 5
        have hexp : Real.exp (-u) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
        have hnum : u ^ 5 * Real.exp (-u) ≤ u ^ 5 := by nlinarith [pow_nonneg hu.le 5]
        have h32 : u ^ 5 ≤ 32 * (u / 2) ^ 5 := by ring_nf; linarith [pow_nonneg hu.le 5]
        nlinarith
      · have hpow := pow_le_pow_left₀ (by norm_num) (one_sub_exp_neg_ge_half hu1) 5
        have hexp5 := Real.pow_div_factorial_le_exp u hu.le 5; norm_num [Nat.factorial] at hexp5
        have hprod : u ^ 5 * Real.exp (-u) ≤ 120 :=
          (mul_le_mul_of_nonneg_right (by linarith : u ^ 5 ≤ 120 * Real.exp u)
            (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; simp)
        nlinarith
  have hbound_sum := summable_succ_inv_cube.mul_left (100000 / t ^ 5)
  have hterm_le : ∀ m : ℕ,
      (m + 1 : ℝ) ^ 2 * (Real.exp (-((m + 1 : ℝ)) * t) *
        (1 + 11 * Real.exp (-((m + 1 : ℝ)) * t) + 11 * Real.exp (-2 * ((m + 1 : ℝ)) * t) +
          Real.exp (-3 * ((m + 1 : ℝ)) * t)) / (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 5) ≤
        (100000 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ := fun m ↦ by
    set u : ℝ := (m + 1 : ℝ) * t
    have hu : 0 < u := by positivity
    have hrm1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrm0 : 0 < Real.exp (-u) := Real.exp_pos _
    have hden : 0 < (1 - Real.exp (-u)) ^ 5 := pow_pos (by linarith) 5
    rw [show Real.exp (-2 * ((m + 1 : ℝ)) * t) = Real.exp (-u) ^ 2 by
        rw [← Real.exp_natCast_mul]; congr 1; simp only [u]; push_cast; ring,
      show Real.exp (-3 * ((m + 1 : ℝ)) * t) = Real.exp (-u) ^ 3 by
        rw [← Real.exp_natCast_mul]; congr 1; simp only [u]; push_cast; ring,
      show -((m + 1 : ℝ)) * t = -u by simp only [u]; ring]
    have hpoly : 1 + 11 * Real.exp (-u) + 11 * Real.exp (-u) ^ 2 + Real.exp (-u) ^ 3 ≤ 24 := by
      have : Real.exp (-u) ^ 2 ≤ 1 := by nlinarith
      have : Real.exp (-u) ^ 3 ≤ 1 := by nlinarith
      linarith
    have hstep1 : (m + 1 : ℝ) ^ 2 * (Real.exp (-u) *
        (1 + 11 * Real.exp (-u) + 11 * Real.exp (-u) ^ 2 + Real.exp (-u) ^ 3) /
        (1 - Real.exp (-u)) ^ 5) ≤
        (24 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ * (u ^ 5 * Real.exp (-u) / (1 - Real.exp (-u)) ^ 5) := by
      rw [show (24 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ *
          (u ^ 5 * Real.exp (-u) / (1 - Real.exp (-u)) ^ 5) =
          (m + 1 : ℝ) ^ 2 * (Real.exp (-u) * 24 / (1 - Real.exp (-u)) ^ 5) by
        have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
        simp only [u]; field_simp [hm_ne, ht.ne', hden.ne']]
      gcongr
    calc
      _ ≤ (24 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ * 4000 :=
          hstep1.trans (mul_le_mul_of_nonneg_left (hpoint u hu) (by positivity))
      _ ≤ (100000 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ := by
          have : 0 ≤ ((m + 1 : ℝ) ^ 3)⁻¹ / t ^ 5 := by positivity
          linarith [show (24 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ * 4000 =
            96000 * (((m + 1 : ℝ) ^ 3)⁻¹ / t ^ 5) by ring,
            show (100000 / t ^ 5) * ((m + 1 : ℝ) ^ 3)⁻¹ =
            100000 * (((m + 1 : ℝ) ^ 3)⁻¹ / t ^ 5) by ring]
  have hD3_sum := Summable.of_nonneg_of_le (fun m ↦ by
    have : 0 < 1 - Real.exp (-((m + 1 : ℝ)) * t) := by
      linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -((m + 1 : ℝ)) * t < 0)]
    positivity) hterm_le hbound_sum
  rw [macMahonD3_def, re_riemannZeta_three_eq_tsum_succ]
  exact (hD3_sum.tsum_le_tsum hterm_le hbound_sum).trans_eq (by rw [tsum_mul_left]; ring)

private lemma sinh_cosh_approx {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    |(Real.exp v + Real.exp (-v)) / 2 - (1 + v ^ 2 / 2 + v ^ 4 / 24)| ≤ v ^ 5 / 100 ∧
    |(Real.exp v - Real.exp (-v)) / 2 - (v + v ^ 3 / 6)| ≤ v ^ 5 / 100 := by
  have hp := Real.exp_bound (x := v) (n := 5) (by rw [abs_of_nonneg hv0]; linarith) (by decide)
  have hm := Real.exp_bound (x := -v) (n := 5)
    (by rw [abs_neg, abs_of_nonneg hv0]; linarith) (by decide)
  have hsum_p : (∑ m ∈ Finset.range 5, v ^ m / (m.factorial : ℝ)) =
      1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hsum_m : (∑ m ∈ Finset.range 5, (-v) ^ m / (m.factorial : ℝ)) =
      1 - v + v ^ 2 / 2 - v ^ 3 / 6 + v ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum_p, abs_of_nonneg hv0] at hp
  rw [hsum_m, abs_neg, abs_of_nonneg hv0] at hm
  norm_num [Nat.factorial] at hp hm
  rw [abs_le] at hp hm
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_f1_sub_le_small {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 - 2 / u ^ 3| ≤ 10 := by
  set v : ℝ := u / 2
  have hv_eq : u = 2 * v := by simp only [v]; ring
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 2 := by linarith only [hu1, hv_eq]
  set e : ℝ := Real.exp (-v)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hv0])
  set c : ℝ := (Real.exp v + e) / 2
  set s : ℝ := (Real.exp v - e) / 2
  obtain ⟨hc, hs⟩ := sinh_cosh_approx hv0.le hv1
  rw [abs_le] at hc hs
  set w : ℝ := v ^ 2
  have hw0 : 0 ≤ w := sq_nonneg v
  have hw1 : w ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hv0.le hv1 2; simp only [w]; linarith only [this]
  have hw2 : w ^ 2 ≤ w := by rw [sq]; exact mul_le_of_le_one_right hw0 (by linarith only [hw1])
  set aL : ℝ := w / 6 - w ^ 2 / 100
  set aU : ℝ := w / 6 + w ^ 2 / 100
  have haL0 : 0 ≤ aL := by simp only [aL]; linarith only [hw0, hw2]
  have haU0 : 0 ≤ aU := by simp only [aU]; positivity
  have haU_le : aU ≤ w := by simp only [aU]; linarith only [hw0, hw2]
  have hsL : v * (1 + aL) ≤ s := by
    simp only [s, e, aL, w]
    linarith only [hs.1, show v * (1 + v ^ 2 / 6 - (v ^ 2) ^ 2 / 100) =
      v + v ^ 3 / 6 - v ^ 5 / 100 by ring]
  have hsU : s ≤ v * (1 + aU) := by
    simp only [s, e, aU, w]
    linarith only [hs.2, show v * (1 + v ^ 2 / 6 + (v ^ 2) ^ 2 / 100) =
      v + v ^ 3 / 6 + v ^ 5 / 100 by ring]
  have hs_ge : v ≤ s := by
    have := mul_le_mul_of_nonneg_left (by linarith only [haL0] : (1 : ℝ) ≤ 1 + aL) hv0.le
    linarith only [this, hsL]
  have hs_pos : 0 < s := lt_of_lt_of_le hv0 hs_ge
  have hf1_eq : Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 =
      c / (4 * s ^ 3) := by
    have h1 : Real.exp (-u) = e ^ 2 := by
      simp only [e]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; linarith only [hv_eq]
    have h2 : Real.exp v = e⁻¹ := by simp only [e, Real.exp_neg, inv_inv]
    have hden1 : 1 - e ^ 2 ≠ 0 := by
      have := pow_lt_one₀ he_pos.le he_lt (by norm_num : 2 ≠ 0); linarith only [this]
    have hden2 : e⁻¹ - e ≠ 0 := by linarith only [he_lt, (one_lt_inv₀ he_pos).mpr he_lt]
    simp only [c, s]; rw [h1, h2]; field_simp [hden1, hden2, he_pos.ne']; ring
  have hdiff : c / (4 * s ^ 3) - 2 / u ^ 3 = (c * v ^ 3 - s ^ 3) / (4 * s ^ 3 * v ^ 3) := by
    rw [hv_eq]; field_simp [hs_pos.ne', hv0.ne']; ring
  rw [hf1_eq, hdiff, abs_div, abs_of_pos (by positivity : 0 < 4 * s ^ 3 * v ^ 3),
    div_le_iff₀ (by positivity)]
  have hv5w2 : v ^ 5 ≤ w ^ 2 := by
    rw [show v ^ 5 = w ^ 2 * v by simp only [w]; ring]
    exact mul_le_of_le_one_right (sq_nonneg w) (by linarith only [hv1])
  have hcL : 1 + w / 2 ≤ c := by
    simp only [c, e, w] at hc ⊢
    linarith only [hc.1, hv5w2, sq_nonneg w, show (v ^ 2) ^ 2 = v ^ 4 by ring]
  have hcU : c ≤ 1 + w / 2 + w ^ 2 := by
    simp only [c, e, w] at hc ⊢
    linarith only [hc.2, hv5w2, sq_nonneg w, show (v ^ 2) ^ 2 = v ^ 4 by ring]
  have haU2 : aU ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ haU0 haU_le 2
  have haU3 : aU ^ 3 ≤ w ^ 2 := by
    have h3 := pow_le_pow_left₀ haU0 haU_le 3
    have : w ^ 3 ≤ w ^ 2 := by
      rw [show w ^ 3 = w ^ 2 * w by ring]
      exact mul_le_of_le_one_right (sq_nonneg w) (by linarith only [hw1])
    linarith only [h3, this]
  have hup : (1 + w / 2 + w ^ 2) - (1 + aL) ^ 3 ≤ 10 * w ^ 2 := by
    have hid : (1 + w / 2 + w ^ 2) - (1 + aL) ^ 3 =
        (103 / 100 : ℝ) * w ^ 2 - 3 * aL ^ 2 - aL ^ 3 := by simp only [aL]; ring
    linarith only [hid, sq_nonneg aL, pow_nonneg haL0 3, sq_nonneg w]
  have hlo : (1 + aU) ^ 3 - (1 + w / 2) ≤ 10 * w ^ 2 := by
    have hid : (1 + aU) ^ 3 - (1 + w / 2) =
        (3 / 100 : ℝ) * w ^ 2 + 3 * aU ^ 2 + aU ^ 3 := by simp only [aU]; ring
    linarith only [hid, haU2, haU3, sq_nonneg w]
  have hs3L : v ^ 3 * (1 + aL) ^ 3 ≤ s ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hsL 3
  have hs3U : s ^ 3 ≤ v ^ 3 * (1 + aU) ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ hs_pos.le hsU 3
  have hnum_abs : |c * v ^ 3 - s ^ 3| ≤ 10 * v ^ 3 * w ^ 2 := by
    rw [abs_le]; constructor
    · linarith only [mul_le_mul_of_nonneg_right hcL (pow_nonneg hv0.le 3),
        mul_le_mul_of_nonneg_left hlo (pow_nonneg hv0.le 3), hs3U]
    · linarith only [mul_le_mul_of_nonneg_right hcU (pow_nonneg hv0.le 3),
        mul_le_mul_of_nonneg_left hup (pow_nonneg hv0.le 3), hs3L]
  have hden_ge : 4 * v ^ 3 * v ^ 3 ≤ 4 * s ^ 3 * v ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le hs_ge 3)
      (by norm_num)) (by positivity)
  have hw2v3 : w ^ 2 ≤ v ^ 3 := by
    rw [show w ^ 2 = v ^ 3 * v by simp only [w]; ring]
    exact mul_le_of_le_one_right (pow_nonneg hv0.le 3) (by linarith only [hv1])
  have hsc := mul_le_mul_of_nonneg_left hw2v3 (by positivity : 0 ≤ 10 * v ^ 3)
  linarith only [hnum_abs, hden_ge, hsc, show 0 ≤ v ^ 3 * v ^ 3 by positivity]

private lemma abs_uf2_sub_le_small {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
      (1 - Real.exp (-u)) ^ 4) - 6 / u ^ 3| ≤ 20 := by
  set v : ℝ := u / 2
  have hv_eq : u = 2 * v := by simp only [v]; ring
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 2 := by linarith only [hu1, hv_eq]
  set e : ℝ := Real.exp (-v)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hv0])
  set s : ℝ := (Real.exp v - e) / 2
  obtain ⟨_, hs⟩ := sinh_cosh_approx hv0.le hv1
  rw [abs_le] at hs
  set w : ℝ := v ^ 2
  have hw0 : 0 ≤ w := sq_nonneg v
  have hw1 : w ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hv0.le hv1 2; simp only [w]; linarith only [this]
  have hw2 : w ^ 2 ≤ w := by rw [sq]; exact mul_le_of_le_one_right hw0 (by linarith only [hw1])
  set aL : ℝ := w / 6 - w ^ 2 / 100
  set aU : ℝ := w / 6 + w ^ 2 / 100
  have haL0 : 0 ≤ aL := by simp only [aL]; linarith only [hw0, hw2]
  have haU0 : 0 ≤ aU := by simp only [aU]; positivity
  have haU_le : aU ≤ w := by simp only [aU]; linarith only [hw0, hw2]
  have hsL : v * (1 + aL) ≤ s := by
    simp only [s, e, aL, w]
    linarith only [hs.1, show v * (1 + v ^ 2 / 6 - (v ^ 2) ^ 2 / 100) =
      v + v ^ 3 / 6 - v ^ 5 / 100 by ring]
  have hsU : s ≤ v * (1 + aU) := by
    simp only [s, e, aU, w]
    linarith only [hs.2, show v * (1 + v ^ 2 / 6 + (v ^ 2) ^ 2 / 100) =
      v + v ^ 3 / 6 + v ^ 5 / 100 by ring]
  have hs_ge : v ≤ s := by
    have := mul_le_mul_of_nonneg_left (by linarith only [haL0] : (1 : ℝ) ≤ 1 + aL) hv0.le
    linarith only [this, hsL]
  have hs_pos : 0 < s := lt_of_lt_of_le hv0 hs_ge
  have hf2_eq :
      Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) / (1 - Real.exp (-u)) ^ 4 =
        (3 + 2 * s ^ 2) / (8 * s ^ 4) := by
    have h1 : Real.exp (-u) = e ^ 2 := by
      simp only [e]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; linarith only [hv_eq]
    have h2 : Real.exp (-2 * u) = e ^ 4 := by
      simp only [e]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; linarith only [hv_eq]
    have h3 : Real.exp v = e⁻¹ := by simp only [e, Real.exp_neg, inv_inv]
    have hden1 : 1 - e ^ 2 ≠ 0 := by
      have := pow_lt_one₀ he_pos.le he_lt (by norm_num : 2 ≠ 0); linarith only [this]
    have hden2 : e⁻¹ - e ≠ 0 := by linarith only [he_lt, (one_lt_inv₀ he_pos).mpr he_lt]
    simp only [s]; rw [h1, h2, h3]; field_simp [hden1, hden2, he_pos.ne']; ring
  have hdiff :
      u * ((3 + 2 * s ^ 2) / (8 * s ^ 4)) - 6 / u ^ 3 =
        (3 * v ^ 4 + 2 * s ^ 2 * v ^ 4 - 3 * s ^ 4) / (4 * s ^ 4 * v ^ 3) := by
    rw [hv_eq]; field_simp [hs_pos.ne', hv0.ne']; ring
  rw [hf2_eq, hdiff, abs_div, abs_of_pos (by positivity : 0 < 4 * s ^ 4 * v ^ 3),
    div_le_iff₀ (by positivity)]
  have hw3 : w ^ 3 ≤ w ^ 2 := by
    rw [show w ^ 3 = w ^ 2 * w by ring]
    exact mul_le_of_le_one_right (sq_nonneg w) (by linarith only [hw1])
  have haU2 : aU ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ haU0 haU_le 2
  have haU3 : aU ^ 3 ≤ w ^ 2 := (pow_le_pow_left₀ haU0 haU_le 3).trans hw3
  have haU4 : aU ^ 4 ≤ w ^ 2 := (pow_le_pow_left₀ haU0 haU_le 4).trans (by
    rw [show w ^ 4 = w ^ 2 * w ^ 2 by ring]
    exact mul_le_of_le_one_right (sq_nonneg w) (by linarith only [hw2, hw1]))
  have hwaU : w * aU ≤ w ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left haU_le hw0
  have hwaU2 : w * aU ^ 2 ≤ w ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left haU2 hw0
    have h2 : w * w ^ 2 = w ^ 3 := by ring
    linarith only [h1, h2, hw3]
  have hup : 3 + 2 * w * (1 + aU) ^ 2 - 3 * (1 + aL) ^ 4 ≤ 40 * w ^ 2 := by
    have hid : 3 + 2 * w * (1 + aU) ^ 2 - 3 * (1 + aL) ^ 4 =
        (12 / 100 : ℝ) * w ^ 2 + 4 * (w * aU) + 2 * (w * aU ^ 2) -
          18 * aL ^ 2 - 12 * aL ^ 3 - 3 * aL ^ 4 := by simp only [aL]; ring
    linarith only [hid, hwaU, hwaU2, sq_nonneg aL, pow_nonneg haL0 3, pow_nonneg haL0 4,
      sq_nonneg w]
  have hlo : 3 * (1 + aU) ^ 4 - 3 - 2 * w * (1 + aL) ^ 2 ≤ 40 * w ^ 2 := by
    have hid : 3 * (1 + aU) ^ 4 - 3 - 2 * w * (1 + aL) ^ 2 =
        (12 / 100 : ℝ) * w ^ 2 + 18 * aU ^ 2 + 12 * aU ^ 3 + 3 * aU ^ 4 -
          4 * w * aL - 2 * w * aL ^ 2 := by simp only [aU]; ring
    linarith only [hid, haU2, haU3, haU4, show 0 ≤ 4 * w * aL by positivity,
      show 0 ≤ 2 * w * aL ^ 2 by positivity, sq_nonneg w]
  have hs2L : w * (1 + aL) ^ 2 ≤ s ^ 2 := by
    simpa [mul_pow, w] using pow_le_pow_left₀ (by positivity) hsL 2
  have hs2U : s ^ 2 ≤ w * (1 + aU) ^ 2 := by
    simpa [mul_pow, w] using pow_le_pow_left₀ hs_pos.le hsU 2
  have hs4L : v ^ 4 * (1 + aL) ^ 4 ≤ s ^ 4 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hsL 4
  have hs4U : s ^ 4 ≤ v ^ 4 * (1 + aU) ^ 4 := by
    simpa [mul_pow] using pow_le_pow_left₀ hs_pos.le hsU 4
  have hnum_abs : |3 * v ^ 4 + 2 * s ^ 2 * v ^ 4 - 3 * s ^ 4| ≤ 40 * v ^ 4 * w ^ 2 := by
    rw [abs_le]; constructor
    · linarith only [mul_le_mul_of_nonneg_right hs2L (pow_nonneg hv0.le 4),
        mul_le_mul_of_nonneg_left hlo (pow_nonneg hv0.le 4), hs4U]
    · linarith only [mul_le_mul_of_nonneg_right hs2U (pow_nonneg hv0.le 4),
        mul_le_mul_of_nonneg_left hup (pow_nonneg hv0.le 4), hs4L]
  have hden_ge : 4 * v ^ 4 * v ^ 3 ≤ 4 * s ^ 4 * v ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le hs_ge 4)
      (by norm_num)) (by positivity)
  have hw2v3 : w ^ 2 ≤ v ^ 3 := by
    rw [show w ^ 2 = v ^ 3 * v by simp only [w]; ring]
    exact mul_le_of_le_one_right (pow_nonneg hv0.le 3) (by linarith only [hv1])
  have hsc := mul_le_mul_of_nonneg_left hw2v3 (by positivity : 0 ≤ 40 * v ^ 4)
  linarith only [hnum_abs, hden_ge, hsc, show 0 ≤ v ^ 4 * v ^ 3 by positivity]

private lemma tsum_inv_cube_tail_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, ((M + k : ℝ) ^ 3)⁻¹) ≤ 2 / (M : ℝ) ^ 2 := by
  have hs : Summable (fun k : ℕ ↦ ((M + k : ℝ) ^ 3)⁻¹) := by
    refine ((summable_nat_add_iff M).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).congr fun k ↦ ?_
    push_cast; ring
  have htail : (∑' k : ℕ, ((M + 1 + k : ℝ) ^ 3)⁻¹) ≤ 1 / (M : ℝ) ^ 2 := by
    have hst : Summable (fun k : ℕ ↦ ((M + 1 + k : ℝ) ^ 3)⁻¹) := by
      refine ((summable_nat_add_iff 1).mpr hs).congr fun k ↦ ?_; push_cast; ring
    refine hst.tsum_le_of_sum_range_le fun N ↦ ?_
    have hstep : ∀ k : ℕ, ((M + 1 + k : ℝ) ^ 3)⁻¹ ≤
        1 / (M + k : ℝ) ^ 2 - 1 / (M + k + 1 : ℝ) ^ 2 := fun k ↦ by
      have hpos1 : (0 : ℝ) < (M + k : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (M + k + 1 : ℝ) := by positivity
      rw [show (M + 1 + k : ℝ) = (M + k + 1 : ℝ) by ring, one_div, one_div,
        inv_sub_inv (pow_ne_zero 2 hpos1.ne') (pow_ne_zero 2 hpos2.ne'),
        inv_eq_one_div, div_le_div_iff₀ (pow_pos hpos2 3) (by positivity)]
      nlinarith
    calc
      (∑ k ∈ Finset.range N, ((M + 1 + k : ℝ) ^ 3)⁻¹)
        ≤ ∑ k ∈ Finset.range N, (1 / (M + k : ℝ) ^ 2 - 1 / (M + k + 1 : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 1 / (M : ℝ) ^ 2 - 1 / (M + N : ℝ) ^ 2 := by
          have htele := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / (M + k : ℝ) ^ 2) N
          simpa only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc] using htele
      _ ≤ 1 / (M : ℝ) ^ 2 := by linarith [show 0 ≤ 1 / (M + N : ℝ) ^ 2 by positivity]
  rw [hs.tsum_eq_zero_add]
  have hfirst : ((M + (0 : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 / (M : ℝ) ^ 2 := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simp only [Nat.cast_zero, add_zero, one_div]
    rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
  have hshift : (∑' k : ℕ, ((M + (k + 1 : ℕ) : ℝ) ^ 3)⁻¹) =
      ∑' k : ℕ, ((M + 1 + k : ℝ) ^ 3)⁻¹ := tsum_congr fun k ↦ by push_cast; ring
  rw [hshift]
  linarith [show (2 : ℝ) / (M : ℝ) ^ 2 = 1 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 2 by ring]

private lemma abs_tsum_scaled_le {g : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsmall : ∀ u ∈ Set.Ioc (0 : ℝ) 1, |g u| ≤ A)
    (hlarge : ∀ u : ℝ, 1 ≤ u → |g u| ≤ B / u ^ 3)
    {t : ℝ} (ht0 : 0 < t) :
    Summable (fun m : ℕ ↦ g ((m + 1 : ℝ) * t)) ∧
      |∑' m : ℕ, g ((m + 1 : ℝ) * t)| ≤ (A + 2 * B) / t := by
  set N : ℕ := Nat.floor (1 / t)
  have hN_le : (N : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hlt_N : 1 / t < (N + 1 : ℝ) := Nat.lt_floor_add_one (1 / t)
  have htail_sum : Summable (fun k : ℕ ↦ B / (((N + 1 + k : ℝ) * t) ^ 3)) := by
    have h1 := ((summable_nat_add_iff (N + 1)).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).mul_left (B / t ^ 3)
    refine h1.congr fun k ↦ ?_
    push_cast; rw [mul_pow]; field_simp [ht0.ne']; ring
  have htail_g : Summable (fun k : ℕ ↦ ‖g ((N + 1 + k : ℝ) * t)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htail_sum
    have hu : 1 ≤ (N + 1 + k : ℝ) * t := by
      have := (div_lt_iff₀ ht0).mp hlt_N; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [Real.norm_eq_abs] using hlarge _ hu
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖g ((m + 1 : ℝ) * t)‖) := by
    rw [← summable_nat_add_iff N]
    exact htail_g.congr fun k ↦ by congr 2; push_cast; ring
  refine ⟨Summable.of_norm hnorm_sum, ?_⟩
  have hhead : (∑ m ∈ Finset.range N, ‖g ((m + 1 : ℝ) * t)‖) ≤ A / t := by
    calc
      (∑ m ∈ Finset.range N, ‖g ((m + 1 : ℝ) * t)‖)
        ≤ ∑ _m ∈ Finset.range N, A := Finset.sum_le_sum fun m hm ↦ by
          have hm1 : (m + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
          have hu1 : (m + 1 : ℝ) * t ≤ 1 := by
            have := (le_div_iff₀ ht0).mp (hm1.trans hN_le); linarith
          simpa [Real.norm_eq_abs] using hsmall _ ⟨by positivity, hu1⟩
      _ = (N : ℝ) * A := by simp
      _ ≤ (1 / t) * A := by gcongr
      _ = A / t := by ring
  have htail_le : (∑' k : ℕ, ‖g (((k + N : ℕ) + 1 : ℝ) * t)‖) ≤ 2 * B / t := by
    have h1 : (∑' k : ℕ, ‖g (((k + N : ℕ) + 1 : ℝ) * t)‖) ≤
        (B / t ^ 3) * ∑' k : ℕ, (((N + 1 : ℕ) + k : ℝ) ^ 3)⁻¹ := by
      rw [← tsum_mul_left]
      have hshift_eq : (fun k : ℕ ↦ ‖g (((k + N : ℕ) + 1 : ℝ) * t)‖) =
          (fun k : ℕ ↦ ‖g ((N + 1 + k : ℝ) * t)‖) := by ext k; congr 2; push_cast; ring
      have hsum_eq : (fun k : ℕ ↦ (B / t ^ 3) * (((N + 1 : ℕ) + k : ℝ) ^ 3)⁻¹) =
          (fun k : ℕ ↦ B / (((N + 1 + k : ℝ) * t) ^ 3)) := by
        ext k; push_cast; rw [mul_pow]; field_simp [ht0.ne']
      rw [hshift_eq, hsum_eq]
      exact htail_g.tsum_le_tsum (fun k ↦ by
        have hu : 1 ≤ (N + 1 + k : ℝ) * t := by
          have := (div_lt_iff₀ ht0).mp hlt_N; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        simpa [Real.norm_eq_abs] using hlarge _ hu) htail_sum
    have hinvN : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ t ^ 2 := by
      have h2' : 1 / ((N + 1 : ℕ) : ℝ) < t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ ht0).mp hlt_N
        push_cast; linarith
      simpa [div_pow] using pow_le_pow_left₀ (by positivity) h2'.le 2
    calc
      (∑' k : ℕ, ‖g (((k + N : ℕ) + 1 : ℝ) * t)‖)
        ≤ (B / t ^ 3) * (2 / ((N + 1 : ℕ) : ℝ) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (tsum_inv_cube_tail_le (Nat.succ_pos N))
            (by positivity))
      _ = (2 * B / t ^ 3) * (1 / ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ (2 * B / t ^ 3) * t ^ 2 := by gcongr
      _ = 2 * B / t := by field_simp [ht0.ne']
  calc
    |∑' m : ℕ, g ((m + 1 : ℝ) * t)|
      ≤ ∑' m : ℕ, ‖g ((m + 1 : ℝ) * t)‖ := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    _ = (∑ m ∈ Finset.range N, ‖g ((m + 1 : ℝ) * t)‖) +
          ∑' k : ℕ, ‖g (((k + N : ℕ) + 1 : ℝ) * t)‖ := (hnorm_sum.sum_add_tsum_nat_add N).symm
    _ ≤ A / t + 2 * B / t := add_le_add hhead htail_le
    _ = (A + 2 * B) / t := by ring

/-- Asymptotic expansion of `PlanePartition.macMahonD1` as $t \to 0^+$: there exists $C > 0$ such
that for all $t \in (0, 1]$,
$$\left|g_1(t) + \frac{2\zeta(3)}{t^3}\right| \le \frac{C}{t}.$$ -/
theorem exists_abs_macMahonD1_add_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |macMahonD1 t + 2 * (riemannZeta 3).re / t ^ 3| ≤ C / t := by
  refine ⟨206, by norm_num, fun t ⟨ht0, _⟩ ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 - 2 / u ^ 3
  have hlarge : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 98 / u ^ 3 := fun u hu ↦ by
    have hu0 : 0 < u := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num) (one_sub_exp_neg_ge_half hu) 3
    have hrexp : Real.exp (-u) ≤ 6 / u ^ 3 := by
      have h3 := Real.pow_div_factorial_le_exp u hu0.le 3; norm_num [Nat.factorial] at h3
      rw [le_div_iff₀ (pow_pos hu0 3)]
      calc
        Real.exp (-u) * u ^ 3 ≤ Real.exp (-u) * (6 * Real.exp u) := by gcongr; linarith
        _ = 6 := by rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]; simp
    have h1 : Real.exp (-u) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    have hf1_nn : 0 ≤ Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 := by
      have : 0 < (1 - Real.exp (-u)) ^ 3 := lt_of_lt_of_le (by norm_num) hpow; positivity
    have hf1_le : Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 ≤ 96 / u ^ 3 :=
      (by gcongr : _ ≤ (6 / u ^ 3) * (1 + 1) / (1 / 2 : ℝ) ^ 3).trans_eq (by ring)
    rw [abs_le]; constructor <;> simp only [g] <;>
      linarith [show 98 / u ^ 3 = 96 / u ^ 3 + 2 / u ^ 3 by ring,
        show 0 ≤ 2 / u ^ 3 by positivity]
  have hmain := abs_tsum_scaled_le (g := g) (A := 10) (B := 98) (by norm_num) (by norm_num)
    (fun u ⟨hu0, hu1⟩ ↦ abs_f1_sub_le_small hu0 hu1) hlarge ht0
  have hzeta_sum : Summable (fun m : ℕ ↦ 2 / (((m + 1 : ℝ) * t) ^ 3)) :=
    (summable_succ_inv_cube.mul_left (2 / t ^ 3)).congr fun m ↦ by
      rw [mul_pow]; field_simp [ht0.ne']
  have hD1_sum : Summable (fun m : ℕ ↦
      Real.exp (-((m + 1 : ℝ)) * t) * (1 + Real.exp (-((m + 1 : ℝ)) * t)) /
        (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 3) :=
    (hmain.1.add hzeta_sum).congr fun m ↦ by simp only [g, neg_mul]; ring
  have heq : macMahonD1 t + 2 * (riemannZeta 3).re / t ^ 3 = -(∑' m : ℕ, g ((m + 1 : ℝ) * t)) := by
    rw [macMahonD1_def, re_riemannZeta_three_eq_tsum_succ,
      show 2 * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹) / t ^ 3 =
        ∑' m : ℕ, 2 / (((m + 1 : ℝ) * t) ^ 3) by
        rw [show 2 * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹) / t ^ 3 =
            (2 / t ^ 3) * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹) by ring, ← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [mul_pow]; field_simp [ht0.ne'],
      neg_add_eq_sub, ← hzeta_sum.tsum_sub hD1_sum, ← tsum_neg]
    exact tsum_congr fun m ↦ by simp only [g, neg_mul]; ring
  rw [heq, abs_neg]; simpa [show (10 : ℝ) + 2 * 98 = 206 by norm_num] using hmain.2

/-- Asymptotic expansion of `PlanePartition.macMahonD2` as $t \to 0^+$: there exists $C > 0$ such
that for all $t \in (0, 1]$,
$$\left|g_2(t) - \frac{6\zeta(3)}{t^4}\right| \le \frac{C}{t^2}.$$ -/
theorem exists_abs_macMahonD2_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      |macMahonD2 t - 6 * (riemannZeta 3).re / t ^ 4| ≤ C / t ^ 2 := by
  refine ⟨4640, by norm_num, fun t ⟨ht0, _⟩ ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦
    u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
      (1 - Real.exp (-u)) ^ 4) - 6 / u ^ 3
  have hlarge : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 2310 / u ^ 3 := fun u hu ↦ by
    have hu0 : 0 < u := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num) (one_sub_exp_neg_ge_half hu) 4
    have hrexp : u * Real.exp (-u) ≤ 24 / u ^ 3 := by
      have h4 := Real.pow_div_factorial_le_exp u hu0.le 4; norm_num [Nat.factorial] at h4
      rw [le_div_iff₀ (pow_pos hu0 3)]
      calc
        u * Real.exp (-u) * u ^ 3 = Real.exp (-u) * u ^ 4 := by ring
        _ ≤ Real.exp (-u) * (24 * Real.exp u) := by gcongr; linarith
        _ = 24 := by rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, ← Real.exp_add]; simp
    have h1 : Real.exp (-u) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    have h2 : Real.exp (-2 * u) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    have hf2_nn : 0 ≤ u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
        (1 - Real.exp (-u)) ^ 4) := by
      have : 0 < (1 - Real.exp (-u)) ^ 4 := lt_of_lt_of_le (by norm_num) hpow; positivity
    have hf2_le : u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
        (1 - Real.exp (-u)) ^ 4) ≤ 2304 / u ^ 3 := by
      rw [show u * (Real.exp (-u) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
          (1 - Real.exp (-u)) ^ 4) =
        (u * Real.exp (-u)) * (1 + 4 * Real.exp (-u) + Real.exp (-2 * u)) /
          (1 - Real.exp (-u)) ^ 4 by ring]
      exact (by gcongr : _ ≤ (24 / u ^ 3) * (1 + 4 * 1 + 1) / (1 / 2 : ℝ) ^ 4).trans_eq (by ring)
    rw [abs_le]; constructor <;> simp only [g] <;>
      linarith [show 2310 / u ^ 3 = 2304 / u ^ 3 + 6 / u ^ 3 by ring,
        show 0 ≤ 6 / u ^ 3 by positivity]
  have hmain := abs_tsum_scaled_le (g := g) (A := 20) (B := 2310) (by norm_num) (by norm_num)
    (fun u ⟨hu0, hu1⟩ ↦ abs_uf2_sub_le_small hu0 hu1) hlarge ht0
  have hzeta_sum : Summable (fun m : ℕ ↦ 6 / (((m + 1 : ℝ) * t) ^ 3)) :=
    (summable_succ_inv_cube.mul_left (6 / t ^ 3)).congr fun m ↦ by
      rw [mul_pow]; field_simp [ht0.ne']
  have hD2_scaled_sum : Summable (fun m : ℕ ↦
      ((m + 1 : ℝ) * t) *
        (Real.exp (-((m + 1 : ℝ)) * t) *
          (1 + 4 * Real.exp (-((m + 1 : ℝ)) * t) + Real.exp (-2 * ((m + 1 : ℝ)) * t)) /
          (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 4)) :=
    (hmain.1.add hzeta_sum).congr fun m ↦ by simp only [g, neg_mul, mul_assoc]; ring
  have heq : macMahonD2 t - 6 * (riemannZeta 3).re / t ^ 4 =
      (1 / t) * (∑' m : ℕ, g ((m + 1 : ℝ) * t)) := by
    rw [macMahonD2_def, re_riemannZeta_three_eq_tsum_succ]
    have hD2_eq :
        (∑' m : ℕ, (m + 1 : ℝ) *
          (Real.exp (-((m + 1 : ℝ)) * t) *
            (1 + 4 * Real.exp (-((m + 1 : ℝ)) * t) + Real.exp (-2 * ((m + 1 : ℝ)) * t)) /
            (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 4)) =
          (1 / t) * (∑' m : ℕ, ((m + 1 : ℝ) * t) *
            (Real.exp (-((m + 1 : ℝ)) * t) *
              (1 + 4 * Real.exp (-((m + 1 : ℝ)) * t) + Real.exp (-2 * ((m + 1 : ℝ)) * t)) /
              (1 - Real.exp (-((m + 1 : ℝ)) * t)) ^ 4)) := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by field_simp [ht0.ne']
    have hzeta_eq : 6 * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹) / t ^ 4 =
        (1 / t) * (∑' m : ℕ, 6 / (((m + 1 : ℝ) * t) ^ 3)) := by
      rw [show 6 * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹) / t ^ 4 =
          (1 / t) * ((6 / t ^ 3) * (∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹)) by ring, ← tsum_mul_left]
      exact congrArg ((1 / t) * ·) (tsum_congr fun m ↦ by rw [mul_pow]; field_simp [ht0.ne'])
    rw [hD2_eq, hzeta_eq, ← mul_sub, ← hD2_scaled_sum.tsum_sub hzeta_sum]
    exact congrArg ((1 / t) * ·) (tsum_congr fun m ↦ by simp only [g, neg_mul, mul_assoc])
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 1 / t)]
  exact (mul_le_mul_of_nonneg_left hmain.2 (by positivity)).trans_eq (by ring)

/-! ### Part 4: Pointwise and Minor-Arc Exponential Decay Bounds -/

/-- Pointwise exponential decay bound for the MacMahon generating function off the positive real
axis: for all $t > 0$ and $\theta \in \mathbb{R}$,
$$\bigl\|\exp(F(t + i\theta) - F(t))\bigr\| \le
  \exp\!\left(-\frac{4 e^{-2t} \sin^2(\theta/2)}
    {(1 - e^{-t})^2\bigl((1 - e^{-t})^2 + 4 e^{-t}\sin^2(\theta/2)\bigr)}\right).$$ -/
theorem norm_cexp_macMahonLogC_sub_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖Complex.exp (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) - macMahonLogC (t : ℂ))‖ ≤
      Real.exp (-(4 * Real.exp (-2 * t) * Real.sin (θ / 2) ^ 2 /
        ((1 - Real.exp (-t)) ^ 2 *
          ((1 - Real.exp (-t)) ^ 2 + 4 * Real.exp (-t) * Real.sin (θ / 2) ^ 2)))) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  suffices h :
      4 * Real.exp (-2 * t) * Real.sin (θ / 2) ^ 2 /
        ((1 - Real.exp (-t)) ^ 2 *
          ((1 - Real.exp (-t)) ^ 2 + 4 * Real.exp (-t) * Real.sin (θ / 2) ^ 2)) ≤
        (macMahonLogC (t : ℂ) - macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)).re by
    linarith [show (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) - macMahonLogC (t : ℂ)).re =
      -(macMahonLogC (t : ℂ) - macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)).re by simp]
  have hz0 : 0 < (t : ℂ).re := by simp [ht]
  have hz1 : 0 < ((t : ℂ) + (θ : ℂ) * Complex.I).re := by simp [ht]
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs0 := summable_macMahon_double hz0
  have hs1 := summable_macMahon_double hz1
  let dterm : ℕ × ℕ → ℂ := fun p ↦ ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) *
    (Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * (t : ℂ)) -
      Complex.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * ((t : ℂ) + (θ : ℂ) * Complex.I)))
  let rterm : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + 1 : ℝ) / (p.2 + 1 : ℝ)) *
    Real.exp (-(((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * t) *
    (1 - Real.cos ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * θ))
  have hsub : macMahonLogC (t : ℂ) - macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) =
      ∑' p : ℕ × ℕ, dterm p := by
    rw [macMahonLogC_eq_tsum_prod hz0, macMahonLogC_eq_tsum_prod hz1, ← hs0.tsum_sub hs1]
    exact tsum_congr fun p ↦ by simp only [dterm]; ring
  have hsub_sum : Summable dterm := (hs0.sub hs1).congr fun p ↦ by simp only [dterm]; ring
  have hre_term : ∀ p : ℕ × ℕ, (dterm p).re = rterm p := fun p ↦ by
    set m : ℕ := (p.1 + 1) * (p.2 + 1)
    have hfac : Complex.exp (-((m : ℂ)) * (t : ℂ)) -
        Complex.exp (-((m : ℂ)) * ((t : ℂ) + (θ : ℂ) * Complex.I)) =
      ((Real.exp (-((m : ℝ) * t)) : ℝ) : ℂ) *
        (1 - Complex.exp (((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1 <;> (congr 1; push_cast; ring)
    have hcof : ((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) =
        (((p.1 + 1 : ℝ) / (p.2 + 1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    simp only [dterm, rterm]
    change (((p.1 + 1 : ℂ) / (p.2 + 1 : ℂ)) * (Complex.exp (-((m : ℂ)) * (t : ℂ)) -
      Complex.exp (-((m : ℂ)) * ((t : ℂ) + (θ : ℂ) * Complex.I)))).re = _
    rw [hfac, hcof, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_one, neg_mul]
  have hre_summable : Summable rterm := (Complex.reCLM.summable hsub_sum).congr hre_term
  have hrterm_nn : ∀ p : ℕ × ℕ, 0 ≤ rterm p := fun p ↦ by
    have : 0 ≤ 1 - Real.cos ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * θ) := by
      linarith [Real.cos_le_one ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * θ)]
    simp only [rterm]; positivity
  have hm0_le : (∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1) * (1 - Real.cos ((k + 1 : ℝ) * θ))) ≤
      (macMahonLogC (t : ℂ) - macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I)).re := by
    rw [hsub, Complex.re_tsum hsub_sum, tsum_congr hre_term]
    let g0 : ℕ × ℕ → ℝ := fun p ↦ if p.2 = 0 then rterm p else 0
    have hg0_le : ∀ p, g0 p ≤ rterm p := fun p ↦ by
      simp only [g0]; split_ifs
      · exact le_rfl
      · exact hrterm_nn p
    have hg0_sum : Summable g0 := Summable.of_nonneg_of_le (fun p ↦ by
      simp only [g0]; split_ifs
      · exact hrterm_nn p
      · exact le_rfl) hg0_le hre_summable
    have hg0_eq : (∑' p : ℕ × ℕ, g0 p) =
        ∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1) * (1 - Real.cos ((k + 1 : ℝ) * θ)) := by
      rw [hg0_sum.tsum_prod' (fun k ↦ hg0_sum.comp_injective (Prod.mk_right_injective k))]
      refine tsum_congr fun k ↦ ?_
      simp only [g0, tsum_ite_eq, rterm, Nat.cast_zero, zero_add, div_one, mul_one, r,
        ← Real.exp_natCast_mul]
      push_cast; ring
    exact hg0_eq ▸ hg0_sum.tsum_le_tsum hg0_le hre_summable
  set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_lt : ‖w‖ < 1 := hw_norm ▸ hr1
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have h1_sum : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * r ^ (k + 1)) := by
    simpa using summable_succ_pow_mul_pow 1 hr_norm
  have h2_sum : Summable (fun k : ℕ ↦ (k + 1 : ℂ) * w ^ (k + 1)) := by
    simpa using summable_succ_pow_mul_pow 1 hw_lt
  have hre_w : Summable (fun k : ℕ ↦ ((k + 1 : ℂ) * w ^ (k + 1)).re) :=
    Complex.reCLM.summable h2_sum
  have hcos_eq : (∑' k : ℕ, (k + 1 : ℝ) * r ^ (k + 1) * (1 - Real.cos ((k + 1 : ℝ) * θ))) =
      r / (1 - r) ^ 2 - (w / (1 - w) ^ 2).re := by
    rw [← tsum_succ_mul_pow_eq hr_norm, ← tsum_succ_mul_pow_eq hw_lt, Complex.re_tsum h2_sum,
      ← h1_sum.tsum_sub hre_w]
    refine tsum_congr fun k ↦ ?_
    have hwk : ((k + 1 : ℂ) * w ^ (k + 1)).re =
        (k + 1 : ℝ) * r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) := by
      simp only [w, mul_pow, ← Complex.exp_natCast_mul]
      rw [← mul_assoc,
        show (k + 1 : ℂ) * (r : ℂ) ^ (k + 1) = (((k + 1 : ℝ) * r ^ (k + 1) : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.re_ofReal_mul,
        show ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          (((k + 1 : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [hwk]; ring
  have hnorm_sq : ‖1 - w‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      show (1 - w).re = 1 - r * Real.cos θ by simp [w, Complex.exp_ofReal_mul_I_re],
      show (1 - w).im = -(r * Real.sin θ) by simp [w, Complex.exp_ofReal_mul_I_im]]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith
  have hre_le : (w / (1 - w) ^ 2).re ≤ r / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_div, norm_pow, hw_norm, hnorm_sq])
  have halg : r / (1 - r) ^ 2 - r / ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) =
      4 * Real.exp (-2 * t) * Real.sin (θ / 2) ^ 2 /
        ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    have h1r : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hden2 : (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 ≠ 0 := by positivity
    rw [show Real.exp (-2 * t) = r ^ 2 by
      simp only [r, ← Real.exp_natCast_mul]; congr 1; push_cast; ring]
    field_simp [h1r, hden2]; ring
  linarith

/-- Explicit minor-arc exponential decay bound: for $0 < t \le 1/4$ and
$t^{7/4} \le |\theta| \le \pi$,
$$\bigl\|\exp(F(t + i\theta) - F(t))\bigr\| \le
  \exp\!\left(-\frac{1}{10\pi^2}\,t^{-1/2}\right).$$ -/
theorem norm_cexp_macMahonLogC_minor_arc_le {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (hθ1 : t ^ (7 / 4 : ℝ) ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖Complex.exp (macMahonLogC ((t : ℂ) + (θ : ℂ) * Complex.I) - macMahonLogC (t : ℂ))‖ ≤
      Real.exp (-(1 / (10 * Real.pi ^ 2)) * t ^ (-(1 / 2 : ℝ))) := by
  refine (norm_cexp_macMahonLogC_sub_le ht0 θ).trans (Real.exp_le_exp.mpr ?_)
  set r : ℝ := Real.exp (-t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_le : 1 - r ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hr_ge : 3 / 4 ≤ r := by linarith [Real.add_one_le_exp (-t)]
  have hsin_ge : t ^ (7 / 4 : ℝ) / Real.pi ≤ |Real.sin (θ / 2)| := by
    have hsin1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have hsin_abs : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
      rcases le_total 0 θ with hθ | hθ
      · rw [abs_of_nonneg hθ] at hθ2 ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      · rw [abs_of_nonpos hθ] at hθ2 ⊢
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ / 2) (by linarith) (by linarith)
        rw [neg_div, Real.sin_neg] at hsn ⊢; rw [abs_of_nonpos (by linarith)]
    exact ((div_le_div_of_nonneg_right hθ1 Real.pi_pos.le).trans_eq (by ring)).trans
      (hsin_abs ▸ hsin1)
  set u0 : ℝ := t ^ (7 / 2 : ℝ) / Real.pi ^ 2
  have hu0_pos : 0 < u0 := by positivity
  have hu0_le : u0 ≤ Real.sin (θ / 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
    rw [div_pow, show (t ^ (7 / 4 : ℝ)) ^ 2 = t ^ (7 / 2 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num, sq_abs] at hsq
    exact hsq
  have h1r_pos : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  have hmono :
      4 * Real.exp (-2 * t) * u0 / ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * u0)) ≤
      4 * Real.exp (-2 * t) * Real.sin (θ / 2) ^ 2 /
        ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 4 * Real.exp (-2 * t) * Real.sin (θ / 2) ^ 2 *
          ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * u0)) -
        4 * Real.exp (-2 * t) * u0 * ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) =
      4 * Real.exp (-2 * t) * (1 - r) ^ 4 * (Real.sin (θ / 2) ^ 2 - u0) := by ring
    have hnn : 0 ≤ 4 * Real.exp (-2 * t) * (1 - r) ^ 4 * (Real.sin (θ / 2) ^ 2 - u0) := by
      have : 0 ≤ Real.sin (θ / 2) ^ 2 - u0 := by linarith
      positivity
    linarith
  have h4ru0 : 4 * r * u0 ≤ t ^ 2 := by
    have ht32 : t ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le (by linarith) (by norm_num)
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsplit : t ^ (7 / 2 : ℝ) = t ^ 2 * t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
    have h1 : u0 ≤ t ^ 2 / 4 := by
      simp only [u0, hsplit]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_nonneg ht0.le 2]
    nlinarith
  have hden_le : (1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * u0) ≤ 2 * t ^ 4 := by
    have h1r_sq : (1 - r) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) h1r_le 2
    nlinarith [pow_nonneg ht0.le 2]
  have hnum_ge : (9 / 4 : ℝ) * u0 ≤ 4 * Real.exp (-2 * t) * u0 := by
    rw [show Real.exp (-2 * t) = r ^ 2 by
      simp only [r, ← Real.exp_natCast_mul]; congr 1; push_cast; ring]
    have h916 : (9 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith
  have hstep1 : (9 / 4 : ℝ) * u0 / (2 * t ^ 4) ≤
      4 * Real.exp (-2 * t) * u0 / ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * u0)) :=
    (by gcongr : _ ≤ (9 / 4 : ℝ) * u0 / ((1 - r) ^ 2 * ((1 - r) ^ 2 + 4 * r * u0))).trans
      (by gcongr)
  have hstep2 : (1 / (10 * Real.pi ^ 2)) * t ^ (-(1 / 2 : ℝ)) ≤ (9 / 4 : ℝ) * u0 / (2 * t ^ 4) := by
    rw [show (9 / 4 : ℝ) * u0 / (2 * t ^ 4) =
        (9 / (8 * Real.pi ^ 2)) * (t ^ (7 / 2 : ℝ) / t ^ 4) by simp only [u0]; ring,
      show t ^ (7 / 2 : ℝ) / t ^ 4 = t ^ (-(1 / 2 : ℝ)) by
        rw [← Real.rpow_natCast t 4, ← Real.rpow_sub ht0]; norm_num]
    have hcoef : 1 / (10 * Real.pi ^ 2) ≤ 9 / (8 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos ht0 _).le
  linarith [hstep2.trans hstep1, hmono]

end PlanePartition

end
