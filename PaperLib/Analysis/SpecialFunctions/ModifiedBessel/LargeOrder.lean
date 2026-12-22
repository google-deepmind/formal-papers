module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Large-Order Asymptotics for Euler's Gamma Function and `Real.besselK`

This module establishes continuous real Stirling and Gamma-ratio asymptotics for `Real.Gamma`
together with the Basset–Gamma comparison inequalities and large-order asymptotic formula for
Macdonald's modified Bessel function of the second kind `Real.besselK ν z` as `ν → +∞` with fixed
`z > 0`:

1. **Continuous real Stirling and Gamma-ratio asymptotics**: combining the two-sided continuous
   Stirling inequalities from `PaperLib.Analysis.SpecialFunctions.StirlingGamma` with the limit
   `(1 + a / t) ^ t → exp a` gives `Gamma t ~ √(2 * π) * t ^ (t - 1 / 2) * exp (-t)`,
   `Gamma (t + a) / Gamma (t + b) ~ t ^ (a - b)` for any `a, b : ℝ`, and the natural-number
   factorial ratio `Gamma (n + ν) / n! / n ^ (ν - 1) → 1`.
2. **Basset–Gamma comparison and large-order `K_ν(z)`**: substituting `u = (2 / z) * s` in
   `Real.besselK_eq_basset_integral` expresses `K_ν(z)` as
   `(1 / 2) * (z / 2) ^ (-ν) * ∫ s in Ioi 0, s ^ (ν - 1) * exp (-s - z ^ 2 / (4 * s))`, yielding
   the explicit two-sided comparison
   `(1 - z ^ 2 / (4 * (ν - 1))) * ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν) ≤ K_ν(z)` (`1 < ν`) and
   `K_ν(z) ≤ (1 / 2) * (z / 2) ^ (-ν) * Gamma ν` (`0 < ν`), and hence the large-order asymptotic
   `K_ν(z) ~ √(π / (2 * ν)) * (e * z / (2 * ν)) ^ (-ν)` as `ν → +∞`, proved under standard Lean
   axioms.
3. **Concrete and sharpness witnesses**: an explicit two-sided bracket at `ν = 10`, `z = 2`
   (`161280 ≤ K_{10}(2) ≤ 181440`) together with negative- and half-integer-order witnesses
   showing sharpness of `0 < ν` and `1 < ν` in the Basset–Gamma comparison inequalities.

## Main declarations

* `Real.tendsto_Gamma_div_stirling_atTop`, `Real.isEquivalent_Gamma_stirling`: continuous real
  Stirling asymptotic for `Real.Gamma t` as `t → +∞`.
* `Real.tendsto_Gamma_add_div_Gamma_add_mul_rpow`, `Real.isEquivalent_Gamma_add_div_Gamma`,
  `Real.tendsto_Gamma_natCast_add_div_factorial_atTop`: real and natural-number Gamma-ratio
  asymptotics.
* `Real.integrableOn_basset_rpow`, `Real.besselK_eq_basset_rpow_integral`,
  `Real.besselK_le_half_div_rpow_mul_Gamma`, `Real.sub_mul_Gamma_le_besselK`: scaled Basset
  integral representation and two-sided Gamma comparison bounds for `Real.besselK ν z`.
* `Real.tendsto_besselK_div_half_rpow_mul_Gamma`, `Real.tendsto_besselK_div_largeOrder_atTop`,
  `Real.isEquivalent_besselK_largeOrder`: large-order asymptotics of `Real.besselK ν z`.
* `Real.besselK_largeOrder_bounds_witness`, `Real.besselK_neg_one_half_gt_Gamma_witness`,
  `Real.besselK_one_half_lt_sub_mul_Gamma_witness`: concrete numerical bracket and order-threshold
  sharpness witnesses.

## References

* Leonid V. Bogachev, Ruheyan Nuermaimaiti, Jochen Voss, *Limit Shape of the Generalized Inverse
  Gaussian-Poisson Distribution*, arXiv:2303.08139 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Asymptotics Topology

namespace Real

/-! ### Continuous real Stirling and Gamma-ratio asymptotics -/

/-- **Continuous real Stirling limit** for Euler's Gamma function:
`Gamma t / (√(2 * π) * t ^ (t - 1 / 2) * exp (-t)) → 1` as `t → +∞`. -/
theorem tendsto_Gamma_div_stirling_atTop :
    Tendsto
      (fun t : ℝ ↦ Gamma t / (√(2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)))
      atTop (𝓝 1) := by
  have h_upper : Tendsto (fun t : ℝ ↦ Real.exp (1 / (12 * t))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 / (12 * t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    have hexp := (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hS : 0 < √(2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) := by positivity
    exact (one_lt_div hS).mpr (sqrt_two_pi_mul_rpow_lt_Gamma ht) |>.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hS : 0 < √(2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) := by positivity
    exact (div_lt_iff₀ hS).mpr (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using Gamma_lt_sqrt_two_pi_mul_rpow_exp ht) |>.le

/-- **Continuous real Stirling asymptotic equivalence**:
`Gamma t ~ √(2 * π) * t ^ (t - 1 / 2) * exp (-t)` as `t → +∞`. -/
theorem isEquivalent_Gamma_stirling :
    Gamma ~[atTop] fun t : ℝ ↦ √(2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_Gamma_div_stirling_atTop

private lemma tendsto_stirling_shift_ratio (a : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        (√(2 * Real.pi) * (t + a) ^ (t + a - 1 / 2) * Real.exp (-(t + a))) /
          (√(2 * Real.pi) * t ^ (t + a - 1 / 2) * Real.exp (-t)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 + a / t) ^ t) atTop (𝓝 (Real.exp a)) :=
    tendsto_one_add_div_rpow_exp a
  have h2 : Tendsto (fun t : ℝ ↦ (1 + a / t) ^ (a - 1 / 2)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun t : ℝ ↦ 1 + a / t) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.add hdiv
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (a - 1 / 2)) 1 :=
      continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have hcomp : Tendsto (fun t : ℝ ↦ (1 + a / t) ^ (a - 1 / 2)) atTop (𝓝 (1 ^ (a - 1 / 2))) :=
      hcont.tendsto.comp hbase
    rwa [one_rpow] at hcomp
  have hprod : Tendsto
      (fun t : ℝ ↦ (1 + a / t) ^ t * (1 + a / t) ^ (a - 1 / 2) * Real.exp (-a))
      atTop (𝓝 1) := by
    have hlim := ((h1.mul h2).mul_const (Real.exp (-a)))
    rwa [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlim
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-a))] with t ht
  have ht0 : 0 < t := (le_max_left 0 (-a)).trans_lt ht
  have hta : 0 < t + a := by linarith [(le_max_right (0 : ℝ) (-a)).trans_lt ht]
  have h1a : 0 < 1 + a / t := by
    have heq : 1 + a / t = (t + a) / t := by field_simp [ht0.ne']
    rw [heq]
    exact div_pos hta ht0
  have hadd : t + a = t * (1 + a / t) := by field_simp [ht0.ne']
  have hpow1 : (t + a) ^ (t + a - 1 / 2) =
      t ^ (t + a - 1 / 2) * (1 + a / t) ^ (t + a - 1 / 2) := by
    rw [hadd, mul_rpow ht0.le h1a.le]
  have hpow2 : (1 + a / t) ^ (t + a - 1 / 2) =
      (1 + a / t) ^ t * (1 + a / t) ^ (a - 1 / 2) := by
    rw [show t + a - 1 / 2 = t + (a - 1 / 2) by ring, rpow_add h1a]
  have hexp : Real.exp (-(t + a)) = Real.exp (-t) * Real.exp (-a) := by
    rw [show -(t + a) = -t + -a by ring, Real.exp_add]
  have hpi : √(2 * Real.pi) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have htp : t ^ (t + a - 1 / 2) ≠ 0 := (rpow_pos_of_pos ht0 _).ne'
  have het : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
  rw [hpow1, hpow2, hexp]
  field_simp [hpi, htp, het]

/-- **Continuous Gamma-ratio asymptotic limit**: for any `a, b : ℝ`,
`Gamma (t + a) / Gamma (t + b) / t ^ (a - b) → 1` as `t → +∞`. -/
theorem tendsto_Gamma_add_div_Gamma_add_mul_rpow (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ Gamma (t + a) / Gamma (t + b) / t ^ (a - b)) atTop (𝓝 1) := by
  let S : ℝ → ℝ := fun u ↦ √(2 * Real.pi) * u ^ (u - 1 / 2) * Real.exp (-u)
  let B : ℝ → ℝ → ℝ := fun c t ↦ √(2 * Real.pi) * t ^ (t + c - 1 / 2) * Real.exp (-t)
  have hGa : Tendsto (fun t : ℝ ↦ Gamma (t + a) / S (t + a)) atTop (𝓝 1) :=
    tendsto_Gamma_div_stirling_atTop.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
  have hGb : Tendsto (fun t : ℝ ↦ Gamma (t + b) / S (t + b)) atTop (𝓝 1) :=
    tendsto_Gamma_div_stirling_atTop.comp (tendsto_atTop_add_const_right atTop b tendsto_id)
  have hSa : Tendsto (fun t : ℝ ↦ S (t + a) / B a t) atTop (𝓝 1) :=
    tendsto_stirling_shift_ratio a
  have hSb : Tendsto (fun t : ℝ ↦ S (t + b) / B b t) atTop (𝓝 1) :=
    tendsto_stirling_shift_ratio b
  have hq : Tendsto
      (fun t : ℝ ↦ ((Gamma (t + a) / S (t + a)) * (S (t + a) / B a t)) /
        ((Gamma (t + b) / S (t + b)) * (S (t + b) / B b t)))
      atTop (𝓝 1) := by
    simpa [Pi.div_def] using ((hGa.mul hSa).div (hGb.mul hSb) (by norm_num))
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (max (-a) (-b)))] with t ht
  have ht0 : 0 < t := (le_max_left 0 _).trans_lt ht
  have hta : 0 < t + a := by
    linarith [((le_max_left (-a) (-b)).trans (le_max_right 0 _)).trans_lt ht]
  have htb : 0 < t + b := by
    linarith [((le_max_right (-a) (-b)).trans (le_max_right 0 _)).trans_lt ht]
  have hSa_ne : S (t + a) ≠ 0 := by dsimp [S]; positivity
  have hSb_ne : S (t + b) ≠ 0 := by dsimp [S]; positivity
  have hBa_ne : B a t ≠ 0 := by dsimp [B]; positivity
  have hBb_ne : B b t ≠ 0 := by dsimp [B]; positivity
  have hGb_ne : Gamma (t + b) ≠ 0 := (Gamma_pos_of_pos htb).ne'
  have ht_ab : t ^ (a - b) ≠ 0 := (rpow_pos_of_pos ht0 _).ne'
  have hB_ratio : B a t / B b t = t ^ (a - b) := by
    dsimp [B]
    have hpi : √(2 * Real.pi) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    have het : Real.exp (-t) ≠ 0 := (Real.exp_pos (-t)).ne'
    rw [show (√(2 * Real.pi) * t ^ (t + a - 1 / 2) * Real.exp (-t)) /
        (√(2 * Real.pi) * t ^ (t + b - 1 / 2) * Real.exp (-t)) =
        t ^ (t + a - 1 / 2) / t ^ (t + b - 1 / 2) by field_simp [hpi, het],
      ← rpow_sub ht0]
    congr 1
    ring
  calc ((Gamma (t + a) / S (t + a)) * (S (t + a) / B a t)) /
        ((Gamma (t + b) / S (t + b)) * (S (t + b) / B b t))
      = (Gamma (t + a) / Gamma (t + b)) / (B a t / B b t) := by
        field_simp [hSa_ne, hSb_ne, hBa_ne, hBb_ne, hGb_ne]
    _ = Gamma (t + a) / Gamma (t + b) / t ^ (a - b) := by rw [hB_ratio]

/-- **Continuous Gamma-ratio asymptotic equivalence**: for any `a, b : ℝ`,
`Gamma (t + a) / Gamma (t + b) ~ t ^ (a - b)` as `t → +∞`. -/
theorem isEquivalent_Gamma_add_div_Gamma (a b : ℝ) :
    (fun t : ℝ ↦ Gamma (t + a) / Gamma (t + b)) ~[atTop] fun t : ℝ ↦ t ^ (a - b) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_Gamma_add_div_Gamma_add_mul_rpow a b)

/-- **Natural-number Gamma-to-factorial asymptotic limit**: for any `ν : ℝ`,
`Gamma (n + ν) / n! / n ^ (ν - 1) → 1` as `n → ∞`. -/
theorem tendsto_Gamma_natCast_add_div_factorial_atTop (ν : ℝ) :
    Tendsto (fun n : ℕ ↦ Gamma ((n : ℝ) + ν) / (n.factorial : ℝ) / (n : ℝ) ^ (ν - 1))
      atTop (𝓝 1) := by
  have h := (tendsto_Gamma_add_div_Gamma_add_mul_rpow ν 1).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Gamma_nat_eq_factorial]

/-! ### Basset–Gamma comparison and large-order `Real.besselK` asymptotics -/

/-- Integrability of the rescaled Basset integrand `s ↦ s ^ (ν - 1) * exp (-s - z ^ 2 / (4 * s))`
on `(0, ∞)` for every `ν : ℝ` and `0 < z`. -/
theorem integrableOn_basset_rpow (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun s : ℝ ↦ s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s))) (Ioi 0) := by
  have himg : (fun s : ℝ ↦ (2 / z) * s) '' Ioi 0 = Ioi 0 := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos (by positivity) hs
    · refine ⟨(z / 2) * u, mul_pos (by positivity) hu, ?_⟩
      field_simp [hz.ne']
  have hinj : InjOn (fun s : ℝ ↦ (2 / z) * s) (Ioi 0) := by
    intro a _ b _ hab
    exact mul_left_cancel₀ (by positivity) hab
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ (2 / z) * x) (2 / z) (Ioi 0) s :=
    fun s _ ↦ (((hasDerivAt_id' s).const_mul (2 / z)).congr_deriv (mul_one _)).hasDerivWithinAt
  have hint := integrableOn_bassetMacdonald ν hz
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    at hint
  have hpow_pos : (0 : ℝ) < (2 / z) ^ ν := rpow_pos_of_pos (by positivity) ν
  refine IntegrableOn.congr_fun (hint.const_mul ((2 / z) ^ ν)⁻¹)
    (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  have hbase : ((2 / z) * s) ^ (ν - 1) = (2 / z) ^ (ν - 1) * s ^ (ν - 1) :=
    mul_rpow (by positivity) hs.le
  have hexp_arg : -(z / 2) * ((2 / z) * s + ((2 / z) * s)⁻¹) = -s - z ^ 2 / (4 * s) := by
    field_simp [hz.ne', hs.ne']
    ring
  have hcoef : (2 / z) ^ ν = (2 / z) * (2 / z) ^ (ν - 1) := by
    rw [mul_comm, ← rpow_add_one (by positivity), sub_add_cancel]
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 / z), hbase, hexp_arg]
  calc ((2 / z) ^ ν)⁻¹ * ((2 / z) * ((2 / z) ^ (ν - 1) * s ^ (ν - 1) *
        Real.exp (-s - z ^ 2 / (4 * s))))
      = ((2 / z) ^ ν)⁻¹ * ((2 / z) * (2 / z) ^ (ν - 1)) *
          (s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s))) := by ring
    _ = ((2 / z) ^ ν)⁻¹ * (2 / z) ^ ν *
          (s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s))) := by rw [← hcoef]
    _ = s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s)) := by
        rw [inv_mul_cancel₀ hpow_pos.ne', one_mul]

/-- **Rescaled Basset–Macdonald integral representation**: for every `ν : ℝ` and `0 < z`,
`K_ν(z) = (1 / 2) * (z / 2) ^ (-ν) * ∫ s in Ioi 0, s ^ (ν - 1) * exp (-s - z ^ 2 / (4 * s))`. -/
theorem besselK_eq_basset_rpow_integral {ν z : ℝ} (hz : 0 < z) :
    besselK ν z =
      (1 / 2) * (z / 2) ^ (-ν) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s)) := by
  let g : ℝ → ℝ := fun u ↦ u ^ (ν - 1) * Real.exp (-(z / 2) * (u + u⁻¹))
  have hscale := integral_comp_mul_left_Ioi g (0 : ℝ) (by positivity : (0 : ℝ) < 2 / z)
  rw [mul_zero, smul_eq_mul] at hscale
  have hu_eq : ∫ u in Ioi (0 : ℝ), g u = (2 / z) * ∫ s in Ioi (0 : ℝ), g ((2 / z) * s) := by
    have hc : (2 / z) ≠ 0 := by positivity
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hint_eq : ∫ s in Ioi (0 : ℝ), g ((2 / z) * s) =
      (2 / z) ^ (ν - 1) *
        ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [g]
    have hbase : ((2 / z) * s) ^ (ν - 1) = (2 / z) ^ (ν - 1) * s ^ (ν - 1) :=
      mul_rpow (by positivity) hs.le
    have hexp_arg : -(z / 2) * ((2 / z) * s + ((2 / z) * s)⁻¹) = -s - z ^ 2 / (4 * s) := by
      field_simp [hz.ne', hs.ne']
      ring
    rw [hbase, hexp_arg]
    ring
  have hpow : (2 / z) * (2 / z) ^ (ν - 1) = (z / 2) ^ (-ν) := by
    have h1 : (2 / z) * (2 / z) ^ (ν - 1) = (2 / z) ^ ν := by
      rw [mul_comm, ← rpow_add_one (by positivity), sub_add_cancel]
    rw [h1, show 2 / z = (z / 2)⁻¹ by field_simp [hz.ne'], inv_rpow (by positivity),
      rpow_neg (by positivity)]
  rw [besselK_eq_basset_integral ν hz]
  change (1 / 2) * ∫ u in Ioi (0 : ℝ), g u = _
  rw [hu_eq, hint_eq, ← mul_assoc, ← mul_assoc, mul_assoc (1 / 2), hpow]

/-- **Basset–Gamma upper bound**: for `0 < ν` and `0 < z`,
`besselK ν z ≤ (1 / 2) * (z / 2) ^ (-ν) * Gamma ν`. -/
theorem besselK_le_half_div_rpow_mul_Gamma {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    besselK ν z ≤ (1 / 2) * (z / 2) ^ (-ν) * Gamma ν := by
  rw [besselK_eq_basset_rpow_integral hz, Gamma_eq_integral hν]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_basset_rpow ν hz) (GammaIntegral_convergent hν)
    measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hexp : Real.exp (-s - z ^ 2 / (4 * s)) ≤ Real.exp (-s) := by
    refine Real.exp_le_exp.mpr ?_
    have hq : 0 ≤ z ^ 2 / (4 * s) := by positivity
    linarith
  have hs_nn : 0 ≤ s ^ (ν - 1) := rpow_nonneg hs.le _
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hexp hs_nn

/-- **Basset–Gamma lower bound**: for `1 < ν` and `0 < z`,
`(1 - z ^ 2 / (4 * (ν - 1))) * ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν) ≤ besselK ν z`. -/
theorem sub_mul_Gamma_le_besselK {ν z : ℝ} (hν : 1 < ν) (hz : 0 < z) :
    (1 - z ^ 2 / (4 * (ν - 1))) * ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν) ≤ besselK ν z := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := sub_pos.mpr hν
  let I : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s))
  have hsub : Gamma ν - I =
      ∫ s in Ioi (0 : ℝ),
        (Real.exp (-s) * s ^ (ν - 1) - s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s))) := by
    rw [Gamma_eq_integral hν0]
    exact (integral_sub (GammaIntegral_convergent hν0) (integrableOn_basset_rpow ν hz)).symm
  have hdiff_le : Gamma ν - I ≤ (z ^ 2 / 4) * Gamma (ν - 1) := by
    rw [hsub, Gamma_eq_integral hν1, ← integral_const_mul]
    refine setIntegral_mono_on
      ((GammaIntegral_convergent hν0).sub (integrableOn_basset_rpow ν hz))
      ((GammaIntegral_convergent hν1).const_mul (z ^ 2 / 4))
      measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hexp_bound : 1 - Real.exp (-(z ^ 2 / (4 * s))) ≤ z ^ 2 / (4 * s) := by
      linarith [add_one_le_exp (-(z ^ 2 / (4 * s)))]
    have hsplit : Real.exp (-s) * s ^ (ν - 1) - s ^ (ν - 1) * Real.exp (-s - z ^ 2 / (4 * s)) =
        (Real.exp (-s) * s ^ (ν - 1)) * (1 - Real.exp (-(z ^ 2 / (4 * s)))) := by
      rw [show -s - z ^ 2 / (4 * s) = -s + -(z ^ 2 / (4 * s)) by ring, Real.exp_add]
      ring
    have hrpow : s ^ (ν - 1) * (z ^ 2 / (4 * s)) = (z ^ 2 / 4) * s ^ ((ν - 1) - 1) := by
      have hsub : s ^ ((ν - 1) - 1) = s ^ (ν - 1) / s := by rw [rpow_sub hs, rpow_one]
      rw [hsub]
      ring
    rw [hsplit]
    calc (Real.exp (-s) * s ^ (ν - 1)) * (1 - Real.exp (-(z ^ 2 / (4 * s))))
        ≤ (Real.exp (-s) * s ^ (ν - 1)) * (z ^ 2 / (4 * s)) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = Real.exp (-s) * (s ^ (ν - 1) * (z ^ 2 / (4 * s))) := by ring
      _ = (z ^ 2 / 4) * (Real.exp (-s) * s ^ ((ν - 1) - 1)) := by rw [hrpow]; ring
  have hrec : Gamma ν = (ν - 1) * Gamma (ν - 1) := by
    simpa [sub_add_cancel] using Gamma_add_one hν1.ne'
  have hGamma_sub : (z ^ 2 / 4) * Gamma (ν - 1) = (z ^ 2 / (4 * (ν - 1))) * Gamma ν := by
    rw [hrec]
    field_simp [hν1.ne']
  have hI_lower : (1 - z ^ 2 / (4 * (ν - 1))) * Gamma ν ≤ I := by
    rw [hGamma_sub] at hdiff_le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hI_lower (by positivity : 0 ≤ (1 / 2) * (z / 2) ^ (-ν))
  rw [besselK_eq_basset_rpow_integral hz]
  dsimp only [I] at hmul
  linarith

/-- **Basset–Gamma asymptotic ratio limit**: for any `z > 0`,
`besselK ν z / ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν) → 1` as `ν → +∞`. -/
theorem tendsto_besselK_div_half_rpow_mul_Gamma {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ν : ℝ ↦ besselK ν z / ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν)) atTop (𝓝 1) := by
  have h_lower : Tendsto (fun ν : ℝ ↦ 1 - z ^ 2 / (4 * (ν - 1))) atTop (𝓝 1) := by
    have hden : Tendsto (fun ν : ℝ ↦ 4 * (ν - 1)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop (by norm_num)
    have hdiv : Tendsto (fun ν : ℝ ↦ z ^ 2 / (4 * (ν - 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with ν hν
    have hpos : 0 < (1 / 2) * (z / 2) ^ (-ν) * Gamma ν :=
      mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))
    exact (le_div_iff₀ hpos).mpr (sub_mul_Gamma_le_besselK hν hz)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hpos : 0 < (1 / 2) * (z / 2) ^ (-ν) * Gamma ν :=
      mul_pos (by positivity) (Gamma_pos_of_pos hν)
    exact (div_le_one hpos).mpr (besselK_le_half_div_rpow_mul_Gamma hν hz)

private lemma half_rpow_mul_stirling_eq {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    ((1 / 2) * (z / 2) ^ (-ν)) * (√(2 * Real.pi) * ν ^ (ν - 1 / 2) * Real.exp (-ν)) =
      √(Real.pi / (2 * ν)) * (Real.exp 1 * z / (2 * ν)) ^ (-ν) := by
  have hsqrt_part : (1 / 2) * √(2 * Real.pi) * ν ^ (-(1 / 2 : ℝ)) = √(Real.pi / (2 * ν)) := by
    have hnu_half : ν ^ (-(1 / 2 : ℝ)) = (√ν)⁻¹ := by
      rw [rpow_neg hν.le, sqrt_eq_rpow]
    rw [hnu_half]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt hν.le,
      sq_sqrt (by positivity)]
    field_simp [hν.ne']
  have hrpow_nu : ν ^ (ν - 1 / 2) = ν ^ ν * ν ^ (-(1 / 2 : ℝ)) := by
    rw [show ν - 1 / 2 = ν + -(1 / 2 : ℝ) by ring, rpow_add hν]
  have hexp_part : Real.exp (-ν) = (Real.exp 1) ^ (-ν) := by
    rw [← exp_one_rpow]
  have hnu_inv : ν ^ ν = (ν⁻¹) ^ (-ν) := by
    rw [inv_rpow hν.le, rpow_neg hν.le, inv_inv]
  have hpow_part : (z / 2) ^ (-ν) * ν ^ ν * Real.exp (-ν) =
      (Real.exp 1 * z / (2 * ν)) ^ (-ν) := by
    rw [hexp_part, hnu_inv, ← mul_rpow (by positivity) (by positivity),
      ← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hν.ne']
  rw [hrpow_nu]
  calc ((1 / 2) * (z / 2) ^ (-ν)) *
        (√(2 * Real.pi) * (ν ^ ν * ν ^ (-(1 / 2 : ℝ))) * Real.exp (-ν))
      = ((1 / 2) * √(2 * Real.pi) * ν ^ (-(1 / 2 : ℝ))) *
          ((z / 2) ^ (-ν) * ν ^ ν * Real.exp (-ν)) := by ring
    _ = √(Real.pi / (2 * ν)) * (Real.exp 1 * z / (2 * ν)) ^ (-ν) := by
        rw [hsqrt_part, hpow_part]

/-- **Large-order asymptotic limit of `Real.besselK`**: for any fixed `z > 0`,
`besselK ν z / (√(π / (2 * ν)) * (e * z / (2 * ν)) ^ (-ν)) → 1` as `ν → +∞`. -/
theorem tendsto_besselK_div_largeOrder_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto
      (fun ν : ℝ ↦
        besselK ν z / (√(Real.pi / (2 * ν)) * (Real.exp 1 * z / (2 * ν)) ^ (-ν)))
      atTop (𝓝 1) := by
  have hprod : Tendsto
      (fun ν : ℝ ↦
        (besselK ν z / ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν)) *
          (Gamma ν / (√(2 * Real.pi) * ν ^ (ν - 1 / 2) * Real.exp (-ν))))
      atTop (𝓝 1) := by
    simpa using (tendsto_besselK_div_half_rpow_mul_Gamma hz).mul tendsto_Gamma_div_stirling_atTop
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have hG : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have hzpow : (1 / 2) * (z / 2) ^ (-ν) ≠ 0 := by positivity
  have hst : √(2 * Real.pi) * ν ^ (ν - 1 / 2) * Real.exp (-ν) ≠ 0 := by positivity
  calc (besselK ν z / ((1 / 2) * (z / 2) ^ (-ν) * Gamma ν)) *
        (Gamma ν / (√(2 * Real.pi) * ν ^ (ν - 1 / 2) * Real.exp (-ν)))
      = besselK ν z /
          (((1 / 2) * (z / 2) ^ (-ν)) *
            (√(2 * Real.pi) * ν ^ (ν - 1 / 2) * Real.exp (-ν))) := by
        field_simp [hG, hzpow, hst]
    _ = besselK ν z / (√(Real.pi / (2 * ν)) * (Real.exp 1 * z / (2 * ν)) ^ (-ν)) := by
        rw [half_rpow_mul_stirling_eq hν hz]

/-- **Large-order asymptotic equivalence of `Real.besselK`**: for any fixed `z > 0`,
`besselK ν z ~ √(π / (2 * ν)) * (e * z / (2 * ν)) ^ (-ν)` as `ν → +∞`. -/
theorem isEquivalent_besselK_largeOrder {z : ℝ} (hz : 0 < z) :
    (fun ν : ℝ ↦ besselK ν z) ~[atTop]
      fun ν : ℝ ↦ √(Real.pi / (2 * ν)) * (Real.exp 1 * z / (2 * ν)) ^ (-ν) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_besselK_div_largeOrder_atTop hz)

/-! ### Concrete and sharpness witnesses -/

/-- Non-vacuous explicit two-sided numerical bracket at `ν = 10` and `z = 2`:
`161280 ≤ besselK 10 2 ≤ 181440`. -/
theorem besselK_largeOrder_bounds_witness :
    (161280 : ℝ) ≤ besselK 10 2 ∧ besselK 10 2 ≤ 181440 := by
  have hG10 : Gamma 10 = 362880 := by
    have hfac : (9 : ℕ).factorial = 362880 := by decide
    rw [show (10 : ℝ) = ((9 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial, hfac]
    norm_num
  have hlo := sub_mul_Gamma_le_besselK (ν := 10) (z := 2) (by norm_num) (by norm_num)
  have hhi := besselK_le_half_div_rpow_mul_Gamma (ν := 10) (z := 2) (by norm_num) (by norm_num)
  rw [hG10] at hlo hhi
  norm_num at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Sharpness witness for `0 < ν` in `Real.besselK_le_half_div_rpow_mul_Gamma`: at `ν = -1 / 2`
and `z = 2`, the Gamma comparison upper bound fails because
`Gamma (-1 / 2) < 0 < besselK (-1 / 2) 2`. -/
theorem besselK_neg_one_half_gt_Gamma_witness :
    (1 / 2 : ℝ) * (2 / 2 : ℝ) ^ (-(-1 / 2 : ℝ)) * Gamma (-1 / 2) < besselK (-1 / 2) 2 := by
  have hK : 0 < besselK (-1 / 2) 2 := besselK_pos (-1 / 2) (by norm_num)
  have hG : Gamma (-1 / 2) < 0 := Gamma_neg_one_half_neg
  have hpow : 0 < (1 / 2 : ℝ) * (2 / 2 : ℝ) ^ (-(-1 / 2 : ℝ)) := by norm_num
  have hneg : (1 / 2 : ℝ) * (2 / 2 : ℝ) ^ (-(-1 / 2 : ℝ)) * Gamma (-1 / 2) < 0 :=
    mul_neg_of_pos_of_neg hpow hG
  exact hneg.trans hK

/-- Sharpness witness for `1 < ν` in `Real.sub_mul_Gamma_le_besselK`: at `ν = 1 / 2` and `z = 2`,
the lower-bound prefactor equals `3 > 1`, so the lower bound exceeds `besselK (1 / 2) 2`. -/
theorem besselK_one_half_lt_sub_mul_Gamma_witness :
    besselK (1 / 2) 2 <
      (1 - (2 : ℝ) ^ 2 / (4 * ((1 / 2 : ℝ) - 1))) *
        ((1 / 2) * (2 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * Gamma (1 / 2)) := by
  have hub := besselK_le_half_div_rpow_mul_Gamma (ν := 1 / 2) (z := 2) (by norm_num) (by norm_num)
  have hG : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  norm_num at hub ⊢
  linarith

end Real

end
