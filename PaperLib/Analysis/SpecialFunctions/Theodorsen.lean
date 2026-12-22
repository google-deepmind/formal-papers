module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Theodorsen's Lift Deficiency Function and Macdonald–Hankel Representations

Analytic theory of Theodorsen's unsteady aerodynamics lift deficiency function on both the open
right half-plane `{s : ℂ | 0 < s.re}` and the positive imaginary axis `i σ` (`σ > 0`), together
with the Schläfli–Wu hyperbolic integral representations on `(-∞, -1)` and the Joukowski inverse
kernel integral identity:

1. **Real-axis strict order monotonicity and `Real.theodorsenReal`**: strict order monotonicity
   `K_μ(x) < K_ν(x)` for `0 ≤ μ < ν` and `0 < x`, yielding `1 / 2 < C_{\mathbb{R}}(x) < 1`,
   `C^∞`-smoothness on `(0, ∞)`, and the quasi-steady limit `lim_{x → 0⁺} C_{\mathbb{R}}(x) = 1`.
2. **Right-half-plane Theodorsen function `Complex.theodorsenRightHalf`**: radial modified Bessel
   energy identity establishing `Re(K_1(s) conj(K_0(s))) > 0` on `{s : ℂ | 0 < s.re}`, hence
   unconditional nonvanishing of `K_0(s)`, `K_1(s)`, and `K_1(s) + K_0(s)`, complex analyticity
   and `C^∞`-smoothness on `{s : ℂ | 0 < s.re}`, and the strict disk bound
   `‖C(s) - 1 / 2‖ < 1 / 2` (in particular `0 < Re(C(s)) < 1` and `‖C(s)‖ < 1`).
3. **Schläfli–Wu hyperbolic integrals and Joukowski kernel identity**: exact integral formulas
   `K_0(s) = ∫_{-∞}^{-1} e^{s z} / √(z^2 - 1) dz` and
   `K_1(s) = s ∫_{-∞}^{-1} e^{s z} √(z^2 - 1) dz` on `{s : ℂ | 0 < s.re}`, the inner inverse
   `Real.joukowskiInnerInv z = z + √(z^2 - 1)` of `(ζ + ζ⁻¹) / 2 = z` on `(-∞, -1)`, its partial
   fraction decomposition, and the exact evaluation
   `s ∫_{-∞}^{-1} e^{s (z + 1)} / (ζ(z) + 1) dz = (1 + s e^s (K_1(s) + K_0(s))) / 2`, together
   with non-equality lemmas for the opposite-sign variants.
4. **Imaginary-axis Macdonald continuation `Complex.besselKIntImagAxis` and oscillatory Theodorsen
   function `Complex.theodorsen`**: integer-order Hankel continuation
   `K_n^{\mathrm{im}}(σ) = -(π i / 2) (-i)^n H_n^{(2)}(σ)` with reflection symmetry, derivative
   and three-term recurrences, Bessel ODE, and nonvanishing on `(0, ∞)`; Lommel-Wronskian
   nonvanishing of `H_1^{(2)}(σ) + i H_0^{(2)}(σ)`, exact `J_0, J_1, Y_0, Y_1` decompositions of
   `Re(C(σ))` and `Im(C(σ))`, the disk identity
   `Re(C(σ)) - ‖C(σ)‖^2 = (2 / (π σ)) / ‖H_1^{(2)}(σ) + i H_0^{(2)}(σ)‖^2 > 0`, `C^∞`-smoothness
   on `(0, ∞)`, and the quasi-steady limit `lim_{σ → 0⁺} C(σ) = 1`.

## Main declarations

* `Real.besselK_strictMono_left`, `Real.besselK_zero_lt_besselK_one`, `Real.theodorsenReal`,
  `Real.theodorsenReal_def`, `Real.besselK_one_add_besselK_zero_pos`,
  `Real.one_half_lt_theodorsenReal`, `Real.theodorsenReal_lt_one`,
  `Real.contDiffOn_theodorsenReal_Ioi`, `Real.tendsto_theodorsenReal_nhdsGT_zero`,
  `Real.theodorsenReal_one_mem_Ioo`.
* `Complex.theodorsenRightHalf`, `Complex.theodorsenRightHalf_def`,
  `Complex.theodorsenRightHalf_ofReal`, `Complex.re_besselK_one_mul_star_besselK_zero_pos`,
  `Complex.besselK_zero_ne_zero`, `Complex.besselK_one_ne_zero`,
  `Complex.besselK_one_add_besselK_zero_ne_zero`, `Complex.differentiableOn_theodorsenRightHalf`,
  `Complex.analyticOnNhd_theodorsenRightHalf`, `Complex.contDiffOn_theodorsenRightHalf`,
  `Complex.norm_theodorsenRightHalf_sub_half_lt_half`, `Complex.re_theodorsenRightHalf_pos`,
  `Complex.re_theodorsenRightHalf_lt_one`, `Complex.norm_theodorsenRightHalf_lt_one`.
* `Real.joukowskiInnerInv`, `Real.joukowskiInnerInv_def`, `Real.joukowskiInnerInv_mem_Ioo`,
  `Real.joukowskiInnerInv_add_inv_div_two`, `Real.inv_joukowskiInnerInv_add_one`,
  `Real.inv_joukowskiInnerInv_add_one_ne_sub_inv_sqrt`,
  `Complex.integrableOn_exp_mul_div_sqrt_Iio_neg_one`,
  `Complex.besselK_zero_eq_integral_lt_neg_one`,
  `Complex.integrableOn_exp_mul_sqrt_Iio_neg_one`,
  `Complex.besselK_one_eq_integral_lt_neg_one`,
  `Complex.integrableOn_exp_mul_div_joukowskiInnerInv_add_one`,
  `Complex.mul_integral_exp_div_joukowskiInnerInv_add_one`,
  `Complex.mul_integral_exp_div_joukowskiInnerInv_add_one_ne_sub`.
* `Complex.besselKIntImagAxis`, `Complex.besselKIntImagAxis_def`,
  `Complex.besselKIntImagAxis_zero`, `Complex.besselKIntImagAxis_one`,
  `Complex.besselKIntImagAxis_neg_int`, `Complex.besselKIntImagAxis_ne_zero`,
  `Complex.contDiffAt_besselKIntImagAxis`, `Complex.hasDerivAt_besselKIntImagAxis_div`,
  `Complex.deriv_besselKIntImagAxis_zero`, `Complex.besselKIntImagAxis_add_one_sub_sub_one`,
  `Complex.sq_mul_deriv_deriv_besselKIntImagAxis_add`.
* `Complex.theodorsen`, `Complex.theodorsen_def`, `Complex.theodorsen_eq_besselKIntImagAxis`,
  `Complex.im_star_hankelH2Int_zero_mul_one`, `Complex.im_star_hankelH2Int_zero_mul_denom`,
  `Complex.norm_sq_hankelH2Int_one_add_I_mul_zero`,
  `Complex.hankelH2Int_one_add_I_mul_zero_ne_zero`,
  `Complex.besselKIntImagAxis_one_add_zero_ne_zero`, `Complex.re_theodorsen_eq_besselJY`,
  `Complex.im_theodorsen_eq_besselJY`, `Complex.re_theodorsen_eq_norm_sq`,
  `Complex.re_theodorsen_sub_norm_sq`, `Complex.norm_theodorsen_sub_half_lt_half`,
  `Complex.re_theodorsen_pos`, `Complex.re_theodorsen_lt_one`, `Complex.theodorsen_ne_zero`,
  `Complex.norm_theodorsen_lt_one`, `Complex.contDiffAt_theodorsen`,
  `Complex.contDiffOn_theodorsen_Ioi`, `Complex.tendsto_theodorsen_nhdsGT_zero`,
  `Complex.theodorsen_one_spec`.

## References

* Peter J. Baddoo, Nicholas J. Moore, Anand U. Oza, Darren G. Crowdy, *Generalization of
  waving-plate theory to multiple interacting swimmers*, arXiv:2106.09167 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff Real

/-! ### Real-axis strict order monotonicity and `Real.theodorsenReal` -/

namespace Real

/-- Strict order monotonicity of `Real.besselK` on `[0, ∞)`: for `0 < x` and `0 ≤ μ < ν`,
`Real.besselK μ x < Real.besselK ν x`. -/
theorem besselK_strictMono_left {μ ν x : ℝ} (hx : 0 < x) (hμ : 0 ≤ μ) (hμν : μ < ν) :
    besselK μ x < besselK ν x := by
  have hsub : besselK ν x - besselK μ x =
      ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * (cosh (ν * t) - cosh (μ * t)) := by
    rw [besselK_def, besselK_def, ← integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
      (integrableOn_exp_neg_mul_cosh_mul_cosh μ hx)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hpos_pt : ∀ t ∈ Ioi (0 : ℝ), 0 < exp (-x * cosh t) * (cosh (ν * t) - cosh (μ * t)) := by
    intro t (ht : 0 < t)
    refine mul_pos (exp_pos _) ?_
    have hdiff : cosh (ν * t) - cosh (μ * t) =
        (exp (ν * t) - exp (μ * t)) * (1 - exp (-(μ * t + ν * t))) / 2 := by
      have he1 : exp (ν * t) * exp (-(μ * t + ν * t)) = exp (-(μ * t)) := by
        rw [← exp_add]; congr 1; ring
      have he2 : exp (μ * t) * exp (-(μ * t + ν * t)) = exp (-(ν * t)) := by
        rw [← exp_add]; congr 1; ring
      rw [cosh_eq, cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]; ring
    have h1 : 0 < exp (ν * t) - exp (μ * t) :=
      sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hμν ht))
    have h2 : 0 < 1 - exp (-(μ * t + ν * t)) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
    rw [hdiff]; positivity
  have hint : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * (cosh (ν * t) - cosh (μ * t)))
      (Ioi 0) :=
    ((integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).sub
      (integrableOn_exp_neg_mul_cosh_mul_cosh μ hx)).congr_fun
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hpos : 0 < besselK ν x - besselK μ x := by
    rw [hsub, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub_supp : Ioi (0 : ℝ) ⊆
          (Function.support fun t : ℝ ↦ exp (-x * cosh t) * (cosh (ν * t) - cosh (μ * t))) ∩
            Ioi 0 :=
        fun t ht ↦ ⟨(hpos_pt t ht).ne', ht⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub_supp)
    · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦
        (hpos_pt t ht).le
    · exact hint
  linarith

/-- Strict order inequality `Real.besselK 0 x < Real.besselK 1 x` for all `0 < x`. -/
theorem besselK_zero_lt_besselK_one {x : ℝ} (hx : 0 < x) : besselK 0 x < besselK 1 x :=
  besselK_strictMono_left hx le_rfl zero_lt_one

/-- Real-axis Theodorsen lift deficiency function `K_1(x) / (K_1(x) + K_0(x))` on `(0, ∞)`. -/
@[pp_nodot]
def theodorsenReal (x : ℝ) : ℝ := besselK 1 x / (besselK 1 x + besselK 0 x)

/-- Unfolding formula for `Real.theodorsenReal`. -/
theorem theodorsenReal_def (x : ℝ) :
    theodorsenReal x = besselK 1 x / (besselK 1 x + besselK 0 x) := by rfl

/-- Strict positivity of the real Theodorsen denominator `K_1(x) + K_0(x) > 0` for `0 < x`. -/
theorem besselK_one_add_besselK_zero_pos {x : ℝ} (hx : 0 < x) :
    0 < besselK 1 x + besselK 0 x :=
  add_pos (besselK_pos 1 hx) (besselK_pos 0 hx)

/-- Nonvanishing of the real Theodorsen denominator `K_1(x) + K_0(x) ≠ 0` for `0 < x`. -/
theorem besselK_one_add_besselK_zero_ne_zero {x : ℝ} (hx : 0 < x) :
    besselK 1 x + besselK 0 x ≠ 0 :=
  (besselK_one_add_besselK_zero_pos hx).ne'

/-- Strict lower bound `1 / 2 < Real.theodorsenReal x` for all `0 < x`. -/
theorem one_half_lt_theodorsenReal {x : ℝ} (hx : 0 < x) : (1 / 2 : ℝ) < theodorsenReal x := by
  rw [theodorsenReal_def, div_lt_div_iff₀ zero_lt_two (besselK_one_add_besselK_zero_pos hx)]
  linarith [besselK_zero_lt_besselK_one hx]

/-- Strict positivity `0 < Real.theodorsenReal x` for all `0 < x`. -/
theorem theodorsenReal_pos {x : ℝ} (hx : 0 < x) : 0 < theodorsenReal x :=
  lt_trans (by norm_num) (one_half_lt_theodorsenReal hx)

/-- Strict upper bound `Real.theodorsenReal x < 1` for all `0 < x`. -/
theorem theodorsenReal_lt_one {x : ℝ} (hx : 0 < x) : theodorsenReal x < 1 := by
  rw [theodorsenReal_def, div_lt_one (besselK_one_add_besselK_zero_pos hx)]
  linarith [besselK_pos 0 hx]

/-- `Real.theodorsenReal` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_theodorsenReal_Ioi : ContDiffOn ℝ ∞ theodorsenReal (Ioi 0) :=
  (contDiffOn_besselK_Ioi 1).div ((contDiffOn_besselK_Ioi 1).add (contDiffOn_besselK_Ioi 0))
    fun _ hx ↦ besselK_one_add_besselK_zero_ne_zero hx

/-- Quasi-steady small-argument limit `lim_{x → 0⁺} Real.theodorsenReal x = 1`. -/
theorem tendsto_theodorsenReal_nhdsGT_zero : Tendsto theodorsenReal (𝓝[>] 0) (𝓝 1) := by
  have hk1 : Tendsto (fun x : ℝ ↦ x * besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have hC := Complex.tendsto_pow_mul_besselK_nat_nhdsGT_zero (n := 1) le_rfl (β := 1) (by simp)
    have hre := (Complex.continuous_re.tendsto _).comp hC
    have hlim : (((2 : ℂ) ^ (1 - 1) * (((1 - 1).factorial : ℕ) : ℂ) / (1 : ℂ) ^ 1).re) = 1 := by
      simp
    rw [hlim] at hre
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]
    simp [Complex.besselK_ofReal]
  have hk0 : Tendsto (fun x : ℝ ↦ x * besselK 0 x) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ x * (log (2 / x) + exp (-1))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x * log x) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have h2 : Tendsto (fun x : ℝ ↦ x * (log 2 + exp (-1))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun x : ℝ ↦ x * (log 2 + exp (-1))).tendsto
          0).mono_left nhdsWithin_le_nhds
      have hsub : Tendsto (fun x : ℝ ↦ x * (log 2 + exp (-1)) - x * log x) (𝓝[>] 0) (𝓝 0) := by
        simpa using h2.sub h1
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [log_div two_ne_zero hx.ne']; ring
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact (mul_pos hx (besselK_pos 0 hx)).le
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with x hx
      exact mul_le_mul_of_nonneg_left
        (besselK_zero_le_log_two_div_add_exp_neg_one hx.1 hx.2.le) hx.1.le
  have hdiv : Tendsto (fun x : ℝ ↦ (x * besselK 1 x) / (x * besselK 1 x + x * besselK 0 x))
      (𝓝[>] 0) (𝓝 1) := by
    have h := hk1.div (hk1.add hk0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa [Pi.div_def, Pi.add_def] using h
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [theodorsenReal_def, ← mul_add, mul_div_mul_left _ _ hx.ne']

/-- Specialization at `x = 1`: `1 / 2 < Real.theodorsenReal 1 < 1`. -/
theorem theodorsenReal_one_mem_Ioo : (1 / 2 : ℝ) < theodorsenReal 1 ∧ theodorsenReal 1 < 1 :=
  ⟨one_half_lt_theodorsenReal zero_lt_one, theodorsenReal_lt_one zero_lt_one⟩

/-! ### Inner inverse of the Joukowski map on `(-∞, -1)` -/

/-- Inner inverse `z ↦ z + √(z^2 - 1)` of the Joukowski map `ζ ↦ (ζ + ζ⁻¹) / 2` on `(-∞, -1)`,
mapping `(-∞, -1)` into the unit-disc real interval `(-1, 0)`. -/
def joukowskiInnerInv (z : ℝ) : ℝ := z + √(z ^ 2 - 1)

/-- Unfolding formula for `Real.joukowskiInnerInv`. -/
theorem joukowskiInnerInv_def (z : ℝ) : joukowskiInnerInv z = z + √(z ^ 2 - 1) := by rfl

/-- For `z < -1`, `Real.joukowskiInnerInv z` lies in `(-1, 0)`. -/
theorem joukowskiInnerInv_mem_Ioo {z : ℝ} (hz : z < -1) :
    joukowskiInnerInv z ∈ Ioo (-1 : ℝ) 0 := by
  have hsq : 0 < z ^ 2 - 1 := by nlinarith
  have hlt : √(z ^ 2 - 1) < -z := by
    rw [sqrt_lt' (by linarith)]; nlinarith
  have hprod : (z + √(z ^ 2 - 1)) * (z - √(z ^ 2 - 1)) = 1 := by
    nlinarith [sq_sqrt hsq.le]
  have hgt : -1 < z + √(z ^ 2 - 1) := by
    have hneg : z - √(z ^ 2 - 1) < -1 := by linarith [sqrt_pos.mpr hsq]
    nlinarith
  exact ⟨hgt, by rw [joukowskiInnerInv_def]; linarith⟩

/-- Right-inverse identity: for `z < -1`, `(ζ + ζ⁻¹) / 2 = z` where `ζ = joukowskiInnerInv z`. -/
theorem joukowskiInnerInv_add_inv_div_two {z : ℝ} (hz : z < -1) :
    (joukowskiInnerInv z + (joukowskiInnerInv z)⁻¹) / 2 = z := by
  have hsq : 0 ≤ z ^ 2 - 1 := by nlinarith
  have hprod : joukowskiInnerInv z * (z - √(z ^ 2 - 1)) = 1 := by
    rw [joukowskiInnerInv_def]; nlinarith [sq_sqrt hsq]
  have hinv : (joukowskiInnerInv z)⁻¹ = z - √(z ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hprod
  rw [hinv, joukowskiInnerInv_def]; ring

/-- Exact partial-fraction decomposition of `(joukowskiInnerInv z + 1)⁻¹` for `z < -1`:
`(z + √(z^2 - 1) + 1)⁻¹ = (1 - z / √(z^2 - 1) + (√(z^2 - 1))⁻¹) / 2`. -/
theorem inv_joukowskiInnerInv_add_one {z : ℝ} (hz : z < -1) :
    (joukowskiInnerInv z + 1)⁻¹ = (1 - z / √(z ^ 2 - 1) + (√(z ^ 2 - 1))⁻¹) / 2 := by
  have hsq : 0 < z ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < √(z ^ 2 - 1) := sqrt_pos.mpr hsq
  refine inv_eq_of_mul_eq_one_right ?_
  rw [joukowskiInnerInv_def]
  field_simp [hsqrt_pos.ne']
  nlinarith [sq_sqrt hsq.le]

/-- Non-equality with the opposite-sign partial fraction: for every `z < -1`,
`(joukowskiInnerInv z + 1)⁻¹ ≠ (1 - z / √(z^2 - 1) - (√(z^2 - 1))⁻¹) / 2`. -/
theorem inv_joukowskiInnerInv_add_one_ne_sub_inv_sqrt {z : ℝ} (hz : z < -1) :
    (joukowskiInnerInv z + 1)⁻¹ ≠ (1 - z / √(z ^ 2 - 1) - (√(z ^ 2 - 1))⁻¹) / 2 := by
  rw [inv_joukowskiInnerInv_add_one hz]
  have hpos : 0 < (√(z ^ 2 - 1))⁻¹ := inv_pos.mpr (sqrt_pos.mpr (by nlinarith))
  intro heq
  linarith

end Real

/-! ### Right-half-plane Theodorsen function `Complex.theodorsenRightHalf` -/

namespace Complex

/-- Complex Theodorsen lift deficiency function `K_1(s) / (K_1(s) + K_0(s))` on the open right
half-plane `{s : ℂ | 0 < s.re}`. -/
@[pp_nodot]
def theodorsenRightHalf (s : ℂ) : ℂ := besselK 1 s / (besselK 1 s + besselK 0 s)

/-- Unfolding formula for `Complex.theodorsenRightHalf`. -/
theorem theodorsenRightHalf_def (s : ℂ) :
    theodorsenRightHalf s = besselK 1 s / (besselK 1 s + besselK 0 s) := by rfl

/-- Unconditional real-axis compatibility:
`Complex.theodorsenRightHalf (x : ℂ) = (Real.theodorsenReal x : ℂ)`. -/
@[simp, grind =]
theorem theodorsenRightHalf_ofReal (x : ℝ) :
    theodorsenRightHalf (x : ℂ) = (Real.theodorsenReal x : ℂ) := by
  rw [theodorsenRightHalf_def, Real.theodorsenReal_def]
  simp [besselK_ofReal]

private lemma norm_besselK_zero_mul_le_exp {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 1 ≤ r) :
    ‖besselK 0 (s * (r : ℂ))‖ ≤ √(2 / s.re) * Real.exp (-s.re * r) := by
  have hsr : 0 < (s * (r : ℂ)).re := by simpa [mul_re] using mul_pos hs (zero_lt_one.trans_le hr)
  have h1 := (norm_besselK_le 0 (s * (r : ℂ))).trans
    (Real.besselK_zero_le_sqrt_two_div_mul_exp_neg hsr)
  have hre : (s * (r : ℂ)).re = s.re * r := by simp
  rw [hre] at h1
  have hsq : √(2 / (s.re * r)) ≤ √(2 / s.re) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two hs (le_mul_of_one_le_right hs.le hr))
  calc ‖besselK 0 (s * (r : ℂ))‖
      ≤ √(2 / (s.re * r)) * Real.exp (-(s.re * r)) := h1
    _ ≤ √(2 / s.re) * Real.exp (-s.re * r) := by
        rw [show -(s.re * r) = -s.re * r by ring]
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma norm_besselK_one_mul_le_exp {s : ℂ} (hs : 0 < s.re) {r : ℝ} (hr : 1 ≤ r) :
    ‖besselK 1 (s * (r : ℂ))‖ ≤
      (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re))) * Real.exp (-s.re * r) := by
  have hsr : 0 < (s * (r : ℂ)).re := by simpa [mul_re] using mul_pos hs (zero_lt_one.trans_le hr)
  have h1 := (norm_besselK_le 1 (s * (r : ℂ))).trans
    (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hsr)
  have hre : (s * (r : ℂ)).re = s.re * r := by simp
  rw [hre, one_pow, Real.exp_add] at h1
  have hsq : √(2 * Real.pi / (s.re * r)) ≤ √(2 * Real.pi / s.re) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hs
      (le_mul_of_one_le_right hs.le hr))
  have hexp : Real.exp (1 / (2 * (s.re * r))) ≤ Real.exp (1 / (2 * s.re)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith))
  calc ‖besselK 1 (s * (r : ℂ))‖
      ≤ √(2 * Real.pi / (s.re * r)) * (Real.exp (-(s.re * r)) * Real.exp (1 / (2 * (s.re * r)))) :=
        h1
    _ ≤ √(2 * Real.pi / s.re) * (Real.exp (-(s.re * r)) * Real.exp (1 / (2 * s.re))) := by gcongr
    _ = (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re))) * Real.exp (-s.re * r) := by
        rw [show -(s.re * r) = -s.re * r by ring]; ring

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r)) (Ioi 1) := by
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) * Real.exp (-r)) (Ioi 0) :=
    (Real.GammaIntegral_convergent (s := 2) zero_lt_two).congr_fun
      (fun r _ ↦ by rw [mul_comm]) measurableSet_Ioi
  have himg : (fun r : ℝ ↦ a * r) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨r, hr, hry⟩ ↦ hry ▸ mul_pos ha hr, fun hy ↦
      ⟨y / a, div_pos hy ha, mul_div_cancel₀ y ha.ne'⟩⟩
  have h1' : IntegrableOn (fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) * Real.exp (-r))
      ((fun r : ℝ ↦ a * r) '' Ioi (0 : ℝ)) := by rwa [himg]
  have h1'' :
      IntegrableOn (fun x : ℝ ↦ |a| • ((a * x) ^ ((2 : ℝ) - 1) * Real.exp (-(a * x))))
        (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (f := fun r : ℝ ↦ a * r) (f' := fun _ ↦ a) (s := Ioi (0 : ℝ))
      (g := fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) * Real.exp (-r)) measurableSet_Ioi
      (fun r _ ↦ (((hasDerivAt_id r).const_mul a).congr_deriv (mul_one a)).hasDerivWithinAt)
      (fun r _ r' _ h ↦ mul_left_cancel₀ ha.ne' h)).mp h1'
  have h2 : IntegrableOn (fun r : ℝ ↦ (a ^ 2 * r) * Real.exp (-(a * r))) (Ioi 0) := by
    refine h1''.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, abs_of_pos ha, show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
    ring
  have h3 : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r)) (Ioi 0) := by
    have h3' :
        IntegrableOn (fun r : ℝ ↦ (a ^ 2)⁻¹ * (a ^ 2 * r * Real.exp (-(a * r)))) (Ioi 0) :=
      h2.const_mul (a ^ 2)⁻¹
    refine h3'.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show -a * r = -(a * r) by ring]
    field_simp [ha.ne']
  exact h3.mono_set (Ioi_subset_Ioi zero_le_one)

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_def, mul_conj, normSq_eq_norm_sq]

/-- Radial modified Bessel energy identity: for every `s : ℂ` with `0 < s.re`,
`Re(K_1(s) * conj(K_0(s))) > 0`. -/
theorem re_besselK_one_mul_star_besselK_zero_pos {s : ℂ} (hs : 0 < s.re) :
    0 < (besselK 1 s * star (besselK 0 s)).re := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  let u : ℝ → ℂ := fun r ↦ besselK 0 (s * (r : ℂ))
  let v : ℝ → ℂ := fun r ↦ -s * besselK 1 (s * (r : ℂ))
  have hdu : ∀ {r : ℝ}, 0 < r → HasDerivAt u (v r) r := fun {r} hr ↦ by
    have hsr : 0 < (s * (r : ℂ)).re := by simpa [mul_re] using mul_pos hs hr
    refine (hasDerivAt_besselK_mul 0 hs hr).congr_deriv ?_
    rw [deriv_besselK 0 hsr]
    simp only [ofReal_zero, zero_div, zero_mul, zero_sub, zero_add]
    dsimp only [v]; ring
  have hdv : ∀ {r : ℝ}, 0 < r →
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) * v t) (s ^ 2 * (r : ℂ) * u r) r := fun {r} hr ↦ by
    have hev : deriv u =ᶠ[𝓝 r] v := by
      filter_upwards [eventually_gt_nhds hr] with t ht using (hdu ht).deriv
    have hode := sq_mul_deriv_deriv_besselK_mul_sub 0 hs hr
    have hd1 : HasDerivAt v (deriv (deriv u) r) r := by
      have hv_diff : DifferentiableAt ℝ v r :=
        ((hasDerivAt_besselK_mul 1 hs hr).differentiableAt).const_mul (-s)
      rw [hev.deriv_eq]; exact hv_diff.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    refine (hlin.mul hd1).congr_deriv ?_
    rw [one_mul]
    change (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r -
      (s ^ 2 * (r : ℂ) ^ 2 + (0 : ℂ) ^ 2) * u r = 0 at hode
    rw [(hdu hr).deriv] at hode
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    apply mul_left_cancel₀ hrC
    linear_combination hode
  let F : ℝ → ℂ := fun r ↦ (r : ℂ) * v r * star (u r)
  let F' : ℝ → ℂ := fun r ↦ s ^ 2 * ((r * ‖u r‖ ^ 2 : ℝ) : ℂ) + ((r * ‖v r‖ ^ 2 : ℝ) : ℂ)
  have hdF : ∀ r ∈ Ici (1 : ℝ), HasDerivAt F (F' r) r := fun r (hr : 1 ≤ r) ↦ by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hstar : HasDerivAt (fun t : ℝ ↦ star (u t)) (star (v r)) r :=
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hdu hr0)
    refine ((hdv hr0).mul hstar).congr_deriv ?_
    dsimp only [F']
    rw [ofReal_mul, ofReal_mul]
    linear_combination
      s ^ 2 * (r : ℂ) * mul_star_self_eq_norm_sq (u r) + (r : ℂ) * mul_star_self_eq_norm_sq (v r)
  have hB_int : IntegrableOn (fun r : ℝ ↦ r * ‖u r‖ ^ 2) (Ioi 1) := by
    have hdom := (integrableOn_mul_exp_neg_Ioi (a := 2 * s.re) (by positivity)).const_mul
      (2 / s.re)
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable (fun r (hr : 1 < r) ↦
      continuousAt_id.continuousWithinAt.mul
        (((hdu (zero_lt_one.trans hr)).continuousAt.norm.pow 2).continuousWithinAt))
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hb := norm_besselK_zero_mul_le_exp hs hr.le
    have hsq : ‖u r‖ ^ 2 ≤ (2 / s.re) * Real.exp (-(2 * s.re) * r) := by
      calc ‖u r‖ ^ 2 ≤ (√(2 / s.re) * Real.exp (-s.re * r)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (2 / s.re) * Real.exp (-(2 * s.re) * r) := by
            rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; congr 2; ring
    calc r * ‖u r‖ ^ 2 ≤ r * ((2 / s.re) * Real.exp (-(2 * s.re) * r)) :=
          mul_le_mul_of_nonneg_left hsq hr0.le
      _ = (2 / s.re) * (r * Real.exp (-(2 * s.re) * r)) := by ring
  have hA_int : IntegrableOn (fun r : ℝ ↦ r * ‖v r‖ ^ 2) (Ioi 1) := by
    set C1 : ℝ := ‖s‖ * (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re)))
    have hdom := (integrableOn_mul_exp_neg_Ioi (a := 2 * s.re) (by positivity)).const_mul (C1 ^ 2)
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable (fun r (hr : 1 < r) ↦ by
      have hv_cont : ContinuousAt v r :=
        ((hasDerivAt_besselK_mul 1 hs (zero_lt_one.trans hr)).continuousAt).const_mul (-s)
      exact continuousAt_id.continuousWithinAt.mul
        ((hv_cont.norm.pow 2).continuousWithinAt)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hb : ‖v r‖ ≤ C1 * Real.exp (-s.re * r) := by
      dsimp only [v, C1]
      rw [norm_mul, norm_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_besselK_one_mul_le_exp hs hr.le) (norm_nonneg s)
    have hsq : ‖v r‖ ^ 2 ≤ C1 ^ 2 * Real.exp (-(2 * s.re) * r) := by
      calc ‖v r‖ ^ 2 ≤ (C1 * Real.exp (-s.re * r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = C1 ^ 2 * Real.exp (-(2 * s.re) * r) := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    calc r * ‖v r‖ ^ 2 ≤ r * (C1 ^ 2 * Real.exp (-(2 * s.re) * r)) :=
          mul_le_mul_of_nonneg_left hsq hr0.le
      _ = C1 ^ 2 * (r * Real.exp (-(2 * s.re) * r)) := by ring
  have hF'_int : IntegrableOn F' (Ioi 1) :=
    ((hB_int.ofReal (𝕜 := ℂ)).const_mul (s ^ 2)).add (hA_int.ofReal (𝕜 := ℂ))
  have htop : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C : ℝ := ‖s‖ * (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re))) * √(2 / s.re)
    have hlim : Tendsto (fun r : ℝ ↦ C * (r * Real.exp (-(2 * s.re) * r))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := (h1.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * s.re))).const_mul
        (C / (2 * s.re))
      refine (h2.congr' (Eventually.of_forall fun r ↦ ?_)).trans (by simp)
      dsimp only [Function.comp_apply, id_eq]
      rw [show -(2 * s.re * r) = -(2 * s.re) * r by ring]
      field_simp [hs.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r (hr : 1 ≤ r)
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    dsimp only [F, v, C]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hr0, norm_star]
    have h0 := norm_besselK_zero_mul_le_exp hs hr
    have h1 := norm_besselK_one_mul_le_exp hs hr
    have hexp : Real.exp (-s.re * r) * Real.exp (-s.re * r) = Real.exp (-(2 * s.re) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc r * (‖s‖ * ‖besselK 1 (s * (r : ℂ))‖) * ‖besselK 0 (s * (r : ℂ))‖
        ≤ r * (‖s‖ * (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re)) * Real.exp (-s.re * r))) *
            (√(2 / s.re) * Real.exp (-s.re * r)) := by gcongr
      _ = ‖s‖ * (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re))) * √(2 / s.re) *
            (r * (Real.exp (-s.re * r) * Real.exp (-s.re * r))) := by ring
      _ = ‖s‖ * (√(2 * Real.pi / s.re) * Real.exp (1 / (2 * s.re))) * √(2 / s.re) *
            (r * Real.exp (-(2 * s.re) * r)) := by rw [hexp]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hdF hF'_int htop
  set B : ℝ := ∫ r in Ioi (1 : ℝ), r * ‖u r‖ ^ 2
  set A : ℝ := ∫ r in Ioi (1 : ℝ), r * ‖v r‖ ^ 2
  have hEval : s * besselK 1 s * star (besselK 0 s) = s ^ 2 * (B : ℂ) + (A : ℂ) := by
    have hF1 : 0 - F 1 = s * besselK 1 s * star (besselK 0 s) := by
      dsimp only [F, u, v]; simp
    rw [hF1] at hftc
    rw [← hftc]
    have hadd :
        ∫ r in Ioi (1 : ℝ), (s ^ 2 * ((r * ‖u r‖ ^ 2 : ℝ) : ℂ) + ((r * ‖v r‖ ^ 2 : ℝ) : ℂ)) =
          (∫ r in Ioi (1 : ℝ), s ^ 2 * ((r * ‖u r‖ ^ 2 : ℝ) : ℂ)) +
            ∫ r in Ioi (1 : ℝ), ((r * ‖v r‖ ^ 2 : ℝ) : ℂ) :=
      integral_add ((hB_int.ofReal (𝕜 := ℂ)).const_mul (s ^ 2)) (hA_int.ofReal (𝕜 := ℂ))
    dsimp only [F']
    rw [hadd, integral_const_mul]
    erw [integral_ofReal (𝕜 := ℂ), integral_ofReal (𝕜 := ℂ)]
    rfl
  have hdiv : besselK 1 s * star (besselK 0 s) = s * (B : ℂ) + s⁻¹ * (A : ℂ) := by
    apply mul_left_cancel₀ hs0
    rw [mul_add, ← mul_assoc s s (B : ℂ), ← sq, mul_inv_cancel_left₀ hs0, ← mul_assoc]
    exact hEval
  have hA_nonneg : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    mul_nonneg (zero_le_one.trans hr.le) (sq_nonneg _)
  have hB_pos : 0 < B := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (zero_le_one.trans hr.le) (sq_nonneg _)) fun hB0 ↦ ?_
    have hae : ∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), r * ‖u r‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun r hr ↦
          mul_nonneg (zero_le_one.trans hr.le) (sq_nonneg _)) hB_int).mp hB0.symm
    have hcont : ContinuousOn (fun r : ℝ ↦ r * ‖u r‖ ^ 2) (Ioi 1) := fun r (hr : 1 < r) ↦
      continuousAt_id.continuousWithinAt.mul
        (((hdu (zero_lt_one.trans hr)).continuousAt.norm.pow 2).continuousWithinAt)
    have hzero_on : ∀ r ∈ Ioi (1 : ℝ), u r = 0 := fun r hr ↦ by
      have h0 : r * ‖u r‖ ^ 2 = 0 := by
        have hEq := (ae_restrict_iff' measurableSet_Ioi).mp hae
        by_contra hne
        obtain ⟨U, hUopen, hrU, hUne⟩ :=
          continuousOn_iff.mp hcont r hr {y : ℝ | y ≠ 0} isOpen_ne hne
        have hpos_m : 0 < volume (U ∩ Ioi (1 : ℝ)) :=
          (hUopen.inter isOpen_Ioi).measure_pos volume ⟨r, hrU, hr⟩
        have hzero_m : volume (U ∩ Ioi (1 : ℝ)) = 0 := by
          refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hEq)
          exact fun hmem ↦ hUne ⟨ht.1, ht.2⟩ (hmem ht.2)
        exact hpos_m.ne' hzero_m
      have hnr : ‖u r‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (zero_lt_one.trans hr).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnr)
    have hseq : Tendsto (fun n : ℕ ↦ s * ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (s * (2 : ℂ))) := by
      have hre : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_ofReal.tendsto 2).comp hre).const_mul s) (Eventually.of_forall fun n heq ↦ ?_)
      have hc := mul_left_cancel₀ hs0 heq
      have hre' := congrArg Complex.re hc
      simp only [ofReal_re, re_ofNat] at hre'
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hall : EqOn (besselK 0) 0 {z : ℂ | 0 < z.re} :=
      (analyticOnNhd_besselK 0).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_halfSpace_re_gt 0).isPreconnected
        (show 0 < (s * (2 : ℂ)).re by simpa using mul_pos hs zero_lt_two)
        (hseq.frequently (Frequently.of_forall fun n ↦
          hzero_on (2 + 1 / ((n : ℝ) + 1))
            (one_lt_two.trans (lt_add_of_pos_right 2
              (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))))
    have h1 : besselK 0 (1 : ℂ) = 0 := hall (by simp)
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, besselK_ofReal, ofReal_eq_zero] at h1
    exact (Real.besselK_pos 0 zero_lt_one).ne' h1
  have hre : (besselK 1 s * star (besselK 0 s)).re = s.re * B + s.re / normSq s * A := by
    rw [hdiv, add_re, mul_re, mul_re, inv_re]
    simp [div_eq_mul_inv, mul_comm]
  rw [hre]
  have hns : 0 < normSq s := normSq_pos.mpr hs0
  nlinarith [div_pos hs hns]

/-- Nonvanishing `Complex.besselK 0 s ≠ 0` on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem besselK_zero_ne_zero {s : ℂ} (hs : 0 < s.re) : besselK 0 s ≠ 0 := fun h0 ↦ by
  have h := re_besselK_one_mul_star_besselK_zero_pos hs
  simp [h0] at h

/-- Nonvanishing `Complex.besselK 1 s ≠ 0` on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem besselK_one_ne_zero {s : ℂ} (hs : 0 < s.re) : besselK 1 s ≠ 0 := fun h0 ↦ by
  have h := re_besselK_one_mul_star_besselK_zero_pos hs
  simp [h0] at h

/-- Nonvanishing of the Theodorsen denominator `K_1(s) + K_0(s) ≠ 0` on `{s : ℂ | 0 < s.re}`. -/
theorem besselK_one_add_besselK_zero_ne_zero {s : ℂ} (hs : 0 < s.re) :
    besselK 1 s + besselK 0 s ≠ 0 := fun h0 ↦ by
  have hpos := re_besselK_one_mul_star_besselK_zero_pos hs
  have hsum : ((besselK 1 s + besselK 0 s) * star (besselK 0 s)).re =
      (besselK 1 s * star (besselK 0 s)).re + ‖besselK 0 s‖ ^ 2 := by
    rw [add_mul, add_re, mul_star_self_eq_norm_sq, ofReal_re]
  rw [h0, zero_mul, zero_re] at hsum
  nlinarith [sq_nonneg ‖besselK 0 s‖]

/-- `Complex.theodorsenRightHalf` is complex-differentiable at every `s` with `0 < s.re`. -/
@[fun_prop]
theorem differentiableAt_theodorsenRightHalf {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ theodorsenRightHalf s :=
  (differentiableAt_besselK 1 hs).div
    ((differentiableAt_besselK 1 hs).add (differentiableAt_besselK 0 hs))
    (besselK_one_add_besselK_zero_ne_zero hs)

/-- `Complex.theodorsenRightHalf` is complex-differentiable on `{s : ℂ | 0 < s.re}`. -/
@[fun_prop]
theorem differentiableOn_theodorsenRightHalf :
    DifferentiableOn ℂ theodorsenRightHalf {s : ℂ | 0 < s.re} :=
  fun _ hs ↦ (differentiableAt_theodorsenRightHalf hs).differentiableWithinAt

/-- `Complex.theodorsenRightHalf` is complex-analytic on `{s : ℂ | 0 < s.re}`. -/
@[fun_prop]
theorem analyticOnNhd_theodorsenRightHalf :
    AnalyticOnNhd ℂ theodorsenRightHalf {s : ℂ | 0 < s.re} :=
  fun _ hs ↦ differentiableOn_theodorsenRightHalf.analyticAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

/-- `Complex.theodorsenRightHalf` is `C^∞` complex-smooth on `{s : ℂ | 0 < s.re}`. -/
@[fun_prop]
theorem contDiffOn_theodorsenRightHalf :
    ContDiffOn ℂ ⊤ theodorsenRightHalf {s : ℂ | 0 < s.re} :=
  analyticOnNhd_theodorsenRightHalf.contDiffOn
    (isOpen_lt continuous_const continuous_re).uniqueDiffOn

/-- Strict Theodorsen disk bound on the open right half-plane: for every `s : ℂ` with `0 < s.re`,
`‖Complex.theodorsenRightHalf s - 1 / 2‖ < 1 / 2`. -/
theorem norm_theodorsenRightHalf_sub_half_lt_half {s : ℂ} (hs : 0 < s.re) :
    ‖theodorsenRightHalf s - 1 / 2‖ < 1 / 2 := by
  have hden := besselK_one_add_besselK_zero_ne_zero hs
  have hre := re_besselK_one_mul_star_besselK_zero_pos hs
  have hsub : theodorsenRightHalf s - 1 / 2 =
      (besselK 1 s - besselK 0 s) / (2 * (besselK 1 s + besselK 0 s)) := by
    rw [theodorsenRightHalf_def]; field_simp [hden]; ring
  rw [hsub, norm_div, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by positivity)]
  have hlt_sq : ‖besselK 1 s - besselK 0 s‖ ^ 2 < ‖besselK 1 s + besselK 0 s‖ ^ 2 := by
    have hconj (z : ℂ) : (star z).re = z.re := by simp
    have h1 : ‖besselK 1 s - besselK 0 s‖ ^ 2 =
        ‖besselK 1 s‖ ^ 2 + ‖besselK 0 s‖ ^ 2 - 2 * (besselK 1 s * star (besselK 0 s)).re := by
      have hc : (besselK 1 s - besselK 0 s) * star (besselK 1 s - besselK 0 s) =
          besselK 1 s * star (besselK 1 s) + besselK 0 s * star (besselK 0 s) -
            (besselK 1 s * star (besselK 0 s) + star (besselK 1 s * star (besselK 0 s))) := by
        simp [mul_sub, sub_mul, mul_comm]; ring
      rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hc
      have hre' := congrArg Complex.re hc
      rw [sub_re, add_re, add_re, ofReal_re, ofReal_re, ofReal_re, hconj] at hre'
      linarith
    have h2 : ‖besselK 1 s + besselK 0 s‖ ^ 2 =
        ‖besselK 1 s‖ ^ 2 + ‖besselK 0 s‖ ^ 2 + 2 * (besselK 1 s * star (besselK 0 s)).re := by
      have hc : (besselK 1 s + besselK 0 s) * star (besselK 1 s + besselK 0 s) =
          besselK 1 s * star (besselK 1 s) + besselK 0 s * star (besselK 0 s) +
            (besselK 1 s * star (besselK 0 s) + star (besselK 1 s * star (besselK 0 s))) := by
        simp [mul_add, add_mul, mul_comm]; ring
      rw [mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq, mul_star_self_eq_norm_sq] at hc
      have hre' := congrArg Complex.re hc
      rw [add_re, add_re, add_re, ofReal_re, ofReal_re, ofReal_re, hconj] at hre'
      linarith
    linarith
  have hlt : ‖besselK 1 s - besselK 0 s‖ < ‖besselK 1 s + besselK 0 s‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq
  linarith

/-- Strict positivity of the real part `0 < (Complex.theodorsenRightHalf s).re` for `0 < s.re`. -/
theorem re_theodorsenRightHalf_pos {s : ℂ} (hs : 0 < s.re) : 0 < (theodorsenRightHalf s).re := by
  have h := (abs_re_le_norm (theodorsenRightHalf s - 1 / 2)).trans_lt
    (norm_theodorsenRightHalf_sub_half_lt_half hs)
  simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat] at h
  linarith [(abs_lt.mp h).1]

/-- Strict upper bound `(Complex.theodorsenRightHalf s).re < 1` for `0 < s.re`. -/
theorem re_theodorsenRightHalf_lt_one {s : ℂ} (hs : 0 < s.re) :
    (theodorsenRightHalf s).re < 1 := by
  have h := (abs_re_le_norm (theodorsenRightHalf s - 1 / 2)).trans_lt
    (norm_theodorsenRightHalf_sub_half_lt_half hs)
  simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat] at h
  linarith [(abs_lt.mp h).2]

/-- Strict modulus bound `‖Complex.theodorsenRightHalf s‖ < 1` for `0 < s.re`. -/
theorem norm_theodorsenRightHalf_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖theodorsenRightHalf s‖ < 1 := by
  have h := norm_theodorsenRightHalf_sub_half_lt_half hs
  calc ‖theodorsenRightHalf s‖ = ‖(theodorsenRightHalf s - 1 / 2) + 1 / 2‖ := by ring_nf
    _ ≤ ‖theodorsenRightHalf s - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
    _ < 1 / 2 + 1 / 2 := by
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
        linarith
    _ = 1 := by norm_num

/-! ### Schläfli–Wu hyperbolic integrals and Joukowski kernel evaluation on `{s : ℂ | 0 < s.re}` -/

private lemma image_neg_cosh_Ioi : (-Real.cosh) '' Ioi (0 : ℝ) = Iio (-1 : ℝ) := by
  ext z; simp only [mem_image, Pi.neg_apply, mem_Ioi, mem_Iio]
  refine ⟨fun ⟨t, ht, htz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [← htz]
    have hcosh : 1 < Real.cosh t := by
      rw [Real.cosh_eq]
      have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have h2 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_pos_of_pos (sub_pos.mpr h1), Real.exp_pos (-t)]
    linarith
  · set u : ℝ := -z + Real.sqrt (z ^ 2 - 1)
    have hsq : 0 < z ^ 2 - 1 := by nlinarith
    have hu1 : 1 < u := by dsimp only [u]; linarith [Real.sqrt_pos.mpr hsq]
    have hprod : u * (-z - Real.sqrt (z ^ 2 - 1)) = 1 := by
      dsimp only [u]; nlinarith [Real.sq_sqrt hsq.le]
    refine ⟨Real.log u, Real.log_pos hu1, ?_⟩
    rw [Real.cosh_eq, Real.exp_log (zero_lt_one.trans hu1), Real.exp_neg,
      Real.exp_log (zero_lt_one.trans hu1), inv_eq_of_mul_eq_one_right hprod]
    dsimp only [u]; ring

private lemma injOn_neg_cosh_Ioi : InjOn (-Real.cosh) (Ioi (0 : ℝ)) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hcosh : Real.cosh a = Real.cosh b := neg_inj.mp hab
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hcosh
  have ha_gt : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hb_gt : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
  have hfac : (Real.exp a - Real.exp b) * (Real.exp a * Real.exp b - 1) = 0 := by
    field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne'] at hcosh
    linarith
  have hprod_ne : Real.exp a * Real.exp b - 1 ≠ 0 := by nlinarith
  exact Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hprod_ne))

private lemma sqrt_neg_cosh_sq_sub_one {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt ((-Real.cosh t) ^ 2 - 1) = Real.sinh t := by
  rw [neg_sq, show Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq t],
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr ht)]

/-- Integrability of `z ↦ exp (s * z) / √(z^2 - 1)` on `(-∞, -1)` for `0 < s.re`. -/
theorem integrableOn_exp_mul_div_sqrt_Iio_neg_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun z : ℝ ↦ exp (s * (z : ℂ)) / (Real.sqrt (z ^ 2 - 1) : ℂ)) (Iio (-1 : ℝ)) := by
  rw [← image_neg_cosh_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi]
  refine (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hs).congr_fun (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  dsimp only [Pi.neg_apply]
  rw [abs_neg, abs_of_pos hsh, sqrt_neg_cosh_sq_sub_one ht.le, Complex.real_smul,
    ofReal_neg, mul_neg, show -(s * (Real.cosh t : ℂ)) = -s * (Real.cosh t : ℂ) by ring,
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr hsh.ne')]
  simp

/-- **Schläfli–Wu integral representation of `K_0`**: for every `s : ℂ` with `0 < s.re`,
`z ↦ exp (s * z) / √(z^2 - 1)` is integrable on `(-∞, -1)` and
`Complex.besselK 0 s = ∫ z in Iio (-1), exp (s * z) / √(z^2 - 1)`. -/
theorem besselK_zero_eq_integral_lt_neg_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun z : ℝ ↦ exp (s * (z : ℂ)) / (Real.sqrt (z ^ 2 - 1) : ℂ))
        (Iio (-1 : ℝ)) ∧
      besselK 0 s = ∫ z in Iio (-1 : ℝ), exp (s * (z : ℂ)) / (Real.sqrt (z ^ 2 - 1) : ℂ) := by
  refine ⟨integrableOn_exp_mul_div_sqrt_Iio_neg_one hs, ?_⟩
  rw [← image_neg_cosh_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi, besselK_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  dsimp only [Pi.neg_apply]
  rw [abs_neg, abs_of_pos hsh, sqrt_neg_cosh_sq_sub_one ht.le, Complex.real_smul,
    ofReal_neg, mul_neg, show -(s * (Real.cosh t : ℂ)) = -s * (Real.cosh t : ℂ) by ring,
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr hsh.ne')]
  simp

private lemma integrableOn_exp_neg_mul_cosh_mul_sinh_sq {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-s * (Real.cosh t : ℂ)) * ((Real.sinh t : ℂ) ^ 2)) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_cosh_mul_cosh 2 hs).norm).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, norm_pow, Complex.norm_exp, norm_real, Real.norm_eq_abs,
    show (-s * (Real.cosh t : ℂ)).re = -s.re * Real.cosh t by simp,
    norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _),
    show (-s * (Real.cosh t : ℂ)).re = -s.re * Real.cosh t by simp]
  have hsinh_sq : |Real.sinh t| ^ 2 ≤ Real.cosh (2 * t) := by
    rw [sq_abs]
    have htrig : Real.sinh t ^ 2 = (Real.cosh (2 * t) - 1) / 2 := by
      rw [Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * t = t + t by ring, Real.exp_add,
        show -(t + t) = -t + -t by ring, Real.exp_add]
      have h1 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -h1 / 2
    linarith [Real.cosh_pos (2 * t)]
  exact mul_le_mul_of_nonneg_left hsinh_sq (Real.exp_pos _).le

/-- Integrability of `z ↦ exp (s * z) * √(z^2 - 1)` on `(-∞, -1)` for `0 < s.re`. -/
theorem integrableOn_exp_mul_sqrt_Iio_neg_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun z : ℝ ↦ exp (s * (z : ℂ)) * (Real.sqrt (z ^ 2 - 1) : ℂ)) (Iio (-1 : ℝ)) := by
  rw [← image_neg_cosh_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi]
  refine (integrableOn_exp_neg_mul_cosh_mul_sinh_sq hs).congr_fun (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  dsimp only [Pi.neg_apply]
  rw [abs_neg, abs_of_pos hsh, sqrt_neg_cosh_sq_sub_one ht.le, Complex.real_smul, ofReal_neg,
    mul_neg, show -(s * (Real.cosh t : ℂ)) = -s * (Real.cosh t : ℂ) by ring]
  ring

/-- **Schläfli–Wu integral representation of `K_1`**: for every `s : ℂ` with `0 < s.re`,
`Complex.besselK 1 s = s * ∫ z in Iio (-1), exp (s * z) * √(z^2 - 1)`. -/
theorem besselK_one_eq_integral_lt_neg_one {s : ℂ} (hs : 0 < s.re) :
    besselK 1 s = s * ∫ z in Iio (-1 : ℝ), exp (s * (z : ℂ)) * (Real.sqrt (z ^ 2 - 1) : ℂ) := by
  have hsub : ∫ z in Iio (-1 : ℝ), exp (s * (z : ℂ)) * (Real.sqrt (z ^ 2 - 1) : ℂ) =
      ∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) ^ 2 := by
    rw [← image_neg_cosh_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    dsimp only [Pi.neg_apply]
    rw [abs_neg, abs_of_pos hsh, sqrt_neg_cosh_sq_sub_one ht.le, Complex.real_smul, ofReal_neg,
      mul_neg, show -(s * (Real.cosh t : ℂ)) = -s * (Real.cosh t : ℂ) by ring]
    ring
  rw [hsub]
  let g : ℝ → ℂ := fun t ↦ -(exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ))
  let g' : ℝ → ℂ := fun t ↦
    s * (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) ^ 2) -
      exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ)
  have hdg : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (-s * (Real.cosh u : ℂ)))
        ((-s * (Real.sinh t : ℂ)) * exp (-s * (Real.cosh t : ℂ))) t := by
      exact ((((Real.hasDerivAt_cosh t).ofReal_comp).const_mul (-s)).cexp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ (Real.sinh u : ℂ)) (Real.cosh t : ℂ) t :=
      (Real.hasDerivAt_sinh t).ofReal_comp
    refine ((h1.mul h2).neg).congr_deriv ?_
    dsimp only [g']; rw [one_mul]; ring
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    ((integrableOn_exp_neg_mul_cosh_mul_sinh_sq hs).const_mul s).sub
      (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs)
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-s.re * Real.exp t / 2 + t)) atTop (𝓝 0) := by
      have hsub_atBot : Tendsto (fun t : ℝ ↦ -s.re * Real.exp t / 2 + t) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp t / t) atTop atTop := by
          simpa using Real.tendsto_exp_div_pow_atTop 1
        have h2 : Tendsto (fun t : ℝ ↦ (1 - (s.re / 2) * (Real.exp t / t)) * t) atTop atBot := by
          have hmul : Tendsto (fun t : ℝ ↦ (s.re / 2) * (Real.exp t / t)) atTop atTop :=
            Tendsto.const_mul_atTop (half_pos hs) h1
          have hneg : Tendsto (fun t : ℝ ↦ 1 - (s.re / 2) * (Real.exp t / t)) atTop atBot :=
            tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hmul)
          exact hneg.atBot_mul_atTop₀ tendsto_id
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']; ring
      exact Real.tendsto_exp_atBot.comp hsub_atBot
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [g]
    rw [norm_neg, norm_mul, Complex.norm_exp, norm_real, Real.norm_of_nonneg
      (Real.sinh_nonneg_iff.mpr ht), show (-s * (Real.cosh t : ℂ)).re = -s.re * Real.cosh t by simp,
      Real.exp_add]
    have hcosh : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    have hsinh : Real.sinh t ≤ Real.exp t := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos t, Real.exp_pos (-t)]
    calc Real.exp (-s.re * Real.cosh t) * Real.sinh t
        ≤ Real.exp (-s.re * (Real.exp t / 2)) * Real.exp t :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hsinh (Real.sinh_nonneg_iff.mpr ht)
            (Real.exp_pos _).le
      _ = Real.exp (-s.re * Real.exp t / 2) * Real.exp t := by congr 2; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hdg hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      s * (∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) ^ 2) -
        besselK 1 s := by
    dsimp only [g']
    rw [integral_sub ((integrableOn_exp_neg_mul_cosh_mul_sinh_sq hs).const_mul s)
      (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs), integral_const_mul, ← besselK_def]
  rw [hsplit] at hftc
  linear_combination -hftc

private lemma integrableOn_exp_neg_mul_cosh_mul_sinh {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ)) (Ioi 0) := by
  refine (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs).norm.mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, Complex.norm_exp, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.sinh_pos_iff.mpr ht), abs_of_pos (Real.cosh_pos _),
    one_mul, show (-s * (Real.cosh t : ℂ)).re = -s.re * Real.cosh t by simp]
  exact mul_le_mul_of_nonneg_left
    (by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]) (Real.exp_pos _).le

private lemma integral_exp_neg_mul_cosh_mul_sinh {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) = exp (-s) / s := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  let g : ℝ → ℂ := fun t ↦ -(exp (-s * (Real.cosh t : ℂ)) / s)
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).div_const ‖s‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [show ‖g t‖ = Real.exp (-s.re * Real.cosh t) / ‖s‖ by
      dsimp only [g]; rw [norm_neg, norm_div, Complex.norm_exp]; simp]
    have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t :=
      (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
    have hct : t ≤ Real.cosh t := by
      rw [Real.cosh_eq]; nlinarith [sq_nonneg (t / 2 - 1), Real.exp_pos (-t)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg s)
  simpa [g, Real.cosh_zero] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ ((((Real.hasDerivAt_cosh t).ofReal_comp).const_mul (-s)).cexp.div_const
      s).neg.congr_deriv (by field_simp [hs0])) (integrableOn_exp_neg_mul_cosh_mul_sinh hs) htop

private lemma sinh_div_joukowskiInnerInv_neg_cosh_add_one {t : ℝ} (ht : 0 < t) :
    Real.sinh t / (Real.joukowskiInnerInv (-Real.cosh t) + 1) =
      (Real.sinh t + Real.cosh t + 1) / 2 := by
  have hden : Real.joukowskiInnerInv (-Real.cosh t) + 1 = 1 - Real.exp (-t) := by
    rw [Real.joukowskiInnerInv_def, sqrt_neg_cosh_sq_sub_one ht.le, Real.cosh_eq, Real.sinh_eq]
    ring
  have hpos : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [hden, div_eq_div_iff hpos.ne' two_ne_zero]
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.sinh_eq, Real.cosh_eq]
  linear_combination h1

/-- Integrability of the Joukowski exponential kernel
`z ↦ exp (s * (z + 1)) / (joukowskiInnerInv z + 1)` on `(-∞, -1)` for `0 < s.re`. -/
theorem integrableOn_exp_mul_div_joukowskiInnerInv_add_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun z : ℝ ↦ exp (s * ((z : ℂ) + 1)) / ((Real.joukowskiInnerInv z : ℂ) + 1))
      (Iio (-1 : ℝ)) := by
  rw [← image_neg_cosh_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi]
  have hsum : IntegrableOn (fun t : ℝ ↦
      (exp s / 2) * (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) +
        exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ) +
        exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ))) (Ioi 0) :=
    (((integrableOn_exp_neg_mul_cosh_mul_sinh hs).add
      (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs)).add
      (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hs)).const_mul (exp s / 2)
  refine hsum.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hfac : (Real.sinh t : ℂ) / ((Real.joukowskiInnerInv (-Real.cosh t) : ℂ) + 1) =
      ((Real.sinh t : ℂ) + (Real.cosh t : ℂ) + 1) / 2 := by
    exact_mod_cast sinh_div_joukowskiInnerInv_neg_cosh_add_one ht
  dsimp only [Pi.neg_apply]
  rw [abs_neg, abs_of_pos hsh, Complex.real_smul, one_mul, zero_mul, Real.cosh_zero, ofReal_one,
    mul_one, mul_div_left_comm, hfac, ofReal_neg,
    show s * (-(Real.cosh t : ℂ) + 1) = s + -s * (Real.cosh t : ℂ) by ring, exp_add]
  ring

/-- **Joukowski kernel integral identity**: for every `s : ℂ` with `0 < s.re`,
`s * ∫ z in Iio (-1), exp (s * (z + 1)) / (joukowskiInnerInv z + 1) =
  (1 + s * exp s * (K_1(s) + K_0(s))) / 2`. -/
theorem mul_integral_exp_div_joukowskiInnerInv_add_one {s : ℂ} (hs : 0 < s.re) :
    s * ∫ z in Iio (-1 : ℝ), exp (s * ((z : ℂ) + 1)) / ((Real.joukowskiInnerInv z : ℂ) + 1) =
      (1 + s * exp s * (besselK 1 s + besselK 0 s)) / 2 := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  rw [← image_neg_cosh_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).neg.hasDerivWithinAt) injOn_neg_cosh_Ioi]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        |-Real.sinh t| •
          (exp (s * (((-Real.cosh) t : ℝ) + 1)) /
            ((Real.joukowskiInnerInv ((-Real.cosh) t) : ℂ) + 1)) =
      (exp s / 2) * ∫ t in Ioi (0 : ℝ),
        (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) +
          exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ) +
          exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hfac : (Real.sinh t : ℂ) / ((Real.joukowskiInnerInv (-Real.cosh t) : ℂ) + 1) =
        ((Real.sinh t : ℂ) + (Real.cosh t : ℂ) + 1) / 2 := by
      exact_mod_cast sinh_div_joukowskiInnerInv_neg_cosh_add_one ht
    dsimp only [Pi.neg_apply]
    rw [abs_neg, abs_of_pos hsh, Complex.real_smul, one_mul, zero_mul, Real.cosh_zero, ofReal_one,
      mul_one, mul_div_left_comm, hfac, ofReal_neg,
      show s * (-(Real.cosh t : ℂ) + 1) = s + -s * (Real.cosh t : ℂ) by ring, exp_add]
    ring
  have hsplit1 :
      ∫ t in Ioi (0 : ℝ),
          (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) +
            exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ) +
            exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ)) =
        (∫ t in Ioi (0 : ℝ),
            (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) +
              exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ))) +
          ∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ) :=
    integral_add
      ((integrableOn_exp_neg_mul_cosh_mul_sinh hs).add
        (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs))
      (integrableOn_exp_neg_mul_cosh_mul_cosh 0 hs)
  have hsplit2 :
      ∫ t in Ioi (0 : ℝ),
          (exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ) +
            exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ)) =
        (∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.sinh t : ℂ)) +
          ∫ t in Ioi (0 : ℝ), exp (-s * (Real.cosh t : ℂ)) * (Real.cosh (1 * t) : ℂ) :=
    integral_add (integrableOn_exp_neg_mul_cosh_mul_sinh hs)
      (integrableOn_exp_neg_mul_cosh_mul_cosh 1 hs)
  rw [hcongr, hsplit1, hsplit2, integral_exp_neg_mul_cosh_mul_sinh hs, ← besselK_def, ← besselK_def]
  have hexp : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  field_simp [hs0]
  linear_combination hexp

/-- Sharpness refutation of the sign-flipped Joukowski kernel integral: for every `0 < x`,
`x * ∫ z in Iio (-1), exp (x * (z + 1)) / (joukowskiInnerInv z + 1) ≠
  (1 - x * exp x * (K_1(x) + K_0(x))) / 2`. -/
theorem mul_integral_exp_div_joukowskiInnerInv_add_one_ne_sub {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * ∫ z in Iio (-1 : ℝ),
        exp ((x : ℂ) * ((z : ℂ) + 1)) / ((Real.joukowskiInnerInv z : ℂ) + 1) ≠
      (1 - (x : ℂ) * exp (x : ℂ) * (besselK 1 (x : ℂ) + besselK 0 (x : ℂ))) / 2 := by
  rw [mul_integral_exp_div_joukowskiInnerInv_add_one (by simpa using hx)]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [besselK_ofReal, ← ofReal_exp, ← ofReal_add, ← ofReal_mul, div_ofNat_re, add_re,
    sub_re, one_re, ofReal_re] at hre
  have hpos : 0 < x * Real.exp x * (Real.besselK 1 x + Real.besselK 0 x) :=
    mul_pos (mul_pos hx (Real.exp_pos x)) (Real.besselK_one_add_besselK_zero_pos hx)
  linarith

/-! ### Imaginary-axis Macdonald continuation `Complex.besselKIntImagAxis` -/

/-- Analytic continuation of Macdonald's integer-order modified Bessel function `K_n` to the
positive imaginary axis `i σ` (`σ > 0`), defined via the second-kind Hankel function:
`K_n^{\mathrm{im}}(σ) = -(π i / 2) (-i)^n H_n^{(2)}(σ)`. -/
@[pp_nodot]
def besselKIntImagAxis (n : ℤ) (σ : ℝ) : ℂ :=
  -((Real.pi : ℂ) * I / 2) * (-I) ^ n * hankelH2Int n σ

/-- Unfolding formula for `Complex.besselKIntImagAxis`. -/
theorem besselKIntImagAxis_def (n : ℤ) (σ : ℝ) :
    besselKIntImagAxis n σ = -((Real.pi : ℂ) * I / 2) * (-I) ^ n * hankelH2Int n σ := by rfl

/-- Order-zero specialization `K_0^{\mathrm{im}}(σ) = -(π i / 2) H_0^{(2)}(σ)`. -/
@[simp, grind =]
theorem besselKIntImagAxis_zero (σ : ℝ) :
    besselKIntImagAxis 0 σ = -((Real.pi : ℂ) * I / 2) * hankelH2Int 0 σ := by
  rw [besselKIntImagAxis_def, zpow_zero, mul_one]

/-- Order-one specialization `K_1^{\mathrm{im}}(σ) = -(π / 2) H_1^{(2)}(σ)`. -/
@[simp, grind =]
theorem besselKIntImagAxis_one (σ : ℝ) :
    besselKIntImagAxis 1 σ = -((Real.pi : ℂ) / 2) * hankelH2Int 1 σ := by
  rw [besselKIntImagAxis_def, zpow_one]
  calc -((Real.pi : ℂ) * I / 2) * -I * hankelH2Int 1 σ
      = ((Real.pi : ℂ) / 2) * I ^ 2 * hankelH2Int 1 σ := by ring
    _ = -((Real.pi : ℂ) / 2) * hankelH2Int 1 σ := by rw [I_sq]; ring

/-- Even integer-order reflection symmetry `K_{-n}^{\mathrm{im}}(σ) = K_n^{\mathrm{im}}(σ)`. -/
@[simp, grind =]
theorem besselKIntImagAxis_neg_int (n : ℤ) (σ : ℝ) :
    besselKIntImagAxis (-n) σ = besselKIntImagAxis n σ := by
  rw [besselKIntImagAxis_def, besselKIntImagAxis_def, hankelH2Int_neg_int]
  have hpow : (-I) ^ (-n) * (-1 : ℂ) ^ n = (-I) ^ n := by
    rw [zpow_neg, ← inv_zpow, show (-I)⁻¹ = I by rw [inv_neg, inv_I, neg_neg], ← mul_zpow]
    congr 1; ring
  linear_combination -((Real.pi : ℂ) * I / 2) * hankelH2Int n σ * hpow

/-- Nonvanishing `Complex.besselKIntImagAxis n σ ≠ 0` on `(0, ∞)`. -/
theorem besselKIntImagAxis_ne_zero (n : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    besselKIntImagAxis n σ ≠ 0 := by
  rw [besselKIntImagAxis_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff : -((Real.pi : ℂ) * I / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hpi I_ne_zero) two_ne_zero)
  exact mul_ne_zero (mul_ne_zero hcoeff (zpow_ne_zero n (neg_ne_zero.mpr I_ne_zero)))
    (hankelH2Int_ne_zero n hσ)

/-- `Complex.besselKIntImagAxis n` is `C^∞`-smooth at every `σ > 0`. -/
theorem contDiffAt_besselKIntImagAxis (n : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    ContDiffAt ℝ ∞ (besselKIntImagAxis n) σ :=
  contDiffAt_const.mul (contDiffAt_hankelH2Int n hσ)

/-- Derivative recurrence along the imaginary axis: for `0 < σ`,
`d/dσ K_n^{\mathrm{im}}(σ) = -(i / 2) (K_{n - 1}^{\mathrm{im}}(σ) + K_{n + 1}^{\mathrm{im}}(σ))`,
matching `i K_n'(i σ)`. -/
theorem hasDerivAt_besselKIntImagAxis_div (n : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (besselKIntImagAxis n)
      (-(I / 2) * (besselKIntImagAxis (n - 1) σ + besselKIntImagAxis (n + 1) σ)) σ := by
  have hne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hsub_pow : (-I : ℂ) ^ (n - 1) = I * (-I) ^ n := by
    rw [zpow_sub₀ hne, zpow_one, div_eq_mul_inv, show (-I)⁻¹ = I by rw [inv_neg, inv_I, neg_neg],
      mul_comm]
  have hadd_pow : (-I : ℂ) ^ (n + 1) = -I * (-I) ^ n := by
    rw [zpow_add₀ hne, zpow_one, mul_comm]
  refine ((hasDerivAt_hankelH2Int_div n hσ).const_mul
    (-((Real.pi : ℂ) * I / 2) * (-I) ^ n)).congr_deriv ?_
  rw [besselKIntImagAxis_def, besselKIntImagAxis_def, hsub_pow, hadd_pow]
  linear_combination -((Real.pi : ℂ) * I / 4) * (-I) ^ n *
    (hankelH2Int (n - 1) σ - hankelH2Int (n + 1) σ) * I_sq

/-- Order-zero imaginary-axis derivative `deriv (besselKIntImagAxis 0) σ = -i K_1^{\mathrm{im}}(σ)`
for `0 < σ`. -/
theorem deriv_besselKIntImagAxis_zero {σ : ℝ} (hσ : 0 < σ) :
    deriv (besselKIntImagAxis 0) σ = -I * besselKIntImagAxis 1 σ := by
  rw [(hasDerivAt_besselKIntImagAxis_div 0 hσ).deriv, zero_sub, zero_add,
    besselKIntImagAxis_neg_int]
  ring

/-- Contiguous three-term recurrence along the imaginary axis: for `0 < σ`,
`K_{n + 1}^{\mathrm{im}}(σ) - K_{n - 1}^{\mathrm{im}}(σ) =
  (2 n / (i σ)) K_n^{\mathrm{im}}(σ)`. -/
theorem besselKIntImagAxis_add_one_sub_sub_one (n : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    besselKIntImagAxis (n + 1) σ - besselKIntImagAxis (n - 1) σ =
      2 * (n : ℂ) / (I * (σ : ℂ)) * besselKIntImagAxis n σ := by
  have hne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hsub_pow : (-I : ℂ) ^ (n - 1) = I * (-I) ^ n := by
    rw [zpow_sub₀ hne, zpow_one, div_eq_mul_inv, show (-I)⁻¹ = I by rw [inv_neg, inv_I, neg_neg],
      mul_comm]
  have hadd_pow : (-I : ℂ) ^ (n + 1) = -I * (-I) ^ n := by
    rw [zpow_add₀ hne, zpow_one, mul_comm]
  rw [besselKIntImagAxis_def, besselKIntImagAxis_def, besselKIntImagAxis_def, hsub_pow, hadd_pow]
  have hL :
      -((Real.pi : ℂ) * I / 2) * (-I * (-I) ^ n) * hankelH2Int (n + 1) σ -
        -((Real.pi : ℂ) * I / 2) * (I * (-I) ^ n) * hankelH2Int (n - 1) σ =
      -((Real.pi : ℂ) / 2) * (-I) ^ n * (hankelH2Int (n - 1) σ + hankelH2Int (n + 1) σ) := by
    calc -((Real.pi : ℂ) * I / 2) * (-I * (-I) ^ n) * hankelH2Int (n + 1) σ -
          -((Real.pi : ℂ) * I / 2) * (I * (-I) ^ n) * hankelH2Int (n - 1) σ
        = ((Real.pi : ℂ) / 2) * I ^ 2 * (-I) ^ n *
            (hankelH2Int (n - 1) σ + hankelH2Int (n + 1) σ) := by ring
      _ = -((Real.pi : ℂ) / 2) * (-I) ^ n *
            (hankelH2Int (n - 1) σ + hankelH2Int (n + 1) σ) := by rw [I_sq]; ring
  have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  have hR :
      2 * (n : ℂ) / (I * (σ : ℂ)) * (-((Real.pi : ℂ) * I / 2) * (-I) ^ n * hankelH2Int n σ) =
      -((Real.pi : ℂ) / 2) * (-I) ^ n * (2 * (n : ℂ) / (σ : ℂ) * hankelH2Int n σ) := by
    field_simp [hσC, I_ne_zero]
  rw [hL, hR, hankelH2Int_sub_one_add n hσ]

/-- Modified Bessel ODE along the imaginary axis `z = i σ`: for `0 < σ`,
`σ^2 f''(σ) + σ f'(σ) + (σ^2 - n^2) f(σ) = 0` for `f = besselKIntImagAxis n`. -/
theorem sq_mul_deriv_deriv_besselKIntImagAxis_add (n : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    (σ : ℂ) ^ 2 * deriv (deriv (besselKIntImagAxis n)) σ +
      (σ : ℂ) * deriv (besselKIntImagAxis n) σ +
      ((σ : ℂ) ^ 2 - (n : ℂ) ^ 2) * besselKIntImagAxis n σ = 0 := by
  set c : ℂ := -((Real.pi : ℂ) * I / 2) * (-I) ^ n
  have hfun : besselKIntImagAxis n = fun t : ℝ ↦ c * hankelH2Int n t := rfl
  have hd1 : deriv (besselKIntImagAxis n) σ = c * deriv (hankelH2Int n) σ := by
    rw [hfun, deriv_const_mul _ ((contDiffAt_hankelH2Int n hσ).differentiableAt (by norm_num))]
  have hev : deriv (besselKIntImagAxis n) =ᶠ[𝓝 σ] fun t : ℝ ↦ c * deriv (hankelH2Int n) t := by
    filter_upwards [eventually_gt_nhds hσ] with t ht
    rw [hfun, deriv_const_mul _ ((contDiffAt_hankelH2Int n ht).differentiableAt (by norm_num))]
  have hd2 : deriv (deriv (besselKIntImagAxis n)) σ = c * deriv (deriv (hankelH2Int n)) σ := by
    rw [hev.deriv_eq, deriv_const_mul _
      (((contDiffAt_hankelH2Int n hσ).derivWithin (m := 1) (by simp)).differentiableAt
        one_ne_zero)]
  rw [hd1, hd2, hfun]
  linear_combination c * sq_mul_deriv_deriv_hankelH2Int_add n hσ

/-! ### Oscillatory Theodorsen function `Complex.theodorsen` on `(0, ∞)` -/

/-- Oscillatory Theodorsen lift deficiency function on `(0, ∞)` at reduced frequency `σ`:
`C(σ) = H_1^{(2)}(σ) / (H_1^{(2)}(σ) + i H_0^{(2)}(σ))`. -/
@[pp_nodot]
def theodorsen (σ : ℝ) : ℂ :=
  hankelH2Int 1 σ / (hankelH2Int 1 σ + I * hankelH2Int 0 σ)

/-- Unfolding formula for `Complex.theodorsen`. -/
theorem theodorsen_def (σ : ℝ) :
    theodorsen σ = hankelH2Int 1 σ / (hankelH2Int 1 σ + I * hankelH2Int 0 σ) := by rfl

/-- Equivalence with the imaginary-axis Macdonald ratio:
`Complex.theodorsen σ = K_1^{\mathrm{im}}(σ) / (K_1^{\mathrm{im}}(σ) + K_0^{\mathrm{im}}(σ))`. -/
theorem theodorsen_eq_besselKIntImagAxis (σ : ℝ) :
    theodorsen σ =
      besselKIntImagAxis 1 σ / (besselKIntImagAxis 1 σ + besselKIntImagAxis 0 σ) := by
  have hc : -((Real.pi : ℂ) / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
  rw [theodorsen_def, besselKIntImagAxis_one, besselKIntImagAxis_zero,
    show -((Real.pi : ℂ) * I / 2) * hankelH2Int 0 σ =
      -((Real.pi : ℂ) / 2) * (I * hankelH2Int 0 σ) by ring,
    ← mul_add, mul_div_mul_left _ _ hc]

/-- Hermitian Wronskian pairing between `H_0^{(2)}` and `H_1^{(2)}` on `(0, ∞)`:
`Im(conj(H_0^{(2)}(σ)) H_1^{(2)}(σ)) = 2 / (π σ)`. -/
theorem im_star_hankelH2Int_zero_mul_one {σ : ℝ} (hσ : 0 < σ) :
    (star (hankelH2Int 0 σ) * hankelH2Int 1 σ).im = 2 / (Real.pi * σ) := by
  have h := im_star_hankelH2Int_mul_deriv 0 hσ
  have hd : deriv (hankelH2Int 0) σ = -hankelH2Int 1 σ := by
    simpa using deriv_hankelH2Int 0 hσ
  rw [hd, mul_neg, neg_im] at h
  linarith

/-- Strictly positive Hermitian pairing of `conj(H_0^{(2)}(σ))` with the Theodorsen denominator:
`Im(conj(H_0^{(2)}(σ)) (H_1^{(2)}(σ) + i H_0^{(2)}(σ))) = 2 / (π σ) + ‖H_0^{(2)}(σ)‖^2`. -/
theorem im_star_hankelH2Int_zero_mul_denom {σ : ℝ} (hσ : 0 < σ) :
    (star (hankelH2Int 0 σ) * (hankelH2Int 1 σ + I * hankelH2Int 0 σ)).im =
      2 / (Real.pi * σ) + ‖hankelH2Int 0 σ‖ ^ 2 := by
  rw [mul_add, add_im, im_star_hankelH2Int_zero_mul_one hσ,
    show star (hankelH2Int 0 σ) * (I * hankelH2Int 0 σ) =
      I * (hankelH2Int 0 σ * star (hankelH2Int 0 σ)) by ring,
    mul_star_self_eq_norm_sq, mul_im]
  simp only [I_re, I_im, one_mul, zero_mul, zero_add, ofReal_re]

private lemma norm_sq_hankelH2Int_denom_besselJY (σ : ℝ) :
    ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 =
      (Real.besselJ 1 σ + Real.besselYInt 0 σ) ^ 2 +
        (Real.besselJ 0 σ - Real.besselYInt 1 σ) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, hankelH2Int_def, hankelH2Int_def]
  simp only [Int.cast_one, Int.cast_zero, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_im, sub_im, mul_im, zero_sub, zero_add]
  ring

/-- Squared modulus of the Theodorsen denominator via Lommel's Wronskian:
`‖H_1^{(2)}(σ) + i H_0^{(2)}(σ)‖^2 = ‖H_1^{(2)}(σ)‖^2 + ‖H_0^{(2)}(σ)‖^2 + 4 / (π σ)`. -/
theorem norm_sq_hankelH2Int_one_add_I_mul_zero {σ : ℝ} (hσ : 0 < σ) :
    ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 =
      ‖hankelH2Int 1 σ‖ ^ 2 + ‖hankelH2Int 0 σ‖ ^ 2 + 4 / (Real.pi * σ) := by
  have hwr := Real.besselJ_add_one_mul_besselYInt_sub 0 hσ
  simp only [zero_add, Int.cast_one, Int.cast_zero] at hwr
  have h2 : ‖hankelH2Int 1 σ‖ ^ 2 = Real.besselJ 1 σ ^ 2 + Real.besselYInt 1 σ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hankelH2Int_def]
    simp only [Int.cast_one, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
      mul_zero, sub_zero, sub_im, mul_im, zero_sub]
    ring
  have h3 : ‖hankelH2Int 0 σ‖ ^ 2 = Real.besselJ 0 σ ^ 2 + Real.besselYInt 0 σ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hankelH2Int_def]
    simp only [Int.cast_zero, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
      mul_zero, sub_zero, sub_im, mul_im, zero_sub]
    ring
  rw [norm_sq_hankelH2Int_denom_besselJY, h2, h3]
  have h4 : (4 : ℝ) / (Real.pi * σ) = 2 * (2 / (Real.pi * σ)) := by ring
  linarith

/-- Unconditional nonvanishing of the oscillatory Theodorsen denominator on `(0, ∞)`:
`H_1^{(2)}(σ) + i H_0^{(2)}(σ) ≠ 0`. -/
theorem hankelH2Int_one_add_I_mul_zero_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    hankelH2Int 1 σ + I * hankelH2Int 0 σ ≠ 0 := fun h0 ↦ by
  have him := im_star_hankelH2Int_zero_mul_denom hσ
  rw [h0, mul_zero, zero_im] at him
  nlinarith [div_pos two_pos (mul_pos Real.pi_pos hσ), sq_nonneg ‖hankelH2Int 0 σ‖]

/-- Nonvanishing of `K_1^{\mathrm{im}}(σ) + K_0^{\mathrm{im}}(σ) ≠ 0` on `(0, ∞)`. -/
theorem besselKIntImagAxis_one_add_zero_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    besselKIntImagAxis 1 σ + besselKIntImagAxis 0 σ ≠ 0 := by
  have hc : -((Real.pi : ℂ) / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
  rw [besselKIntImagAxis_one, besselKIntImagAxis_zero,
    show -((Real.pi : ℂ) * I / 2) * hankelH2Int 0 σ =
      -((Real.pi : ℂ) / 2) * (I * hankelH2Int 0 σ) by ring, ← mul_add]
  exact mul_ne_zero hc (hankelH2Int_one_add_I_mul_zero_ne_zero hσ)

/-- Classical Theodorsen real-part formula `F(σ) = Re(C(σ))` in terms of `J_0, J_1, Y_0, Y_1`:
`Re(C(σ)) = (J_1(σ) (J_1(σ) + Y_0(σ)) + Y_1(σ) (Y_1(σ) - J_0(σ))) /
  ((J_1(σ) + Y_0(σ))^2 + (J_0(σ) - Y_1(σ))^2)`. -/
theorem re_theodorsen_eq_besselJY (σ : ℝ) :
    (theodorsen σ).re =
      (Real.besselJ 1 σ * (Real.besselJ 1 σ + Real.besselYInt 0 σ) +
        Real.besselYInt 1 σ * (Real.besselYInt 1 σ - Real.besselJ 0 σ)) /
        ((Real.besselJ 1 σ + Real.besselYInt 0 σ) ^ 2 +
          (Real.besselJ 0 σ - Real.besselYInt 1 σ) ^ 2) := by
  rw [theodorsen_def, div_re, hankelH2Int_def, hankelH2Int_def, normSq_apply]
  simp only [Int.cast_one, Int.cast_zero, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_im, sub_im, mul_im, zero_sub, zero_add]
  ring

/-- Classical Theodorsen imaginary-part formula `G(σ) = Im(C(σ))` in terms of `J_0, J_1, Y_0, Y_1`:
`Im(C(σ)) = -(J_0(σ) J_1(σ) + Y_0(σ) Y_1(σ)) /
  ((J_1(σ) + Y_0(σ))^2 + (J_0(σ) - Y_1(σ))^2)`. -/
theorem im_theodorsen_eq_besselJY (σ : ℝ) :
    (theodorsen σ).im =
      -(Real.besselJ 0 σ * Real.besselJ 1 σ + Real.besselYInt 0 σ * Real.besselYInt 1 σ) /
        ((Real.besselJ 1 σ + Real.besselYInt 0 σ) ^ 2 +
          (Real.besselJ 0 σ - Real.besselYInt 1 σ) ^ 2) := by
  rw [theodorsen_def, div_im, hankelH2Int_def, hankelH2Int_def, normSq_apply]
  simp only [Int.cast_one, Int.cast_zero, add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_im, sub_im, mul_im, zero_sub, zero_add]
  ring

/-- Exact real-part identity via Hankel moduli and Lommel's Wronskian for `0 < σ`:
`Re(C(σ)) = (‖H_1^{(2)}(σ)‖^2 + 2 / (π σ)) / ‖H_1^{(2)}(σ) + i H_0^{(2)}(σ)‖^2`. -/
theorem re_theodorsen_eq_norm_sq {σ : ℝ} (hσ : 0 < σ) :
    (theodorsen σ).re =
      (‖hankelH2Int 1 σ‖ ^ 2 + 2 / (Real.pi * σ)) /
        ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 := by
  have hwr := Real.besselJ_add_one_mul_besselYInt_sub 0 hσ
  simp only [zero_add, Int.cast_one, Int.cast_zero] at hwr
  have hnum :
      Real.besselJ 1 σ * (Real.besselJ 1 σ + Real.besselYInt 0 σ) +
        Real.besselYInt 1 σ * (Real.besselYInt 1 σ - Real.besselJ 0 σ) =
      ‖hankelH2Int 1 σ‖ ^ 2 + 2 / (Real.pi * σ) := by
    rw [← normSq_eq_norm_sq, normSq_apply, hankelH2Int_def]
    simp only [Int.cast_one, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
      mul_zero, sub_zero, sub_im, mul_im, zero_sub]
    linear_combination hwr
  rw [re_theodorsen_eq_besselJY, hnum, norm_sq_hankelH2Int_denom_besselJY]

/-- Exact Theodorsen disk defect identity for `0 < σ`:
`Re(C(σ)) - ‖C(σ)‖^2 = (2 / (π σ)) / ‖H_1^{(2)}(σ) + i H_0^{(2)}(σ)‖^2`. -/
theorem re_theodorsen_sub_norm_sq {σ : ℝ} (hσ : 0 < σ) :
    (theodorsen σ).re - ‖theodorsen σ‖ ^ 2 =
      (2 / (Real.pi * σ)) / ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 := by
  rw [re_theodorsen_eq_norm_sq hσ, theodorsen_def, norm_div, div_pow]
  ring

/-- Strict Theodorsen disk bound on the imaginary axis: for every `0 < σ`,
`‖Complex.theodorsen σ - 1 / 2‖ < 1 / 2`. -/
theorem norm_theodorsen_sub_half_lt_half {σ : ℝ} (hσ : 0 < σ) :
    ‖theodorsen σ - 1 / 2‖ < 1 / 2 := by
  have hdef := re_theodorsen_sub_norm_sq hσ
  have hden : 0 < ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hankelH2Int_one_add_I_mul_zero_ne_zero hσ))
  have hpos : 0 < (theodorsen σ).re - ‖theodorsen σ‖ ^ 2 := by
    rw [hdef]; exact div_pos (div_pos two_pos (mul_pos Real.pi_pos hσ)) hden
  have hsq : ‖theodorsen σ - 1 / 2‖ ^ 2 = ‖theodorsen σ‖ ^ 2 - (theodorsen σ).re + 1 / 4 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_div, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat, neg_zero,
      zero_div, sub_zero]
    ring
  have hlt : ‖theodorsen σ - 1 / 2‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt

/-- Strict positivity of the real part `0 < (Complex.theodorsen σ).re` for all `0 < σ`. -/
theorem re_theodorsen_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (theodorsen σ).re := by
  rw [re_theodorsen_eq_norm_sq hσ]
  exact div_pos (by positivity)
    (sq_pos_of_pos (norm_pos_iff.mpr (hankelH2Int_one_add_I_mul_zero_ne_zero hσ)))

/-- Strict upper bound `(Complex.theodorsen σ).re < 1` for all `0 < σ`. -/
theorem re_theodorsen_lt_one {σ : ℝ} (hσ : 0 < σ) : (theodorsen σ).re < 1 := by
  rw [re_theodorsen_eq_norm_sq hσ,
    div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr (hankelH2Int_one_add_I_mul_zero_ne_zero hσ))),
    norm_sq_hankelH2Int_one_add_I_mul_zero hσ]
  have hpi : 0 < 2 / (Real.pi * σ) := div_pos two_pos (mul_pos Real.pi_pos hσ)
  have h4 : 4 / (Real.pi * σ) = 2 * (2 / (Real.pi * σ)) := by ring
  nlinarith [sq_nonneg ‖hankelH2Int 0 σ‖]

/-- Nonvanishing `Complex.theodorsen σ ≠ 0` for all `0 < σ`. -/
theorem theodorsen_ne_zero {σ : ℝ} (hσ : 0 < σ) : theodorsen σ ≠ 0 :=
  div_ne_zero (hankelH2Int_ne_zero 1 hσ) (hankelH2Int_one_add_I_mul_zero_ne_zero hσ)

/-- Strict modulus bound `‖Complex.theodorsen σ‖ < 1` for all `0 < σ`. -/
theorem norm_theodorsen_lt_one {σ : ℝ} (hσ : 0 < σ) : ‖theodorsen σ‖ < 1 := by
  rw [theodorsen_def, norm_div,
    div_lt_one (norm_pos_iff.mpr (hankelH2Int_one_add_I_mul_zero_ne_zero hσ))]
  have hsq : ‖hankelH2Int 1 σ‖ ^ 2 < ‖hankelH2Int 1 σ + I * hankelH2Int 0 σ‖ ^ 2 := by
    rw [norm_sq_hankelH2Int_one_add_I_mul_zero hσ]
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) (mul_pos Real.pi_pos hσ),
      sq_nonneg ‖hankelH2Int 0 σ‖]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- `Complex.theodorsen` is `C^∞`-smooth at every `0 < σ`. -/
theorem contDiffAt_theodorsen {σ : ℝ} (hσ : 0 < σ) : ContDiffAt ℝ ∞ theodorsen σ := by
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ hankelH2Int 1 t) σ := contDiffAt_hankelH2Int 1 hσ
  have h0 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ hankelH2Int 0 t) σ := contDiffAt_hankelH2Int 0 hσ
  have hden : ContDiffAt ℝ ∞ (fun t : ℝ ↦ hankelH2Int 1 t + I * hankelH2Int 0 t) σ :=
    h1.add (contDiffAt_const.mul h0)
  have hfun : theodorsen = fun t : ℝ ↦
      hankelH2Int 1 t * (hankelH2Int 1 t + I * hankelH2Int 0 t)⁻¹ := by
    ext t; rfl
  rw [hfun]
  exact h1.mul (hden.inv (hankelH2Int_one_add_I_mul_zero_ne_zero hσ))

/-- `Complex.theodorsen` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_theodorsen_Ioi : ContDiffOn ℝ ∞ theodorsen (Ioi 0) :=
  fun _ hσ ↦ (contDiffAt_theodorsen hσ).contDiffWithinAt

/-- Quasi-steady small-frequency limit `lim_{σ → 0⁺} Complex.theodorsen σ = 1`. -/
theorem tendsto_theodorsen_nhdsGT_zero : Tendsto theodorsen (𝓝[>] 0) (𝓝 1) := by
  have hJ1 : Tendsto (fun σ : ℝ ↦ σ * Real.besselJ 1 σ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun σ : ℝ ↦ σ * Real.besselJ (1 : ℤ) σ :=
      continuous_id.mul (Real.continuous_besselJ_int 1)
    simpa [Int.cast_one] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hY1 : Tendsto (fun σ : ℝ ↦ σ * Real.besselYInt 1 σ) (𝓝[>] 0) (𝓝 (-(2 / Real.pi))) := by
    have h := Real.tendsto_pow_mul_besselYInt_natCast (m := 1) le_rfl
    simpa [pow_one, neg_div] using h
  have hH1 : Tendsto (fun σ : ℝ ↦ (σ : ℂ) * hankelH2Int 1 σ) (𝓝[>] 0)
      (𝓝 ((2 / Real.pi : ℂ) * I)) := by
    have h1 := (continuous_ofReal.tendsto 0).comp hJ1
    have h2 := ((continuous_ofReal.tendsto _).comp hY1).const_mul I
    have hsub := h1.sub h2
    have hlim : ((0 : ℝ) : ℂ) - I * ((-(2 / Real.pi) : ℝ) : ℂ) = (2 / Real.pi : ℂ) * I := by
      push_cast; ring
    rw [hlim] at hsub
    refine hsub.congr' (Eventually.of_forall fun σ ↦ ?_)
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [hankelH2Int_def]
    simp only [Int.cast_one]
    push_cast; ring
  have hJ0 : Tendsto (fun σ : ℝ ↦ σ * Real.besselJ 0 σ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun σ : ℝ ↦ σ * Real.besselJ (0 : ℤ) σ :=
      continuous_id.mul (Real.continuous_besselJ_int 0)
    simpa [Int.cast_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hY0 : Tendsto (fun σ : ℝ ↦ σ * Real.besselYInt 0 σ) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun σ : ℝ ↦ σ * Real.log (σ / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ Real.log u * u) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have h0 : Tendsto (fun σ : ℝ ↦ σ / 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun σ : ℝ ↦ σ / 2 := continuous_id.div_const 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hhalf : Tendsto (fun σ : ℝ ↦ σ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨h0, eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ half_pos hσ⟩
      refine (((h1.comp hhalf).const_mul 2).congr' ?_).trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with σ _; dsimp only [Function.comp_apply]; ring
    have hid : Tendsto (fun σ : ℝ ↦ σ) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomb := (hid.mul Real.tendsto_besselYInt_zero_sub_log).add
      ((hlog.const_mul (2 / Real.pi)).add
        (hid.const_mul (2 / Real.pi * Real.eulerMascheroniConstant)))
    refine (hcomb.congr' (Eventually.of_forall fun σ ↦ by ring)).trans (by simp)
  have hH0 : Tendsto (fun σ : ℝ ↦ (σ : ℂ) * hankelH2Int 0 σ) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (continuous_ofReal.tendsto 0).comp hJ0
    have h2 := ((continuous_ofReal.tendsto 0).comp hY0).const_mul I
    have hsub := h1.sub h2
    have hlim : ((0 : ℝ) : ℂ) - I * ((0 : ℝ) : ℂ) = 0 := by simp
    rw [hlim] at hsub
    refine hsub.congr' (Eventually.of_forall fun σ ↦ ?_)
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [hankelH2Int_def]
    simp only [Int.cast_zero]
    push_cast; ring
  have hlim_ne : ((2 / Real.pi : ℂ) * I) + I * 0 ≠ 0 := by
    simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  have hdiv : Tendsto (fun σ : ℝ ↦
      ((σ : ℂ) * hankelH2Int 1 σ) /
        ((σ : ℂ) * hankelH2Int 1 σ + I * ((σ : ℂ) * hankelH2Int 0 σ))) (𝓝[>] 0) (𝓝 1) := by
    have h := hH1.div (hH1.add (hH0.const_mul I)) hlim_ne
    have h1 : ((2 / Real.pi : ℂ) * I) / ((2 / Real.pi : ℂ) * I + I * 0) = 1 := by
      rw [mul_zero, add_zero, div_self (by
        simp [ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero])]
    rw [h1] at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  rw [theodorsen_def, show (σ : ℂ) * hankelH2Int 1 σ + I * ((σ : ℂ) * hankelH2Int 0 σ) =
    (σ : ℂ) * (hankelH2Int 1 σ + I * hankelH2Int 0 σ) by ring, mul_div_mul_left _ _ hσC]

/-- Concrete oscillatory witness at `σ = 1`: `0 < Re(C(1)) < 1` and `‖C(1) - 1 / 2‖ < 1 / 2`. -/
theorem theodorsen_one_spec :
    0 < (theodorsen 1).re ∧ (theodorsen 1).re < 1 ∧ ‖theodorsen 1 - 1 / 2‖ < 1 / 2 :=
  ⟨re_theodorsen_pos zero_lt_one, re_theodorsen_lt_one zero_lt_one,
    norm_theodorsen_sub_half_lt_half zero_lt_one⟩

end Complex

end
