module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Polygamma Functions, Hurwitz Series, Gauss–Laplace Integrals, and Wendel's Inequality

This module defines the real polygamma function `Real.polygamma` as the iterated derivative of
`Real.digamma` and extends `TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma`'s `Complex.polygamma`
with:

- `Complex.exists_ball_linear_lower_bound`, `Complex.isOpen_forall_add_natCast_ne_zero`,
  `Complex.analyticOnNhd_polygamma`, `Complex.polygamma_add_one`, `Complex.polygamma_add_nat`,
  `Complex.two_pow_mul_polygamma_two_mul`, `Complex.polygamma_one_one_sub_add`,
  `Complex.polygamma_one_one`, and `Complex.polygamma_one_one_half`.
- `Real.polygamma`, `Real.polygamma_def`, `Real.polygamma_zero`, `Real.polygamma_succ`,
  `Real.polygamma_one`, `Real.ofReal_polygamma`, `Real.ofReal_polygamma_of_pos`,
  `Real.contDiffAt_polygamma`, `Real.contDiffOn_polygamma_Ioi`, `Real.differentiableAt_polygamma`.
- `Real.summable_abs_polygamma_series`, `Real.hasSum_polygamma`, `Real.hasSum_polygamma_of_pos`,
  `Real.polygamma_one_one`, `Real.polygamma_one_one_half`: Hurwitz series ($m \ge 1$) and trigamma
  special values $\psi^{(1)}(1) = \pi^2/6$ and $\psi^{(1)}(1/2) = \pi^2/2$.
- `Real.polygamma_add_one`, `Real.polygamma_add_one_of_pos`, `Real.polygamma_add_nat`,
  `Real.polygamma_add_nat_of_pos`, `Real.two_pow_mul_polygamma_two_mul`,
  `Real.two_pow_mul_polygamma_two_mul_of_pos`, `Real.polygamma_one_one_sub_add`: shift recurrence,
  Legendre duplication, and trigamma reflection.
- `Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi`, `Real.neg_one_pow_mul_polygamma_eq_integral`,
  `Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi`, `Real.digamma_sub_digamma_eq_integral`,
  `Real.integrableOn_euler_kernel_Ioi`, `Real.eulerMascheroniConstant_eq_integral`,
  `Real.integrableOn_gauss_digamma_Ioi`,
  `Real.digamma_eq_integral_Ioi`: Laplace and Gauss integral representations on $(0, \infty)$.
- `Real.neg_one_pow_mul_polygamma_pos`, `Real.isCompletelyMonotoneOnIoi_neg_one_pow_mul_polygamma`,
  `Real.strictMonoOn_digamma_Ioi`, `Real.strictConcaveOn_digamma_Ioi`,
  `Real.mul_rpow_le_Gamma_add_div_Gamma`, `Real.Gamma_add_div_Gamma_le_rpow`: complete monotonicity,
  digamma monotonicity/concavity, and Wendel's Gamma-ratio inequality.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Complex

/-- Quantitative open-ball linear lower bound off `-ℕ`: for every `z₀ : ℂ` with
`∀ k : ℕ, z₀ + k ≠ 0`, there exist `δ > 0` and `c > 0` such that `c * (k + 1) ≤ ‖w + k‖` for all
`w ∈ Metric.ball z₀ δ` and `k : ℕ`. -/
theorem exists_ball_linear_lower_bound {z₀ : ℂ} (hz₀ : ∀ k : ℕ, z₀ + k ≠ 0) :
    ∃ δ > 0, ∃ c > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ ‖w + k‖ := by
  let N : ℕ := 2 * ⌈‖z₀‖⌉₊ + 2
  have hS_ne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by positivity)
  let d : ℝ := (Finset.range N).inf' hS_ne fun k ↦ ‖z₀ + k‖
  have hd_pos : 0 < d := (Finset.lt_inf'_iff hS_ne).mpr fun k _ ↦ norm_pos_iff.mpr (hz₀ k)
  let δ : ℝ := min (d / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hd_pos) (by norm_num)
  let c : ℝ := min (d / (2 * (N : ℝ))) (1 / 4)
  have hc_pos : 0 < c := lt_min (div_pos hd_pos (by positivity)) (by norm_num)
  refine ⟨δ, hδ_pos, c, hc_pos, fun w hw k ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_d : ‖w - z₀‖ < d / 2 := hw.trans_le (min_le_left _ _)
  have hw_half : ‖w - z₀‖ < 1 / 2 := hw.trans_le (min_le_right _ _)
  by_cases hk : k < N
  · have hzk : d ≤ ‖z₀ + k‖ := Finset.inf'_le _ (Finset.mem_range.mpr hk)
    have htri : ‖z₀ + k‖ - ‖w - z₀‖ ≤ ‖w + k‖ := by
      have h1 := norm_sub_norm_le (z₀ + k) (z₀ - w)
      rwa [norm_sub_rev z₀ w, show z₀ + (k : ℂ) - (z₀ - w) = w + k by ring] at h1
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    have hc1 : c ≤ d / (2 * (N : ℝ)) := min_le_left _ _
    calc
      c * ((k : ℝ) + 1) ≤ d / (2 * (N : ℝ)) * (N : ℝ) := by gcongr
      _ = d / 2 := by field_simp [show (N : ℝ) ≠ 0 by positivity]
      _ ≤ ‖w + k‖ := by linarith
  · have hkN : (2 : ℝ) * ⌈‖z₀‖⌉₊ + 2 ≤ k := by exact_mod_cast le_of_not_gt hk
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + 1 / 2 := by
      have h2 := norm_add_le (w - z₀) z₀
      rw [sub_add_cancel] at h2; linarith
    have htri : (k : ℝ) - ‖w‖ ≤ ‖w + k‖ := by
      simpa only [Complex.norm_natCast, add_comm] using norm_sub_le_norm_add (k : ℂ) w
    have hk_ceil : ‖z₀‖ ≤ ⌈‖z₀‖⌉₊ := Nat.le_ceil ‖z₀‖
    have hc2 : c ≤ 1 / 4 := min_le_right _ _
    calc
      c * ((k : ℝ) + 1) ≤ (1 / 4) * ((k : ℝ) + 1) := by gcongr
      _ ≤ (k : ℝ) / 2 := by linarith
      _ ≤ ‖w + k‖ := by linarith

/-- The complement `{z : ℂ | ∀ k : ℕ, z + k ≠ 0}` of the nonpositive integers is open in `ℂ`. -/
theorem isOpen_forall_add_natCast_ne_zero : IsOpen {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_linear_lower_bound hz
  refine ⟨δ, hδ, fun w hw k hwk ↦ ?_⟩
  have hpos : 0 < c * ((k : ℝ) + 1) := by positivity
  have hle := hbound w hw k
  rw [hwk, norm_zero] at hle; linarith

/-- For every `m : ℕ`, `Complex.polygamma m` is complex analytic on `{z : ℂ | ∀ k : ℕ, z + k ≠ 0}`.
-/
theorem analyticOnNhd_polygamma (m : ℕ) :
    AnalyticOnNhd ℂ (polygamma m) {z : ℂ | ∀ k : ℕ, z + k ≠ 0} :=
  fun _ hz ↦ analyticAt_polygamma m fun k hk ↦ hz k (by linear_combination hk)

end Complex

namespace Real

/-- The real polygamma function `ψ^{(m)}(x)`, defined as `iteratedDeriv m digamma x`. -/
def polygamma (m : ℕ) (x : ℝ) : ℝ := iteratedDeriv m digamma x

/-- Definitional unfolding of `Real.polygamma`. -/
theorem polygamma_def (m : ℕ) (x : ℝ) : polygamma m x = iteratedDeriv m digamma x := (rfl)

/-- Order-zero real polygamma coincides with `Real.digamma`. -/
@[simp, grind =]
theorem polygamma_zero (x : ℝ) : polygamma 0 x = digamma x := by simp [polygamma_def]

/-- Successor derivative recurrence `ψ^{(m+1)}(x) = (d/dx) ψ^{(m)}(x)` on `ℝ`. -/
theorem polygamma_succ (m : ℕ) (x : ℝ) : polygamma (m + 1) x = deriv (polygamma m) x := by
  rw [polygamma_def, funext (polygamma_def m), iteratedDeriv_succ]

/-- The real trigamma function `ψ^{(1)}` is the first derivative of `Real.digamma`. -/
theorem polygamma_one (x : ℝ) : polygamma 1 x = deriv digamma x := by
  rw [polygamma_succ, funext polygamma_zero]

private theorem add_natCast_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : x + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem ofReal_add_natCast_ne_zero {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (k : ℕ) :
    (x : ℂ) + k ≠ 0 := fun h ↦ hx k (by exact_mod_cast h)

private theorem isOpen_real_forall_add_natCast_ne_zero : IsOpen {x : ℝ | ∀ k : ℕ, x + k ≠ 0} := by
  have heq : {x : ℝ | ∀ k : ℕ, x + k ≠ 0} =
      Complex.ofReal ⁻¹' {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, mem_preimage]
    exact ⟨ofReal_add_natCast_ne_zero, fun h k hk ↦ h k (by exact_mod_cast hk)⟩
  rw [heq]
  exact Complex.isOpen_forall_add_natCast_ne_zero.preimage Complex.continuous_ofReal

/-- At every regular real point `x` (`∀ k : ℕ, x + k ≠ 0`), `(Real.polygamma m x : ℂ)` equals
`Complex.polygamma m x`. -/
theorem ofReal_polygamma (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) :
    (polygamma m x : ℂ) = Complex.polygamma m x :=
  (Complex.polygamma_ofReal m fun k hk ↦ hx k (by linear_combination hk)).symm

/-- For every `x > 0` and `m : ℕ`, `(Real.polygamma m x : ℂ) = Complex.polygamma m x`. -/
theorem ofReal_polygamma_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (polygamma m x : ℂ) = Complex.polygamma m x :=
  ofReal_polygamma m (add_natCast_ne_zero_of_pos hx)

/-- `Real.polygamma m` is `C^∞` at every regular real point `x` (`∀ k : ℕ, x + k ≠ 0`). -/
theorem contDiffAt_polygamma (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) :
    ContDiffAt ℝ ∞ (polygamma m) x := by
  have hc : ContDiffAt ℝ ∞ (fun y : ℝ ↦ (Complex.polygamma m (y : ℂ)).re) x :=
    (Complex.analyticAt_polygamma m fun k hk ↦
      ofReal_add_natCast_ne_zero hx k (by linear_combination hk)).contDiffAt.real_of_complex
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_real_forall_add_natCast_ne_zero.mem_nhds hx] with y hy
  rw [← ofReal_polygamma m hy, Complex.ofReal_re]

/-- `Real.polygamma m` is `C^∞` on the positive half-line `(0, ∞)`. -/
theorem contDiffOn_polygamma_Ioi (m : ℕ) : ContDiffOn ℝ ∞ (polygamma m) (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_polygamma m (add_natCast_ne_zero_of_pos hx)).contDiffWithinAt

/-- `Real.polygamma m` is differentiable at every regular real point `x` (`∀ k : ℕ, x + k ≠ 0`). -/
theorem differentiableAt_polygamma (m : ℕ) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) :
    DifferentiableAt ℝ (polygamma m) x :=
  (contDiffAt_polygamma m hx).differentiableAt (by simp)

end Real

namespace Complex

/-! ### Functional equations and reflection for `Complex.polygamma` -/

/-- **Polygamma shift recurrence** (`m ≥ 1`): for `∀ k : ℕ, z + k ≠ 0`,
`ψ^{(m)}(z + 1) = ψ^{(m)}(z) + (-1)^m m! / z^(m + 1)`. -/
theorem polygamma_add_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    polygamma m (z + 1) = polygamma m z + (-1 : ℂ) ^ m * (m.factorial : ℂ) / z ^ (m + 1) := by
  have hz' (k : ℕ) : z ≠ -(k : ℂ) := fun h ↦ hz k (by rw [h, neg_add_cancel])
  have hz1' (k : ℕ) : z + 1 ≠ -(k : ℂ) := fun h ↦
    hz (k + 1) (by push_cast; linear_combination h)
  have hs0 := ((hasSum_nat_add_iff' 1).mpr (hasSum_polygamma hm hz')).congr_fun
    (g := fun k : ℕ ↦ (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / ((k : ℂ) + (z + 1)) ^ (m + 1))
    fun k ↦ by congr 2; push_cast; ring
  have heq := (hasSum_polygamma hm hz1').unique hs0
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at heq
  rw [heq, pow_succ (-1 : ℂ)]; ring

/-- **Iterated polygamma shift recurrence** (`m ≥ 1`). -/
theorem polygamma_add_nat {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    polygamma m (z + n) =
      polygamma m z +
        ∑ k ∈ Finset.range n, (-1 : ℂ) ^ m * (m.factorial : ℂ) / (z + k) ^ (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn (k : ℕ) : z + (n : ℂ) + k ≠ 0 := by
      simpa [add_assoc, ← Nat.cast_add] using hz (n + k)
    rw [Nat.cast_succ, ← add_assoc, polygamma_add_one hm hzn, ih, Finset.sum_range_succ]; ring

/-- **Legendre duplication formula for `Complex.polygamma`** (`m ≥ 1`): for
`∀ k : ℕ, 2 * z + k ≠ 0`, `2^(m + 1) ψ^{(m)}(2z) = ψ^{(m)}(z) + ψ^{(m)}(z + 1/2)`. -/
theorem two_pow_mul_polygamma_two_mul {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * z + k ≠ 0) :
    (2 : ℂ) ^ (m + 1) * polygamma m (2 * z) = polygamma m z + polygamma m (z + 1 / 2) := by
  have hz' (k : ℕ) : 2 * z ≠ -(k : ℂ) := fun h ↦ hz k (by rw [h, neg_add_cancel])
  have hz0 (k : ℕ) : z ≠ -(k : ℂ) := fun h ↦ hz (2 * k) (by push_cast; linear_combination 2 * h)
  have hz1 (k : ℕ) : z + 1 / 2 ≠ -(k : ℂ) := fun h ↦
    hz (2 * k + 1) (by push_cast; linear_combination 2 * h)
  have h2 : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
  have h2z := (hasSum_polygamma hm hz').mul_left ((2 : ℂ) ^ (m + 1))
  have heven := (hasSum_polygamma hm hz0).congr_fun
    (g := fun j : ℕ ↦ (2 : ℂ) ^ (m + 1) *
      ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) /
        (((2 * j : ℕ) : ℂ) + 2 * z) ^ (m + 1))) fun j ↦ by
      have hzj : ((j : ℂ) + z) ^ (m + 1) ≠ 0 :=
        pow_ne_zero (m + 1) fun h ↦ hz0 j (by linear_combination h)
      rw [show ((2 * j : ℕ) : ℂ) + 2 * z = 2 * ((j : ℂ) + z) by push_cast; ring, mul_pow]
      field_simp [hzj, h2]
  have hodd := (hasSum_polygamma hm hz1).congr_fun
    (g := fun j : ℕ ↦ (2 : ℂ) ^ (m + 1) *
      ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) /
        (((2 * j + 1 : ℕ) : ℂ) + 2 * z) ^ (m + 1))) fun j ↦ by
      have hzj : ((j : ℂ) + (z + 1 / 2)) ^ (m + 1) ≠ 0 :=
        pow_ne_zero (m + 1) fun h ↦ hz1 j (by linear_combination h)
      rw [show ((2 * j + 1 : ℕ) : ℂ) + 2 * z = 2 * ((j : ℂ) + (z + 1 / 2)) by push_cast; ring,
        mul_pow]
      field_simp [hzj, h2]
  exact h2z.unique (heven.even_add_odd hodd)

/-- **Euler reflection formula for complex trigamma `ψ^{(1)}`**: for `z ∉ ℤ`,
`ψ^{(1)}(1 - z) + ψ^{(1)}(z) = (π / sin(π z))^2`. -/
theorem polygamma_one_one_sub_add {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    polygamma 1 (1 - z) + polygamma 1 z = (Real.pi / Complex.sin (Real.pi * z)) ^ 2 := by
  have hsin_zero (w : ℂ) : Complex.sin (Real.pi * w) = 0 ↔ ∃ k : ℤ, w = k := by
    rw [Complex.sin_eq_zero_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by linear_combination hk)⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩
  have hz_sin : Complex.sin (Real.pi * z) ≠ 0 :=
    fun h0 ↦ let ⟨k, hk⟩ := (hsin_zero z).mp h0; hz k hk
  have hopen : IsOpen {w : ℂ | Complex.sin (Real.pi * w) ≠ 0} :=
    isOpen_compl_singleton.preimage (by fun_prop)
  have hev : (fun w : ℂ ↦ digamma (1 - w)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ digamma w + Real.pi * Complex.cot (Real.pi * w) := by
    filter_upwards [hopen.mem_nhds hz_sin] with w hw
    exact digamma_one_sub fun k hwk ↦ hw ((hsin_zero w).mpr ⟨k, hwk⟩)
  have hd_dig {w : ℂ} (hw : ∀ k : ℕ, w ≠ -(k : ℂ)) : HasDerivAt digamma (polygamma 1 w) w := by
    simpa [polygamma_zero] using hasDerivAt_polygamma 0 hw
  have hz_pos (k : ℕ) : z ≠ -(k : ℂ) := fun h ↦ hz (-k) (by push_cast; linear_combination h)
  have hz_sub (k : ℕ) : 1 - z ≠ -(k : ℂ) := fun h ↦ hz (1 + k) (by push_cast; linear_combination -h)
  have hd_lhs : HasDerivAt (fun w : ℂ ↦ digamma (1 - w)) (-polygamma 1 (1 - z)) z :=
    ((hd_dig hz_sub).comp z ((hasDerivAt_id' z).const_sub 1)).congr_deriv (by ring)
  have hd_cot : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.cot (Real.pi * w))
      (-((Real.pi : ℂ) / Complex.sin (Real.pi * z)) ^ 2) z := by
    have hmul : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (Real.pi : ℂ)
    have hcos := (Complex.hasDerivAt_cos (Real.pi * z)).comp z hmul
    have hsin := (Complex.hasDerivAt_sin (Real.pi * z)).comp z hmul
    have hdiv := (hcos.div hsin hz_sin).const_mul (Real.pi : ℂ)
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp [Complex.cot, Function.comp_def]
    · have hsc := Complex.cos_sq_add_sin_sq (Real.pi * z)
      dsimp only [Function.comp_apply]
      calc
        (Real.pi : ℂ) *
            ((-Complex.sin (Real.pi * z) * Real.pi * Complex.sin (Real.pi * z) -
                Complex.cos (Real.pi * z) * (Complex.cos (Real.pi * z) * Real.pi)) /
              Complex.sin (Real.pi * z) ^ 2)
          = -((Real.pi : ℂ) ^ 2 *
              (Complex.cos (Real.pi * z) ^ 2 + Complex.sin (Real.pi * z) ^ 2)) /
              Complex.sin (Real.pi * z) ^ 2 := by ring
        _ = -((Real.pi : ℂ) / Complex.sin (Real.pi * z)) ^ 2 := by
            rw [hsc, mul_one, div_pow, neg_div]
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ digamma w + Real.pi * Complex.cot (Real.pi * w))
      (polygamma 1 z - (Real.pi / Complex.sin (Real.pi * z)) ^ 2) z :=
    ((hd_dig hz_pos).add hd_cot).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linear_combination -heq

end Complex

namespace Real

/-- For `m ≥ 1` and every `x : ℝ`, the real Hurwitz partial-fraction series for `ψ^{(m)}(x)`
converges absolutely. -/
theorem summable_abs_polygamma_series {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Summable fun k : ℕ ↦ |(-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1)| := by
  refine (Complex.summable_norm_polygamma_series hm (x : ℂ)).congr fun k ↦ ?_
  have hcast : (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / ((k : ℂ) + (x : ℂ)) ^ (m + 1) =
      (((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1) : ℝ) : ℂ) := by
    push_cast; rw [add_comm (x : ℂ) (k : ℂ)]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- **Real Hurwitz partial-fraction series for `Real.polygamma`**: for `m ≥ 1` and `x : ℝ` with
`∀ k : ℕ, x + k ≠ 0`, `ψ^{(m)}(x) = ∑_{k=0}^∞ (-1)^(m + 1) m! / (x + k)^(m + 1)`. -/
theorem hasSum_polygamma {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1))
      (polygamma m x) := by
  have hc := Complex.hasSum_re (Complex.hasSum_polygamma hm (z := (x : ℂ))
    fun k hk ↦ ofReal_add_natCast_ne_zero hx k (by linear_combination hk))
  rw [← ofReal_polygamma m hx, Complex.ofReal_re] at hc
  refine hc.congr_fun fun k ↦ ?_
  have hcast : (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) / ((k : ℂ) + (x : ℂ)) ^ (m + 1) =
      (((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1) : ℝ) : ℂ) := by
    push_cast; rw [add_comm (x : ℂ) (k : ℂ)]
  rw [hcast, Complex.ofReal_re]

/-- Specialization of `Real.hasSum_polygamma` to `x > 0`. -/
theorem hasSum_polygamma_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (x + k) ^ (m + 1))
      (polygamma m x) :=
  hasSum_polygamma hm (add_natCast_ne_zero_of_pos hx)

/-- **Real polygamma shift recurrence** (`m ≥ 1`, `∀ k : ℕ, x + k ≠ 0`). -/
theorem polygamma_add_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) :
    polygamma m (x + 1) = polygamma m x + (-1 : ℝ) ^ m * (m.factorial : ℝ) / x ^ (m + 1) := by
  have hx1 (k : ℕ) : x + 1 + k ≠ 0 := by simpa [add_assoc, add_comm (1 : ℝ)] using hx (k + 1)
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_polygamma m hx1, ofReal_polygamma m hx]
  simpa using Complex.polygamma_add_one hm (ofReal_add_natCast_ne_zero hx)

/-- Specialization of `Real.polygamma_add_one` to `x > 0`. -/
theorem polygamma_add_one_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    polygamma m (x + 1) = polygamma m x + (-1 : ℝ) ^ m * (m.factorial : ℝ) / x ^ (m + 1) :=
  polygamma_add_one hm (add_natCast_ne_zero_of_pos hx)

/-- **Iterated real polygamma shift recurrence** (`m ≥ 1`, `∀ k : ℕ, x + k ≠ 0`). -/
theorem polygamma_add_nat {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0) (n : ℕ) :
    polygamma m (x + n) =
      polygamma m x +
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ m * (m.factorial : ℝ) / (x + k) ^ (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn (k : ℕ) : x + (n : ℝ) + k ≠ 0 := by
      simpa [add_assoc, ← Nat.cast_add] using hx (n + k)
    rw [Nat.cast_succ, ← add_assoc, polygamma_add_one hm hxn, ih, Finset.sum_range_succ]; ring

/-- Specialization of `Real.polygamma_add_nat` to `x > 0`. -/
theorem polygamma_add_nat_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    polygamma m (x + n) =
      polygamma m x +
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ m * (m.factorial : ℝ) / (x + k) ^ (m + 1) :=
  polygamma_add_nat hm (add_natCast_ne_zero_of_pos hx) n

/-- **Legendre duplication formula for `Real.polygamma`** (`m ≥ 1`, `∀ k : ℕ, 2 * x + k ≠ 0`). -/
theorem two_pow_mul_polygamma_two_mul {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : ∀ k : ℕ, 2 * x + k ≠ 0) :
    (2 : ℝ) ^ (m + 1) * polygamma m (2 * x) = polygamma m x + polygamma m (x + 1 / 2) := by
  have hx0 (k : ℕ) : x + k ≠ 0 := fun h ↦ hx (2 * k) (by push_cast; linarith)
  have hx1 (k : ℕ) : x + 1 / 2 + k ≠ 0 := fun h ↦ hx (2 * k + 1) (by push_cast; linarith)
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_polygamma m hx, ofReal_polygamma m hx0, ofReal_polygamma m hx1]
  simpa using Complex.two_pow_mul_polygamma_two_mul hm (z := (x : ℂ))
    fun k hk ↦ hx k (by exact_mod_cast hk)

/-- Specialization of `Real.two_pow_mul_polygamma_two_mul` to `x > 0`. -/
theorem two_pow_mul_polygamma_two_mul_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (m + 1) * polygamma m (2 * x) = polygamma m x + polygamma m (x + 1 / 2) :=
  two_pow_mul_polygamma_two_mul hm fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Euler reflection formula for real trigamma `ψ^{(1)}`**: for `x ∉ ℤ`,
`ψ^{(1)}(1 - x) + ψ^{(1)}(x) = (π / sin(π x))^2`. -/
theorem polygamma_one_one_sub_add {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    polygamma 1 (1 - x) + polygamma 1 x = (Real.pi / Real.sin (Real.pi * x)) ^ 2 := by
  have hx0 (k : ℕ) : x + k ≠ 0 := fun h ↦ hx (-k) (by push_cast; linarith)
  have hx1 (k : ℕ) : 1 - x + k ≠ 0 := fun h ↦ hx (1 + k) (by push_cast; linarith)
  apply Complex.ofReal_injective; push_cast
  rw [ofReal_polygamma 1 hx1, ofReal_polygamma 1 hx0]
  simpa using Complex.polygamma_one_one_sub_add (z := (x : ℂ)) fun k hk ↦
    hx k (by exact_mod_cast hk)

/-- **Basel trigamma value**: `ψ^{(1)}(1) = π² / 6`. -/
@[simp, grind =]
theorem polygamma_one_one : polygamma 1 1 = Real.pi ^ 2 / 6 := by
  have hs := hasSum_polygamma_of_pos (le_refl 1) zero_lt_one
  have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero,
    sub_zero, Nat.cast_add, Nat.cast_one] at hz
  exact hs.unique (hz.congr_fun fun k ↦ by simp [add_comm])

/-- **Half-integer trigamma value**: `ψ^{(1)}(1 / 2) = π² / 2`. -/
theorem polygamma_one_one_half : polygamma 1 (1 / 2) = Real.pi ^ 2 / 2 := by
  have hdup := two_pow_mul_polygamma_two_mul_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    polygamma_one_one] at hdup
  linarith

/-- **Strict positivity of alternating polygamma values**: for `m ≥ 1` and `x > 0`,
`0 < (-1)^(m + 1) ψ^{(m)}(x)`. -/
theorem neg_one_pow_mul_polygamma_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < (-1 : ℝ) ^ (m + 1) * polygamma m x := by
  have hp' : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 1) * polygamma m x) :=
    ((hasSum_polygamma_of_pos hm hx).mul_left ((-1 : ℝ) ^ (m + 1))).congr_fun fun k ↦ by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hterm (k : ℕ) : 0 < (m.factorial : ℝ) / (x + k) ^ (m + 1) := by
    have : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  exact hasSum_lt (f := 0) (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hasSum_zero hp'

/-- **Complete monotonicity of `(-1)^(m + 1) ψ^{(m)}`** on `(0, ∞)` for every `m ≥ 1`. -/
theorem isCompletelyMonotoneOnIoi_neg_one_pow_mul_polygamma {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * polygamma m x) := by
  have hiter (n : ℕ) : iteratedDeriv n (polygamma m) = polygamma (n + m) := by
    induction n with
    | zero => simp
    | succ n ih => ext y; rw [iteratedDeriv_succ, ih, Nat.succ_add, polygamma_succ]
  refine ⟨(contDiffOn_polygamma_Ioi m).const_smul ((-1 : ℝ) ^ (m + 1)), fun n x hx ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, hiter n, ← mul_assoc, ← pow_add,
    show n + (m + 1) = n + m + 1 by omega]
  exact (neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ n + m) hx).le

/-- `Real.digamma` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_digamma_Ioi : StrictMonoOn digamma (Set.Ioi 0) := by
  have hcont : ContinuousOn digamma (Set.Ioi 0) := by
    simpa [funext polygamma_zero] using (contDiffOn_polygamma_Ioi 0).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  simpa [polygamma_one] using neg_one_pow_mul_polygamma_pos (le_refl 1) hx

/-- `Real.digamma` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_digamma_Ioi : StrictConcaveOn ℝ (Set.Ioi 0) digamma := by
  have hcont : ContinuousOn digamma (Set.Ioi 0) := by
    simpa [funext polygamma_zero] using (contDiffOn_polygamma_Ioi 0).continuousOn
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi 0) hcont fun x hx ↦ ?_
  have hpos := neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ 2) hx
  change deriv (deriv digamma) x < 0
  rw [← funext polygamma_one, ← polygamma_succ]
  change polygamma 2 x < 0
  linarith [show (-1 : ℝ) ^ (2 + 1) * polygamma 2 x = -polygamma 2 x by ring]

/-- **Wendel's Gamma-ratio lower inequality**: for all `x > 0` and `s ∈ [0, 1]`,
`x * (x + s) ^ (s - 1) ≤ Γ(x + s) / Γ(x)`. -/
theorem mul_rpow_le_Gamma_add_div_Gamma {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    x * (x + s) ^ (s - 1) ≤ Gamma (x + s) / Gamma x := by
  obtain ⟨hs0, hs1⟩ := hs
  have hxs : 0 < x + s := by linarith
  have hconv := convexOn_log_Gamma.2 (mem_Ioi.mpr hxs) (mem_Ioi.mpr (by linarith : 0 < x + s + 1))
    hs0 (sub_nonneg.mpr hs1) (by ring : s + (1 - s) = 1)
  simp only [smul_eq_mul, Function.comp_apply,
    show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring] at hconv
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne',
    Gamma_add_one hxs.ne', log_mul hxs.ne' (Gamma_pos_of_pos hxs).ne'] at hconv
  have hlog_le : log (x * (x + s) ^ (s - 1)) ≤ log (Gamma (x + s) / Gamma x) := by
    rw [log_mul hx.ne' (rpow_pos_of_pos hxs _).ne', log_rpow hxs,
      log_div (Gamma_pos_of_pos hxs).ne' (Gamma_pos_of_pos hx).ne']
    linarith
  exact (log_le_log_iff (by positivity)
    (div_pos (Gamma_pos_of_pos hxs) (Gamma_pos_of_pos hx))).mp hlog_le

/-- **Wendel's Gamma-ratio upper inequality**: for all `x > 0` and `s ∈ [0, 1]`,
`Γ(x + s) / Γ(x) ≤ x ^ s`. -/
theorem Gamma_add_div_Gamma_le_rpow {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Gamma (x + s) / Gamma x ≤ x ^ s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hxs : 0 < x + s := by linarith
  have hconv := convexOn_log_Gamma.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr (by linarith : 0 < x + 1))
    (sub_nonneg.mpr hs1) hs0 (by ring : 1 - s + s = 1)
  simp only [smul_eq_mul, Function.comp_apply,
    show (1 - s) * x + s * (x + 1) = x + s by ring] at hconv
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne'] at hconv
  have hlog_le : log (Gamma (x + s) / Gamma x) ≤ log (x ^ s) := by
    rw [log_div (Gamma_pos_of_pos hxs).ne' (Gamma_pos_of_pos hx).ne', log_rpow hx]
    linarith
  exact (log_le_log_iff (div_pos (Gamma_pos_of_pos hxs) (Gamma_pos_of_pos hx))
    (rpow_pos_of_pos hx s)).mp hlog_le

end Real

namespace Complex

/-- Complex Basel trigamma value: `ψ^{(1)}(1) = π² / 6`. -/
@[simp, grind =]
theorem polygamma_one_one : polygamma 1 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have h := Real.ofReal_polygamma_of_pos 1 zero_lt_one
  rw [Real.polygamma_one_one] at h; simpa using h.symm

/-- Complex half-integer trigamma value: `ψ^{(1)}(1 / 2) = π² / 2`. -/
theorem polygamma_one_one_half : polygamma 1 (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  have h := Real.ofReal_polygamma_of_pos 1 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.polygamma_one_one_half] at h; simpa using h.symm

end Complex

/-! ### Gauss and Laplace integral representations on `(0, ∞)` -/

namespace Real

private theorem hasSum_geometric_exp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ exp (-(k : ℝ) * t)) ((1 - exp (-t))⁻¹) := by
  have hlt : exp (-t) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  refine (hasSum_geometric_of_lt_one (exp_pos (-t)).le hlt).congr_fun fun k ↦ ?_
  rw [← exp_natCast_mul]; ring_nf

private theorem integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-(r * t))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

private theorem integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), exp (-(r * t)) = 1 / r := by
  simpa [Gamma_one] using integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr

private theorem lintegral_pow_mul_exp_div_one_sub_exp {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ m * exp (-x * t) / (1 - exp (-t))) =
      ENNReal.ofReal ((-1 : ℝ) ^ (m + 1) * polygamma m x) := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ t ^ m * exp (-((x + k) * t))
  have hg_nn (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ g k t := by dsimp [g]; positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (t ^ m * exp (-x * t) / (1 - exp (-t))) =
        ∑' k : ℕ, ENNReal.ofReal (g k t) := by
    have hsum : HasSum (fun k : ℕ ↦ g k t) (t ^ m * exp (-x * t) / (1 - exp (-t))) := by
      have hg := (hasSum_geometric_exp_neg ht).mul_left (t ^ m * exp (-x * t))
      rw [← div_eq_mul_inv] at hg
      exact hg.congr_fun fun k ↦ by dsimp only [g]; rw [mul_assoc, ← exp_add]; congr 2; ring
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn k ht) hsum.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_tsum fun k ↦ (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (g k t)).aemeasurable]
  have hterm (k : ℕ) : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g k t) =
      ENNReal.ofReal ((m.factorial : ℝ) / (x + k) ^ (m + 1)) := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint : IntegrableOn (g k) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hxk)
        |>.congr_fun (fun t _ ↦ by dsimp [g]; rw [add_sub_cancel_right, rpow_natCast])
          measurableSet_Ioi
    have hval : ∫ t in Ioi (0 : ℝ), g k t = (m.factorial : ℝ) / (x + k) ^ (m + 1) := by
      have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hxk
      rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow hxk.le,
        show (x + (k : ℝ)) ^ ((m : ℝ) + 1) = (x + k) ^ (m + 1) by
          exact_mod_cast rpow_natCast (x + k) (m + 1)] at he
      have hcongr : ∫ t in Ioi (0 : ℝ), g k t =
          ∫ t in Ioi (0 : ℝ), t ^ (m : ℝ) * exp (-((x + k) * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; rw [rpow_natCast]
      rw [hcongr, he, div_eq_inv_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hg_nn k ht), hval]
  simp_rw [hterm]
  have hp' : HasSum (fun k : ℕ ↦ (m.factorial : ℝ) / (x + k) ^ (m + 1))
      ((-1 : ℝ) ^ (m + 1) * polygamma m x) :=
    ((hasSum_polygamma_of_pos hm hx).mul_left ((-1 : ℝ) ^ (m + 1))).congr_fun fun k ↦ by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    have : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity) hp'.summable, hp'.tsum_eq]

/-- Integrability of `t^m e^{-x t} / (1 - e^{-t})` on `(0, ∞)` for `m ≥ 1` and `x > 0`. -/
theorem integrableOn_pow_mul_exp_div_one_sub_exp_Ioi {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * exp (-x * t) / (1 - exp (-t))) (Set.Ioi 0) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
    have : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    positivity), lintegral_pow_mul_exp_div_one_sub_exp hm hx]
  exact ENNReal.ofReal_lt_top

/-- **Laplace integral representation of `Real.polygamma`** (`m ≥ 1`, `x > 0`):
`(-1)^(m + 1) ψ^{(m)}(x) = ∫_{t > 0} t^m e^{-x t} / (1 - e^{-t}) dt`. -/
theorem neg_one_pow_mul_polygamma_eq_integral {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ (m + 1) * polygamma m x =
      ∫ t in Set.Ioi 0, t ^ m * exp (-x * t) / (1 - exp (-t)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ m * exp (-x * t) / (1 - exp (-t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
    lintegral_pow_mul_exp_div_one_sub_exp hm hx,
    ENNReal.toReal_ofReal (neg_one_pow_mul_polygamma_pos hm hx).le]

private theorem lintegral_exp_sub_exp_div_one_sub_exp_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-x * t) - exp (-y * t)) / (1 - exp (-t))) =
      ENNReal.ofReal (digamma y - digamma x) := by
  have hy : 0 < y := hx.trans_le hxy
  let g : ℕ → ℝ → ℝ := fun k t ↦ exp (-((x + k) * t)) - exp (-((y + k) * t))
  have hg_nonneg (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ g k t :=
    sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal ((exp (-x * t) - exp (-y * t)) / (1 - exp (-t))) =
        ∑' k : ℕ, ENNReal.ofReal (g k t) := by
    have hsum : HasSum (fun k : ℕ ↦ g k t) ((exp (-x * t) - exp (-y * t)) / (1 - exp (-t))) := by
      have hg := (hasSum_geometric_exp_neg ht).mul_left (exp (-x * t) - exp (-y * t))
      rw [← div_eq_mul_inv] at hg
      refine hg.congr_fun fun k ↦ ?_
      dsimp only [g]; rw [sub_mul, ← exp_add, ← exp_add]; congr 2 <;> ring
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nonneg k ht) hsum.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_tsum fun k ↦ (by fun_prop : Measurable fun t ↦ ENNReal.ofReal (g k t)).aemeasurable]
  have hterm (k : ℕ) : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g k t) =
      ENNReal.ofReal (1 / (x + k) - 1 / (y + k)) := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hyk : 0 < y + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint1 := integrableOn_exp_neg_mul_Ioi hxk
    have hint2 := integrableOn_exp_neg_mul_Ioi hyk
    have hint_g : IntegrableOn (g k) (Ioi 0) :=
      (hint1.sub hint2).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
    have hval_g : ∫ t in Ioi (0 : ℝ), g k t = 1 / (x + k) - 1 / (y + k) := by
      change ∫ t in Ioi (0 : ℝ), (exp (-((x + k) * t)) - exp (-((y + k) * t))) = _
      rw [integral_sub hint1 hint2, integral_exp_neg_mul_Ioi hxk, integral_exp_neg_mul_Ioi hyk]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hg_nonneg k ht), hval_g]
  simp_rw [hterm]
  have hgauss_re (u : ℝ) (hu : 0 < u) :
      HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / (u + k))
        (digamma u + eulerMascheroniConstant) := by
    have hs := Complex.hasSum_re (Complex.summable_gaussSeries (u : ℂ)).hasSum
    have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries (s := (u : ℂ)) fun k hk ↦
      add_natCast_ne_zero_of_pos hu k
        (by exact_mod_cast (by linear_combination hk : (u : ℂ) + k = 0)))
    rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
      Complex.ofReal_re] at heq
    rw [show (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((u : ℂ) + k))).re =
      digamma u + eulerMascheroniConstant by linarith] at hs
    refine hs.congr_fun fun k ↦ ?_
    have hc : 1 / ((k : ℂ) + 1) - 1 / ((u : ℂ) + k) =
        (((1 / ((k : ℝ) + 1) - 1 / (u + k) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
  have hdiff_sum : HasSum (fun k : ℕ ↦ 1 / (x + k) - 1 / (y + k))
      (digamma y + eulerMascheroniConstant - (digamma x + eulerMascheroniConstant)) :=
    ((hgauss_re y hy).sub (hgauss_re x hx)).congr_fun fun k ↦ by ring
  rw [show digamma y + eulerMascheroniConstant - (digamma x + eulerMascheroniConstant) =
    digamma y - digamma x by ring] at hdiff_sum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxk (by linarith))) hdiff_sum.summable,
    hdiff_sum.tsum_eq]

/-- Integrability of `(e^{-x t} - e^{-y t}) / (1 - e^{-t})` on `(0, ∞)` for `x > 0` and `y > 0`. -/
theorem integrableOn_exp_sub_exp_div_one_sub_exp_Ioi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ (exp (-x * t) - exp (-y * t)) / (1 - exp (-t))) (Set.Ioi 0) := by
  have hle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      IntegrableOn (fun t : ℝ ↦ (exp (-a * t) - exp (-b * t)) / (1 - exp (-t))) (Set.Ioi 0) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith)))
        (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).le),
      lintegral_exp_sub_exp_div_one_sub_exp_of_le ha hab]
    exact ENNReal.ofReal_lt_top
  rcases le_total x y with hxy | hyx
  · exact hle hx hxy
  · exact (hle hy hyx).neg.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi

/-- **Digamma difference integral on `(0, ∞)`**: for `x > 0` and `y > 0`,
`ψ(y) - ψ(x) = ∫_{t > 0} (e^{-x t} - e^{-y t}) / (1 - e^{-t}) dt`. -/
theorem digamma_sub_digamma_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    digamma y - digamma x =
      ∫ t in Set.Ioi 0, (exp (-x * t) - exp (-y * t)) / (1 - exp (-t)) := by
  have hle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      digamma b - digamma a =
        ∫ t in Set.Ioi 0, (exp (-a * t) - exp (-b * t)) / (1 - exp (-t)) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ (exp (-a * t) - exp (-b * t)) / (1 - exp (-t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
        div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith)))
          (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).le
    have hmono : digamma a ≤ digamma b :=
      strictMonoOn_digamma_Ioi.monotoneOn ha (ha.trans_le hab) hab
    rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
      lintegral_exp_sub_exp_div_one_sub_exp_of_le ha hab,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hmono)]
  rcases le_total x y with hxy | hyx
  · exact hle hx hxy
  · have hswap := hle hy hyx
    have heq : ∫ t in Set.Ioi 0, (exp (-x * t) - exp (-y * t)) / (1 - exp (-t)) =
        -∫ t in Set.Ioi 0, (exp (-y * t) - exp (-x * t)) / (1 - exp (-t)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    linarith

private theorem frullani_nat_add_one (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t = log ((n : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero hn)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc (1 : ℝ) ((n : ℝ) + 1))
  have hinner_s (t : ℝ) (ht : 0 < t) :
      ∫ s in Ioc (1 : ℝ) ((n : ℝ) + 1), exp (-(s * t)) =
        (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t := by
    have hd : ∀ s ∈ uIcc (1 : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun s : ℝ ↦ -exp (-(s * t)) / t) (exp (-(s * t))) s := fun s _ ↦
      ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
    rw [← intervalIntegral.integral_of_le hn1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).intervalIntegrable _ _)]
    simp only [one_mul, neg_div, sub_neg_eq_add]; ring_nf
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t s ↦ ENNReal.ofReal (exp (-(s * t)))) (by fun_prop)
  have hlhs : ∫⁻ t, (∫⁻ s, ENNReal.ofReal (exp (-(s * t))) ∂ν) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-t) - exp (-((n : ℝ) + 1) * t)) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ exp_nonneg _), hinner_s t ht]
  have hrhs : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
      ENNReal.ofReal (log ((n : ℝ) + 1)) := by
    have h1 : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
        ∫⁻ s in Ioc (1 : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (s⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hs0)
          (ae_of_all _ fun _ ↦ exp_nonneg _), integral_exp_neg_mul_Ioi hs0, one_div]
    have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc (1 : ℝ) ((n : ℝ) + 1)) :=
      (ContinuousOn.integrableOn_Icc fun s hs ↦
        (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt).mono_set Ioc_subset_Icc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        inv_nonneg.mpr (zero_lt_one.trans hs.1).le),
      ← intervalIntegral.integral_of_le hn1.le,
      integral_inv_of_pos zero_lt_one (by positivity), div_one]
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))) ht.le
  rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
    ← hlhs, htonelli, hrhs, ENNReal.toReal_ofReal (log_nonneg hn1.le)]

private theorem euler_kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ (1 / (1 - exp (-t)) - 1 / t) * exp (-t) ∧
      (1 / (1 - exp (-t)) - 1 / t) * exp (-t) ≤ exp (-t) := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hle1 : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have hle2 : t * exp (-t) ≤ 1 - exp (-t) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
    rw [← exp_add, add_neg_cancel, exp_zero, add_mul, one_mul] at h; linarith
  refine ⟨mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hden hle1)) (exp_nonneg _), ?_⟩
  refine mul_le_of_le_one_left (exp_nonneg _) ?_
  rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, div_le_one (mul_pos hden ht)]
  nlinarith

private theorem integrableOn_sum_exp_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range n, exp (-(((k : ℝ) + 1) * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (∑ k ∈ Finset.range n, exp (-(((k : ℝ) + 1) * t))) = harmonic n := by
  induction n with
  | zero => simp [harmonic]
  | succ m ih =>
    have hm_int := integrableOn_exp_neg_mul_Ioi (by positivity : 0 < (m : ℝ) + 1)
    have hadd_eq : (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1), exp (-(((k : ℝ) + 1) * t))) =
        (fun t : ℝ ↦ ∑ k ∈ Finset.range m, exp (-(((k : ℝ) + 1) * t))) +
          fun t : ℝ ↦ exp (-(((m : ℝ) + 1) * t)) :=
      funext fun t ↦ Finset.sum_range_succ _ m
    refine ⟨hadd_eq ▸ ih.1.add hm_int, ?_⟩
    simp_rw [Finset.sum_range_succ]
    rw [integral_add ih.1 hm_int, ih.2, integral_exp_neg_mul_Ioi (by positivity),
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ, one_div]

/-- **Integral representation of the Euler–Mascheroni constant**:
`γ = ∫_{t > 0} (1 / (1 - e^{-t}) - 1 / t) e^{-t} dt`. -/
theorem eulerMascheroniConstant_eq_integral :
    eulerMascheroniConstant = ∫ t in Set.Ioi 0, (1 / (1 - exp (-t)) - 1 / t) * exp (-t) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (1 - exp (-(n : ℝ) * t)) * ((1 / (1 - exp (-t)) - 1 / t) * exp (-t))
  have hbound_int : Integrable (fun t : ℝ ↦ exp (-t)) μ :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hF_bound (n : ℕ) : ∀ᵐ t ∂μ, ‖F n t‖ ≤ exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    obtain ⟨h0, h1⟩ := euler_kernel_bounds ht
    have hn0 : 0 ≤ 1 - exp (-(n : ℝ) * t) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    have hn1 : 1 - exp (-(n : ℝ) * t) ≤ 1 := by linarith [exp_pos (-(n : ℝ) * t)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn0 h0)]
    exact (mul_le_of_le_one_left h0 hn1).trans h1
  have hF_lim : ∀ᵐ t ∂μ,
      Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 ((1 / (1 - exp (-t)) - 1 / t) * exp (-t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * t) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const ht
    have hexp : Tendsto (fun n : ℕ ↦ exp (-(n : ℝ) * t)) atTop (𝓝 0) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun n ↦ by dsimp; ring_nf
    simpa [F] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).mul_const
      ((1 / (1 - exp (-t)) - 1 / t) * exp (-t))
  have hdct := tendsto_integral_of_dominated_convergence (μ := μ) (bound := fun t ↦ exp (-t))
    (fun n ↦ Measurable.aestronglyMeasurable (by fun_prop)) hbound_int hF_bound hF_lim
  have hF_eval (n : ℕ) : ∫ t, F n t ∂μ = harmonic n - log ((n : ℝ) + 1) := by
    have hp1_eq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        (1 - exp (-(n : ℝ) * t)) / (1 - exp (-t)) * exp (-t) =
          ∑ k ∈ Finset.range n, exp (-(((k : ℝ) + 1) * t)) := by
      have hden : 1 - exp (-t) ≠ 0 :=
        (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
      have hgeom := geom_sum_mul_neg (exp (-t)) n
      have hpow : exp (-t) ^ n = exp (-(n : ℝ) * t) := by rw [← exp_natCast_mul]; ring_nf
      rw [div_mul_eq_mul_div, div_eq_iff hden, ← hpow, ← hgeom, mul_right_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← exp_natCast_mul, ← exp_add]; congr 1; ring
    have hp1_int : IntegrableOn
        (fun t : ℝ ↦ (1 - exp (-(n : ℝ) * t)) / (1 - exp (-t)) * exp (-t)) (Ioi 0) :=
      (integrableOn_sum_exp_Ioi n).1.congr_fun (fun t ht ↦ (hp1_eq t ht).symm) measurableSet_Ioi
    have hp1_val : ∫ t in Ioi (0 : ℝ),
        (1 - exp (-(n : ℝ) * t)) / (1 - exp (-t)) * exp (-t) = harmonic n := by
      rw [setIntegral_congr_fun measurableSet_Ioi hp1_eq, (integrableOn_sum_exp_Ioi n).2]
    have hp2_eq (t : ℝ) : (1 - exp (-(n : ℝ) * t)) / t * exp (-t) =
        (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t := by
      rw [div_mul_eq_mul_div, sub_mul, one_mul, ← exp_add]; ring_nf
    have hp2_int : IntegrableOn
        (fun t : ℝ ↦ (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t) (Ioi 0) := by
      refine (hbound_int.const_mul (n : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h0 : 0 ≤ (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t :=
        div_nonneg
          (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))) ht.le
      rw [Real.norm_eq_abs, abs_of_nonneg h0, ← hp2_eq t]
      have hnt : 1 - exp (-(n : ℝ) * t) ≤ (n : ℝ) * t := by
        linarith [add_one_le_exp (-(n : ℝ) * t)]
      calc
        (1 - exp (-(n : ℝ) * t)) / t * exp (-t)
          ≤ ((n : ℝ) * t) / t * exp (-t) := by gcongr
        _ = (n : ℝ) * exp (-t) := by field_simp [ht.ne']
    have hF_split : ∫ t, F n t ∂μ =
        (∫ t in Ioi (0 : ℝ), (1 - exp (-(n : ℝ) * t)) / (1 - exp (-t)) * exp (-t)) -
          ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-((n : ℝ) + 1) * t)) / t := by
      rw [← integral_sub hp1_int hp2_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← hp2_eq t]; dsimp [F]; ring
    rw [hF_split, hp1_val, frullani_nat_add_one]
  exact tendsto_nhds_unique (by simpa only [hF_eval] using tendsto_harmonic_sub_log_add_one) hdct

/-- Integrability of Euler's kernel `(1 / (1 - e^{-t}) - 1 / t) * e^{-t}` on `(0, ∞)`. -/
theorem integrableOn_euler_kernel_Ioi :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-t)) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  refine hexp.mono' (Measurable.aestronglyMeasurable
    (by fun_prop : Measurable fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-t))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨h0, h1⟩ := euler_kernel_bounds ht
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

/-- Integrability of Gauss's digamma integrand `e^{-t} / t - e^{-x t} / (1 - e^{-t})` on `(0, ∞)`
for `x > 0`. -/
theorem integrableOn_gauss_digamma_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-t) / t - exp (-x * t) / (1 - exp (-t))) (Set.Ioi 0) :=
  ((integrableOn_exp_sub_exp_div_one_sub_exp_Ioi zero_lt_one hx).sub
    integrableOn_euler_kernel_Ioi).congr_fun (fun _ _ ↦ by dsimp; ring_nf) measurableSet_Ioi

/-- **Gauss's digamma integral on `(0, ∞)`**: for every `x > 0`,
`ψ(x) = ∫_{t > 0} (e^{-t} / t - e^{-x t} / (1 - e^{-t})) dt`. -/
theorem digamma_eq_integral_Ioi {x : ℝ} (hx : 0 < x) :
    digamma x = ∫ t in Set.Ioi 0, (exp (-t) / t - exp (-x * t) / (1 - exp (-t))) := by
  have hdiff := digamma_sub_digamma_eq_integral zero_lt_one hx
  rw [digamma_one] at hdiff
  have hcomb : ∫ t in Set.Ioi 0, (exp (-t) / t - exp (-x * t) / (1 - exp (-t))) =
      (∫ t in Set.Ioi 0, (exp (-1 * t) - exp (-x * t)) / (1 - exp (-t))) -
        ∫ t in Set.Ioi 0, (1 / (1 - exp (-t)) - 1 / t) * exp (-t) := by
    rw [← integral_sub (integrableOn_exp_sub_exp_div_one_sub_exp_Ioi zero_lt_one hx)
      integrableOn_euler_kernel_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
  rw [hcomb, ← hdiff, ← eulerMascheroniConstant_eq_integral]; ring

end Real
