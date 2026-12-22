module

public import PaperLib.Analysis.CylinderFunction.OrderAsymptotics

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weber–Bessel and Hankel Functions of General Complex Order

This module develops the general complex-order theory of the Bessel functions of the second kind
(Weber–Bessel functions) `Complex.besselY` and the Hankel functions of the first and second kinds
`Complex.hankelH1` and `Complex.hankelH2`:

1. **Definitions and connection formulas**: `Complex.besselY`, `Complex.hankelH1`,
   `Complex.hankelH2` (totalized to `0` at `z = 0`), integer-order limit evaluation via order
   derivatives of `Complex.besselJ`, and non-integer exponential-sine formulas.
2. **Entireness in complex order `ν`**: for any fixed `z ≠ 0`, `ν ↦ besselY ν z`,
   `ν ↦ hankelH1 ν z`, and `ν ↦ hankelH2 ν z` are entire on `ℂ`, proved at integer orders via
   Riemann's removable singularity theorem.
3. **Symmetries and contiguous recurrences**: negative-order reflections
   `hankelH1 (-ν) z = exp (I * π * ν) * hankelH1 ν z`,
   `hankelH2 (-ν) z = exp (-I * π * ν) * hankelH2 ν z`, integer reflection `besselY (-k) z`, and
   three-term recurrences for all `ν : ℂ` and `z : ℂ`.
4. **Holomorphicity, derivatives, and ODE on `Complex.slitPlane`**: joint continuity of
   `Complex.besselJ`, Cauchy-integral locally uniform approximation of `Complex.besselY`,
   differentiability and analyticity on `Complex.slitPlane`, derivative recurrences (including along
   `L ↦ 2 * L` for `L > 0`), and Bessel's differential equation.
5. **Lommel's cross-product Wronskians and half-integer witnesses**: the `J_ν` cross-product
   identity `J_ν(z) J_{-(ν + 1)}(z) + J_{ν + 1}(z) J_{-ν}(z) = -2 sin(π ν) / (π z)`, Lommel's
   Wronskians `J_ν Y_{ν + 1} - J_{ν + 1} Y_ν = -2 / (π z)` and
   `J_ν H_{ν + 1}^{(1)} - J_{ν + 1} H_ν^{(1)} = -2 i / (π z)` for all `ν : ℂ` and
   `z ∈ Complex.slitPlane`, the normalized `z = 2 L` form, and half-integer closed forms.

## Main declarations

* `Complex.besselY`, `Complex.hankelH1`, `Complex.hankelH2` (with `_def`, `_zero` lemmas).
* `Complex.analyticOnNhd_besselY_order`, `Complex.differentiable_besselY_order`,
  `Complex.differentiable_hankelH1_order`, `Complex.differentiable_hankelH2_order`.
* `Complex.hankelH1_neg_order`, `Complex.hankelH2_neg_order`, `Complex.besselY_neg_int`,
  `Complex.two_mul_self_mul_besselY`, `Complex.two_mul_self_mul_hankelH1`,
  `Complex.two_mul_self_mul_hankelH2`.
* `Complex.differentiableOn_besselY`, `Complex.analyticOnNhd_besselY`,
  `Complex.hasDerivAt_besselY_div`, `Complex.hasDerivAt_besselY`,
  `Complex.differentiableOn_hankelH1`, `Complex.hasDerivAt_hankelH1_div`,
  `Complex.hasDerivAt_hankelH1`, `Complex.hasDerivAt_hankelH1_two_mul`,
  `Complex.differentiableOn_hankelH2`, `Complex.hasDerivAt_hankelH2_div`,
  `Complex.hasDerivAt_hankelH2`.
* `Complex.besselJ_mul_besselJ_neg_add_one_add`, `Complex.besselJ_mul_besselY_sub`,
  `Complex.besselJ_mul_hankelH1_sub`, `Complex.besselJ_mul_hankelH2_sub`,
  `Complex.I_mul_pi_mul_besselJ_mul_hankelH1_sub`.

## References

* Mattia Cafasso, Giulio Ruzza, *Integrable equations associated with the finite-temperature
  deformation of the discrete Bessel point process*, arXiv:2207.01421 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Metric
open scoped Nat Topology Real

namespace Complex

/-! ### Definitions and basic connection formulas -/

/-- The Weber–Bessel function `Y_ν(z)` for general complex order `ν : ℂ` and `z : ℂ`, totalized to
`0` at `z = 0`. For non-integer `ν`, `Y_ν(z) = (cos(π ν) J_ν(z) - J_{-ν}(z)) / sin(π ν)`, and at
integer orders `ν = k : ℤ` it equals the removable-singularity limit
`(1 / π) (∂_κ J_κ(z)|_{κ = k} + (-1)^k ∂_κ J_κ(z)|_{κ = -k})`. -/
@[expose] def besselY (ν z : ℂ) : ℂ :=
  if z = 0 then 0
  else if sin (Real.pi * ν) = 0 then
    (1 / (Real.pi : ℂ)) *
      (deriv (fun κ : ℂ ↦ besselJ κ z) ν +
        cos (Real.pi * ν) * deriv (fun κ : ℂ ↦ besselJ κ z) (-ν))
  else
    (cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / sin (Real.pi * ν)

/-- Unfolding formula for `Complex.besselY`. -/
theorem besselY_def (ν z : ℂ) :
    besselY ν z =
      if z = 0 then 0
      else if sin (Real.pi * ν) = 0 then
        (1 / (Real.pi : ℂ)) *
          (deriv (fun κ : ℂ ↦ besselJ κ z) ν +
            cos (Real.pi * ν) * deriv (fun κ : ℂ ↦ besselJ κ z) (-ν))
      else
        (cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / sin (Real.pi * ν) := rfl

/-- Totalized value `Complex.besselY ν 0 = 0`. -/
@[simp, grind =]
theorem besselY_zero (ν : ℂ) : besselY ν 0 = 0 := by simp [besselY_def]

/-- Characterization `sin (π * ν) = 0 ↔ ∃ k : ℤ, ν = k`. -/
theorem sin_pi_mul_eq_zero_iff (ν : ℂ) :
    sin (Real.pi * ν) = 0 ↔ ∃ k : ℤ, ν = k := by
  rw [sin_eq_zero_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ hpi ?_⟩
    rw [hk, mul_comm]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Evaluation of `Complex.besselY` when `sin (π * ν) ≠ 0` and `z ≠ 0`. -/
theorem besselY_eq_of_sin_ne_zero {ν z : ℂ} (hz : z ≠ 0) (hsin : sin (Real.pi * ν) ≠ 0) :
    besselY ν z = (cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / sin (Real.pi * ν) := by
  simp [besselY_def, hz, hsin]

/-- Evaluation of `Complex.besselY` at non-integer order `ν` and `z ≠ 0`. -/
theorem besselY_eq_of_forall_ne_int {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ k : ℤ, ν ≠ k) :
    besselY ν z = (cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / sin (Real.pi * ν) :=
  besselY_eq_of_sin_ne_zero hz fun h ↦ by
    obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff ν).mp h
    exact hν k hk

/-- Evaluation of `Complex.besselY` at integer order `k : ℤ` and `z ≠ 0`. -/
theorem besselY_intCast (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    besselY (k : ℂ) z =
      (1 / (Real.pi : ℂ)) *
        (deriv (fun κ : ℂ ↦ besselJ κ z) k +
          (-1 : ℂ) ^ k * deriv (fun κ : ℂ ↦ besselJ κ z) (-k)) := by
  have hsin : sin (Real.pi * (k : ℂ)) = 0 :=
    (sin_pi_mul_eq_zero_iff k).mpr ⟨k, rfl⟩
  have hcos : cos (Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
    rw [mul_comm, ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi]
    push_cast; rfl
  simp [besselY_def, hz, hsin, hcos]

/-- The Hankel function of the first kind `H_ν^{(1)}(z) = J_ν(z) + i Y_ν(z)`, totalized to `0`
at `z = 0`. -/
@[expose] def hankelH1 (ν z : ℂ) : ℂ :=
  if z = 0 then 0 else besselJ ν z + I * besselY ν z

/-- Unfolding formula for `Complex.hankelH1`. -/
theorem hankelH1_def (ν z : ℂ) :
    hankelH1 ν z = if z = 0 then 0 else besselJ ν z + I * besselY ν z := rfl

/-- Totalized value `Complex.hankelH1 ν 0 = 0`. -/
@[simp, grind =]
theorem hankelH1_zero (ν : ℂ) : hankelH1 ν 0 = 0 := by simp [hankelH1_def]

/-- Connection formula `H_ν^{(1)}(z) = J_ν(z) + i Y_ν(z)` for `z ≠ 0`. -/
theorem hankelH1_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 ν z = besselJ ν z + I * besselY ν z := by
  simp [hankelH1_def, hz]

/-- The Hankel function of the second kind `H_ν^{(2)}(z) = J_ν(z) - i Y_ν(z)`, totalized to `0`
at `z = 0`. -/
@[expose] def hankelH2 (ν z : ℂ) : ℂ :=
  if z = 0 then 0 else besselJ ν z - I * besselY ν z

/-- Unfolding formula for `Complex.hankelH2`. -/
theorem hankelH2_def (ν z : ℂ) :
    hankelH2 ν z = if z = 0 then 0 else besselJ ν z - I * besselY ν z := rfl

/-- Totalized value `Complex.hankelH2 ν 0 = 0`. -/
@[simp, grind =]
theorem hankelH2_zero (ν : ℂ) : hankelH2 ν 0 = 0 := by simp [hankelH2_def]

/-- Connection formula `H_ν^{(2)}(z) = J_ν(z) - i Y_ν(z)` for `z ≠ 0`. -/
theorem hankelH2_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 ν z = besselJ ν z - I * besselY ν z := by
  simp [hankelH2_def, hz]

/-- Decomposition `J_ν(z) = (H_ν^{(1)}(z) + H_ν^{(2)}(z)) / 2` for `z ≠ 0`. -/
theorem hankelH1_add_hankelH2_div_two (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (hankelH1 ν z + hankelH2 ν z) / 2 = besselJ ν z := by
  rw [hankelH1_eq ν hz, hankelH2_eq ν hz]; ring

/-- Decomposition `Y_ν(z) = (H_ν^{(1)}(z) - H_ν^{(2)}(z)) / (2 i)` for `z ≠ 0`. -/
theorem hankelH1_sub_hankelH2_div_two_mul_I (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (hankelH1 ν z - hankelH2 ν z) / (2 * I) = besselY ν z := by
  calc (hankelH1 ν z - hankelH2 ν z) / (2 * I)
      = (2 * I * besselY ν z) / (2 * I) := by
        rw [hankelH1_eq ν hz, hankelH2_eq ν hz]; ring_nf
    _ = besselY ν z := mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero I_ne_zero)

/-- Non-integer formula `H_ν^{(1)}(z) = (J_{-ν}(z) - exp(-i π ν) J_ν(z)) / (i sin(π ν))`. -/
theorem hankelH1_eq_of_sin_ne_zero {ν z : ℂ} (hz : z ≠ 0) (hsin : sin (Real.pi * ν) ≠ 0) :
    hankelH1 ν z =
      (besselJ (-ν) z - exp (-I * Real.pi * ν) * besselJ ν z) / (I * sin (Real.pi * ν)) := by
  rw [hankelH1_eq ν hz, besselY_eq_of_sin_ne_zero hz hsin]
  have hexp : exp (-I * Real.pi * ν) = cos (Real.pi * ν) - I * sin (Real.pi * ν) := by
    rw [show -I * (Real.pi : ℂ) * ν = -(Real.pi * ν) * I by ring, exp_mul_I, cos_neg, sin_neg]
    ring
  rw [hexp]
  field_simp [hsin, I_ne_zero]
  linear_combination (cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) * I_sq

/-- Non-integer formula `H_ν^{(1)}(z) = (J_{-ν}(z) - exp(-i π ν) J_ν(z)) / (i sin(π ν))`. -/
theorem hankelH1_eq_of_forall_ne_int {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ k : ℤ, ν ≠ k) :
    hankelH1 ν z =
      (besselJ (-ν) z - exp (-I * Real.pi * ν) * besselJ ν z) / (I * sin (Real.pi * ν)) :=
  hankelH1_eq_of_sin_ne_zero hz fun h ↦ by
    obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff ν).mp h
    exact hν k hk

/-- Non-integer formula `H_ν^{(2)}(z) = (exp(i π ν) J_ν(z) - J_{-ν}(z)) / (i sin(π ν))`. -/
theorem hankelH2_eq_of_sin_ne_zero {ν z : ℂ} (hz : z ≠ 0) (hsin : sin (Real.pi * ν) ≠ 0) :
    hankelH2 ν z =
      (exp (I * Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / (I * sin (Real.pi * ν)) := by
  rw [hankelH2_eq ν hz, besselY_eq_of_sin_ne_zero hz hsin]
  have hexp : exp (I * Real.pi * ν) = cos (Real.pi * ν) + I * sin (Real.pi * ν) := by
    rw [show I * (Real.pi : ℂ) * ν = Real.pi * ν * I by ring, exp_mul_I]; ring
  rw [hexp]
  field_simp [hsin, I_ne_zero]
  linear_combination -(cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z) * I_sq

/-- Non-integer formula `H_ν^{(2)}(z) = (exp(i π ν) J_ν(z) - J_{-ν}(z)) / (i sin(π ν))`. -/
theorem hankelH2_eq_of_forall_ne_int {ν z : ℂ} (hz : z ≠ 0) (hν : ∀ k : ℤ, ν ≠ k) :
    hankelH2 ν z =
      (exp (I * Real.pi * ν) * besselJ ν z - besselJ (-ν) z) / (I * sin (Real.pi * ν)) :=
  hankelH2_eq_of_sin_ne_zero hz fun h ↦ by
    obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff ν).mp h
    exact hν k hk

/-! ### Entireness in the complex order `ν : ℂ` for fixed `z ≠ 0` -/

private lemma sin_pi_mul_ne_zero_on_punctured_ball (k : ℤ) :
    ∀ ν ∈ ball (k : ℂ) (1 / 2) \ {(k : ℂ)}, sin (Real.pi * ν) ≠ 0 := by
  rintro ν ⟨hball, hne⟩ hsin
  obtain ⟨m, rfl⟩ := (sin_pi_mul_eq_zero_iff ν).mp hsin
  rw [mem_ball_iff_norm, ← Int.cast_sub, Complex.norm_intCast] at hball
  have hlt : ((|m - k| : ℤ) : ℝ) < (1 : ℝ) := by
    have : (|((m - k : ℤ) : ℝ)|) < 1 / 2 := hball
    have h1 : ((|m - k| : ℤ) : ℝ) = |((m - k : ℤ) : ℝ)| := by push_cast; rfl
    linarith
  have hm : |m - k| < 1 := by exact_mod_cast hlt
  have hmk : m = k := by
    have ⟨h1, h2⟩ := abs_lt.mp hm
    omega
  exact hne (by simp [hmk])

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.besselY ν z` is `ℂ`-analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_besselY_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ besselY ν z) univ := by
  let f : ℂ → ℂ := fun ν ↦ cos (Real.pi * ν) * besselJ ν z - besselJ (-ν) z
  let g : ℂ → ℂ := fun ν ↦ sin (Real.pi * ν)
  have hf_diff : Differentiable ℂ f := by
    refine ((differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)).mul
      (differentiable_besselJ_order hz)).sub
      ((differentiable_besselJ_order hz).comp differentiable_neg)
  have hg_diff : Differentiable ℂ g :=
    differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)
  intro ν₀ _
  by_cases hsin : sin (Real.pi * ν₀) = 0
  · obtain ⟨k, rfl⟩ := (sin_pi_mul_eq_zero_iff ν₀).mp hsin
    have hcos : cos (Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
      rw [mul_comm, ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, Real.cos_int_mul_pi]
      push_cast; rfl
    have hf0 : f k = 0 := by
      simp only [f, hcos]
      rw [besselJ_neg_int]
      ring
    have hg0 : g k = 0 := hsin
    have hf_d : HasDerivAt f
        (cos (Real.pi * k) * deriv (fun κ : ℂ ↦ besselJ κ z) k +
          deriv (fun κ : ℂ ↦ besselJ κ z) (-k)) k := by
      have hJ1 := (differentiable_besselJ_order hz k).hasDerivAt
      have hJ2 := ((differentiable_besselJ_order hz (-k)).hasDerivAt.comp (k : ℂ)
        (hasDerivAt_neg (k : ℂ)))
      have hcos_d : HasDerivAt (fun ν : ℂ ↦ cos (Real.pi * ν))
          (-sin (Real.pi * k) * Real.pi) k := by
        have hc := (hasDerivAt_cos (Real.pi * k)).comp (k : ℂ)
          ((hasDerivAt_id' (k : ℂ)).const_mul (Real.pi : ℂ))
        refine hc.congr_deriv ?_
        ring
      have hmain := (hcos_d.mul hJ1).sub hJ2
      refine hmain.congr_deriv ?_
      simp [hsin]
    have hg_d : HasDerivAt g (Real.pi * cos (Real.pi * k)) k := by
      have hs := (hasDerivAt_sin (Real.pi * k)).comp (k : ℂ)
        ((hasDerivAt_id' (k : ℂ)).const_mul (Real.pi : ℂ))
      exact hs.congr_deriv (by ring)
    have hg'_ne : (Real.pi : ℂ) * cos (Real.pi * k) ≠ 0 := by
      rw [hcos]
      exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero k (by norm_num))
    have hslope_f : Tendsto (fun ν : ℂ ↦ (ν - k)⁻¹ * f ν) (𝓝[≠] k)
        (𝓝 (cos (Real.pi * k) * deriv (fun κ : ℂ ↦ besselJ κ z) k +
          deriv (fun κ : ℂ ↦ besselJ κ z) (-k))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hf_d
      refine hf_d.congr' (eventually_nhdsWithin_of_forall fun ν _ ↦ ?_)
      simp [slope_def_field, hf0]; ring
    have hslope_g : Tendsto (fun ν : ℂ ↦ (ν - k)⁻¹ * g ν) (𝓝[≠] k)
        (𝓝 (Real.pi * cos (Real.pi * k))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hg_d
      refine hg_d.congr' (eventually_nhdsWithin_of_forall fun ν _ ↦ ?_)
      simp [slope_def_field, hg0]; ring
    have hlim_ratio : Tendsto (fun ν : ℂ ↦ f ν / g ν) (𝓝[≠] k) (𝓝 (besselY (k : ℂ) z)) := by
      have hdiv := hslope_f.div hslope_g hg'_ne
      have hval : (cos (Real.pi * k) * deriv (fun κ : ℂ ↦ besselJ κ z) k +
            deriv (fun κ : ℂ ↦ besselJ κ z) (-k)) / (Real.pi * cos (Real.pi * k)) =
          besselY (k : ℂ) z := by
        rw [besselY_intCast k hz, hcos]
        have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        have hm1 : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
        have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          norm_num
        field_simp [hpi, hm1]
        linear_combination -(deriv (fun κ : ℂ ↦ besselJ κ z) (-k)) * hsq
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ν (hν : ν ≠ k)
      have hsub : ν - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hν
      dsimp only [Pi.div_apply]
      field_simp [hsub]
    have hpunct : ball (k : ℂ) (1 / 2) \ {(k : ℂ)} ∈ 𝓝[≠] (k : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ (by norm_num))) self_mem_nhdsWithin
    have hcont : ContinuousAt (fun ν : ℂ ↦ besselY ν z) k := by
      rw [← continuousWithinAt_compl_self]
      refine hlim_ratio.congr' ?_
      filter_upwards [hpunct] with ν hν
      exact (besselY_eq_of_sin_ne_zero hz (sin_pi_mul_ne_zero_on_punctured_ball k ν hν)).symm
    have hdiff_ne : ∀ᶠ ν in 𝓝[≠] (k : ℂ), DifferentiableAt ℂ (fun ν ↦ besselY ν z) ν := by
      have hop : IsOpen (ball (k : ℂ) (1 / 2) \ {(k : ℂ)}) :=
        isOpen_ball.sdiff isClosed_singleton
      filter_upwards [hpunct] with ν hν
      have hfg : DifferentiableAt ℂ (fun w ↦ f w / g w) ν :=
        (hf_diff ν).div (hg_diff ν) (sin_pi_mul_ne_zero_on_punctured_ball k ν hν)
      refine hfg.congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hν] with w hw
      exact besselY_eq_of_sin_ne_zero hz (sin_pi_mul_ne_zero_on_punctured_ball k w hw)
    exact analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_ne hcont
  · have hopen : IsOpen {ν : ℂ | sin (Real.pi * ν) ≠ 0} :=
      isClosed_eq hg_diff.continuous continuous_const |>.isOpen_compl
    have hev : (fun ν : ℂ ↦ besselY ν z) =ᶠ[𝓝 ν₀] fun ν ↦ f ν / g ν := by
      filter_upwards [hopen.mem_nhds hsin] with ν hν
      exact besselY_eq_of_sin_ne_zero hz hν
    have hdiff_on : DifferentiableOn ℂ (fun ν ↦ f ν / g ν) {ν : ℂ | sin (Real.pi * ν) ≠ 0} :=
      fun ν hν ↦ ((hf_diff ν).div (hg_diff ν) hν).differentiableWithinAt
    exact ((hdiff_on.analyticAt (hopen.mem_nhds hsin))).congr hev.symm

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.besselY ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_besselY_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ besselY ν z) :=
  differentiableOn_univ.mp (analyticOnNhd_besselY_order hz).differentiableOn

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.hankelH1 ν z` is `ℂ`-analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_hankelH1_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ hankelH1 ν z) univ := by
  have heq : (fun ν : ℂ ↦ hankelH1 ν z) = fun ν : ℂ ↦ besselJ ν z + I * besselY ν z :=
    funext fun ν ↦ hankelH1_eq ν hz
  rw [heq]
  intro ν _
  exact ((analyticOnNhd_besselJ_order hz ν (mem_univ _)).add
    (analyticAt_const.mul (analyticOnNhd_besselY_order hz ν (mem_univ _))))

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.hankelH1 ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_hankelH1_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ hankelH1 ν z) :=
  differentiableOn_univ.mp (analyticOnNhd_hankelH1_order hz).differentiableOn

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.hankelH2 ν z` is `ℂ`-analytic on `Set.univ`. -/
@[fun_prop]
theorem analyticOnNhd_hankelH2_order {z : ℂ} (hz : z ≠ 0) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ hankelH2 ν z) univ := by
  have heq : (fun ν : ℂ ↦ hankelH2 ν z) = fun ν : ℂ ↦ besselJ ν z - I * besselY ν z :=
    funext fun ν ↦ hankelH2_eq ν hz
  rw [heq]
  intro ν _
  exact ((analyticOnNhd_besselJ_order hz ν (mem_univ _)).sub
    (analyticAt_const.mul (analyticOnNhd_besselY_order hz ν (mem_univ _))))

/-- For any fixed `z ≠ 0`, `ν ↦ Complex.hankelH2 ν z` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_hankelH2_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ hankelH2 ν z) :=
  differentiableOn_univ.mp (analyticOnNhd_hankelH2_order hz).differentiableOn

/-! ### Negative-order symmetries and three-term recurrences -/

private lemma dense_compl_range_intCast : Dense ((range (Int.cast : ℤ → ℂ))ᶜ) := by
  rw [Metric.dense_iff]
  intro ν r hr
  by_cases hν : ν ∈ range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hν
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨(k : ℂ) + (δ : ℂ), ?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hδ0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · rintro ⟨m, hm⟩
      have heq : ((m - k : ℤ) : ℂ) = (δ : ℂ) := by push_cast; linear_combination hm
      have hre : ((m - k : ℤ) : ℝ) = δ := by simpa using congrArg Complex.re heq
      have h0 : (0 : ℤ) < m - k := by
        have : ((0 : ℤ) : ℝ) < ((m - k : ℤ) : ℝ) := by simpa [hre] using hδ0
        exact_mod_cast this
      have h1 : m - k < 1 := by
        have : ((m - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hre] using hδ1
        exact_mod_cast this
      omega
  · exact ⟨ν, by simpa, hν⟩

private lemma eq_of_eq_on_sin_ne_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ ν : ℂ, sin (Real.pi * ν) ≠ 0 → f ν = g ν) : ∀ ν : ℂ, f ν = g ν :=
  fun ν ↦ congrFun (hf.ext_on dense_compl_range_intCast hg
    (fun w hw ↦ hfg w fun hsin ↦ hw
      (by obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff w).mp hsin; exact ⟨k, hk.symm⟩))) ν

/-- Negative-order reflection `H_{-ν}^{(1)}(z) = exp(i π ν) H_ν^{(1)}(z)` for all `ν : ℂ`
and `z ≠ 0`. -/
theorem hankelH1_neg_order (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 (-ν) z = exp (I * Real.pi * ν) * hankelH1 ν z := by
  refine eq_of_eq_on_sin_ne_zero
    ((differentiable_hankelH1_order hz).comp differentiable_neg).continuous
    (((continuous_const.mul continuous_id).cexp).mul (differentiable_hankelH1_order hz).continuous)
    (fun κ hsin ↦ ?_) ν
  have hsin_neg : sin (Real.pi * -κ) ≠ 0 := by
    rw [mul_neg, sin_neg]; exact neg_ne_zero.mpr hsin
  dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [hankelH1_eq_of_sin_ne_zero hz hsin_neg, hankelH1_eq_of_sin_ne_zero hz hsin, neg_neg]
  set e : ℂ := exp (I * Real.pi * κ)
  set em : ℂ := exp (-I * Real.pi * κ)
  have h1 : exp (-I * (Real.pi : ℂ) * -κ) = e := by simp only [e]; congr 1; ring
  have h2 : e * em = 1 := by
    simp only [e, em, ← exp_add, show I * (Real.pi : ℂ) * κ + -I * Real.pi * κ = 0 by ring,
      exp_zero]
  set s : ℂ := sin (Real.pi * κ)
  have hs : s ≠ 0 := hsin
  rw [h1, mul_neg, sin_neg]
  change (besselJ κ z - e * besselJ (-κ) z) / (I * -s) =
    e * ((besselJ (-κ) z - em * besselJ κ z) / (I * s))
  field_simp [hs, I_ne_zero]
  linear_combination besselJ κ z * h2

/-- Negative-order reflection `H_{-ν}^{(2)}(z) = exp(-i π ν) H_ν^{(2)}(z)` for all `ν : ℂ`
and `z ≠ 0`. -/
theorem hankelH2_neg_order (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 (-ν) z = exp (-I * Real.pi * ν) * hankelH2 ν z := by
  refine eq_of_eq_on_sin_ne_zero
    ((differentiable_hankelH2_order hz).comp differentiable_neg).continuous
    (((continuous_const.mul continuous_id).cexp).mul (differentiable_hankelH2_order hz).continuous)
    (fun κ hsin ↦ ?_) ν
  have hsin_neg : sin (Real.pi * -κ) ≠ 0 := by
    rw [mul_neg, sin_neg]; exact neg_ne_zero.mpr hsin
  dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [hankelH2_eq_of_sin_ne_zero hz hsin_neg, hankelH2_eq_of_sin_ne_zero hz hsin, neg_neg]
  set e : ℂ := exp (I * Real.pi * κ)
  set em : ℂ := exp (-I * Real.pi * κ)
  have h1 : exp (I * (Real.pi : ℂ) * -κ) = em := by simp only [em]; congr 1; ring
  have h2 : em * e = 1 := by
    simp only [e, em, ← exp_add, show -I * (Real.pi : ℂ) * κ + I * Real.pi * κ = 0 by ring,
      exp_zero]
  set s : ℂ := sin (Real.pi * κ)
  have hs : s ≠ 0 := hsin
  rw [h1, mul_neg, sin_neg]
  change (em * besselJ (-κ) z - besselJ κ z) / (I * -s) =
    em * ((e * besselJ κ z - besselJ (-κ) z) / (I * s))
  field_simp [hs, I_ne_zero]
  linear_combination -besselJ κ z * h2

/-- Integer-order reflection `Y_{-k}(z) = (-1)^k Y_k(z)` for all `k : ℤ` and `z : ℂ`. -/
theorem besselY_neg_int (k : ℤ) (z : ℂ) :
    besselY (-k : ℤ) z = (-1 : ℂ) ^ k * besselY k z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h1 := hankelH1_neg_order (k : ℂ) hz
  have hexp : exp (I * Real.pi * (k : ℂ)) = (-1 : ℂ) ^ k := by
    rw [show I * (Real.pi : ℂ) * (k : ℂ) = ((k : ℤ) * Real.pi : ℝ) * I by push_cast; ring,
      exp_ofReal_mul_I, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    push_cast; simp
  rw [hankelH1_eq _ hz, hankelH1_eq _ hz, hexp, besselJ_neg_int] at h1
  have h2 : I * besselY (-k : ℤ) z = I * ((-1 : ℂ) ^ k * besselY k z) := by
    rw [Int.cast_neg]
    linear_combination h1
  exact mul_left_cancel₀ I_ne_zero h2

/-- Three-term contiguous recurrence `2 ν Y_ν(z) = z Y_{ν - 1}(z) + z Y_{ν + 1}(z)` for all
`ν, z : ℂ`. -/
theorem two_mul_self_mul_besselY (ν z : ℂ) :
    2 * ν * besselY ν z = z * besselY (ν - 1) z + z * besselY (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine eq_of_eq_on_sin_ne_zero
    ((continuous_const.mul continuous_id).mul (differentiable_besselY_order hz).continuous)
    ((continuous_const.mul ((differentiable_besselY_order hz).comp
        (differentiable_id.sub_const 1)).continuous).add
      (continuous_const.mul ((differentiable_besselY_order hz).comp
        (differentiable_id.add_const 1)).continuous))
    (fun κ hsin ↦ ?_) ν
  have hsin_m : sin (Real.pi * (κ - 1)) = -sin (Real.pi * κ) := by
    rw [mul_sub, mul_one, sin_sub_pi]
  have hsin_p : sin (Real.pi * (κ + 1)) = -sin (Real.pi * κ) := by
    rw [mul_add, mul_one, sin_add_pi]
  have hcos_m : cos (Real.pi * (κ - 1)) = -cos (Real.pi * κ) := by
    rw [mul_sub, mul_one, cos_sub_pi]
  have hcos_p : cos (Real.pi * (κ + 1)) = -cos (Real.pi * κ) := by
    rw [mul_add, mul_one, cos_add_pi]
  have hsin_m_ne : sin (Real.pi * (κ - 1)) ≠ 0 := by rw [hsin_m]; exact neg_ne_zero.mpr hsin
  have hsin_p_ne : sin (Real.pi * (κ + 1)) ≠ 0 := by rw [hsin_p]; exact neg_ne_zero.mpr hsin
  dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, id_eq]
  rw [besselY_eq_of_sin_ne_zero hz hsin, besselY_eq_of_sin_ne_zero hz hsin_m_ne,
    besselY_eq_of_sin_ne_zero hz hsin_p_ne, hsin_m, hsin_p, hcos_m, hcos_p]
  have hJ1 := two_mul_self_mul_besselJ κ z
  have hJ2 := two_mul_self_mul_besselJ (-κ) z
  rw [show -κ - 1 = -(κ + 1) by ring, show -κ + 1 = -(κ - 1) by ring] at hJ2
  set s : ℂ := sin (Real.pi * κ)
  set c : ℂ := cos (Real.pi * κ)
  have hs : s ≠ 0 := hsin
  field_simp [hs]
  linear_combination c * hJ1 + hJ2

/-- Three-term contiguous recurrence `Y_{ν + 1}(z) + Y_{ν - 1}(z) = (2 ν / z) Y_ν(z)`
for `z ≠ 0`. -/
theorem besselY_add_one_add_sub_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselY (ν + 1) z + besselY (ν - 1) z = (2 * ν / z) * besselY ν z := by
  field_simp [hz]
  linear_combination -(two_mul_self_mul_besselY ν z)

/-- Three-term contiguous recurrence
`2 ν H_ν^{(1)}(z) = z H_{ν - 1}^{(1)}(z) + z H_{ν + 1}^{(1)}(z)`. -/
theorem two_mul_self_mul_hankelH1 (ν z : ℂ) :
    2 * ν * hankelH1 ν z = z * hankelH1 (ν - 1) z + z * hankelH1 (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [hankelH1_eq ν hz, hankelH1_eq (ν - 1) hz, hankelH1_eq (ν + 1) hz]
  linear_combination two_mul_self_mul_besselJ ν z + I * two_mul_self_mul_besselY ν z

/-- Three-term contiguous recurrence
`H_{ν + 1}^{(1)}(z) + H_{ν - 1}^{(1)}(z) = (2 ν / z) H_ν^{(1)}(z)`. -/
theorem hankelH1_add_one_add_sub_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 (ν + 1) z + hankelH1 (ν - 1) z = (2 * ν / z) * hankelH1 ν z := by
  field_simp [hz]
  linear_combination -(two_mul_self_mul_hankelH1 ν z)

/-- Three-term contiguous recurrence
`2 ν H_ν^{(2)}(z) = z H_{ν - 1}^{(2)}(z) + z H_{ν + 1}^{(2)}(z)`. -/
theorem two_mul_self_mul_hankelH2 (ν z : ℂ) :
    2 * ν * hankelH2 ν z = z * hankelH2 (ν - 1) z + z * hankelH2 (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [hankelH2_eq ν hz, hankelH2_eq (ν - 1) hz, hankelH2_eq (ν + 1) hz]
  linear_combination two_mul_self_mul_besselJ ν z - I * two_mul_self_mul_besselY ν z

/-- Three-term contiguous recurrence
`H_{ν + 1}^{(2)}(z) + H_{ν - 1}^{(2)}(z) = (2 ν / z) H_ν^{(2)}(z)`. -/
theorem hankelH2_add_one_add_sub_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 (ν + 1) z + hankelH2 (ν - 1) z = (2 * ν / z) * hankelH2 ν z := by
  field_simp [hz]
  linear_combination -(two_mul_self_mul_hankelH2 ν z)

/-! ### Holomorphicity, derivatives, and Bessel's ODE on `Complex.slitPlane` -/

private lemma continuous_regularizedHGFun_zero_singleton :
    Continuous fun p : ℂ × ℂ ↦ regularizedHGFun 0 {p.1} p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨b₀, w₀⟩
  let R : ℝ := ‖b₀‖ + ‖w₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have hmem : (b₀, w₀) ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R := by
    refine ⟨?_, ?_⟩ <;> simp only [mem_ball_zero_iff, R] <;>
      linarith [norm_nonneg b₀, norm_nonneg w₀]
  let N : ℕ := Nat.ceil R + 1
  have hre (b : ℂ) (hb : b ∈ closedBall (0 : ℂ) R) : 1 ≤ (b + N).re := by
    rw [mem_closedBall_zero_iff] at hb
    have hb_re : -R ≤ b.re := neg_le_of_abs_le ((abs_re_le_norm b).trans hb)
    have hN : R + 1 ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil R]
    simp only [add_re, natCast_re]
    linarith
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((differentiable_one_div_Gamma.comp
      (differentiable_id.add_const (N : ℂ))).continuous.continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hR_pos.le))
  let F_fin : ℂ × ℂ → ℂ := fun p ↦
    ∑ j ∈ Finset.range N, p.2 ^ j * ((j.factorial : ℂ)⁻¹ * (Gamma (p.1 + j))⁻¹)
  let F_tail : ℂ × ℂ → ℂ := fun p ↦
    ∑' m : ℕ, p.2 ^ (m + N) * (((m + N).factorial : ℂ)⁻¹ * (Gamma (p.1 + (m + N : ℕ)))⁻¹)
  have heq : (fun p : ℂ × ℂ ↦ regularizedHGFun 0 {p.1} p.2) = fun p ↦ F_fin p + F_tail p := by
    ext ⟨b, w⟩
    have hsum : HasSum (fun j : ℕ ↦ w ^ j * ((j.factorial : ℂ)⁻¹ * (Gamma (b + j))⁻¹))
        (regularizedHGFun 0 {b} w) := by
      refine (hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) w).congr_fun fun j ↦ ?_
      rw [regularizedHGFunCoeff_zero_singleton, mul_inv]
      ring
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N]
  have hfin_cont : Continuous F_fin := by
    have hstep : ∀ k : ℕ, Continuous fun p : ℂ × ℂ ↦
        ∑ j ∈ Finset.range k, p.2 ^ j * ((j.factorial : ℂ)⁻¹ * (Gamma (p.1 + j))⁻¹) := by
      intro k
      induction k with
      | zero => simp [continuous_const]
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((continuous_snd.pow k).mul (continuous_const.mul
          (differentiable_one_div_Gamma.continuous.comp (continuous_fst.add continuous_const))))
    exact hstep N
  have htail_cont : ContinuousOn F_tail (closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R) := by
    refine continuousOn_tsum (u := fun m : ℕ ↦ C * R ^ N * (R ^ m / m.factorial))
      (fun m ↦ ?_) ((Real.summable_pow_div_factorial R).mul_left (C * R ^ N)) (fun m p hp ↦ ?_)
    · exact ((continuous_snd.pow (m + N)).mul (continuous_const.mul
        (differentiable_one_div_Gamma.continuous.comp
          (continuous_fst.add continuous_const)))).continuousOn
    · obtain ⟨hb, hw⟩ := hp
      rw [mem_closedBall_zero_iff] at hw
      have hG : ‖(Gamma (p.1 + (m + N : ℕ)))⁻¹‖ ≤ C / m.factorial := by
        rw [show p.1 + (m + N : ℕ) = (p.1 + N) + m by push_cast; ring]
        exact (norm_inv_Gamma_add_natCast_le (hre p.1 hb) m).trans
          (div_le_div_of_nonneg_right (hC p.1 hb) (Nat.cast_nonneg _))
      have hfac : (m.factorial : ℝ) ≤ ((m + N).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right m N))
      have hpow : ‖p.2‖ ^ (m + N) ≤ R ^ (m + N) := pow_le_pow_left₀ (norm_nonneg _) hw _
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      calc ‖p.2‖ ^ (m + N) * (((m + N).factorial : ℝ)⁻¹ * ‖(Gamma (p.1 + (m + N : ℕ)))⁻¹‖)
          ≤ R ^ (m + N) * ((m.factorial : ℝ)⁻¹ * (C / m.factorial)) := by
            gcongr
        _ ≤ R ^ (m + N) * (1 * (C / m.factorial)) := by
            have hm1 : (m.factorial : ℝ)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr m.factorial_pos)
            gcongr
        _ = C * R ^ N * (R ^ m / m.factorial) := by rw [pow_add]; ring
  rw [heq]
  exact hfin_cont.continuousAt.add
    (htail_cont.continuousAt (mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)))

/-- Joint continuity of `(ν, z) ↦ Complex.besselJ ν z` on `ℂ × Complex.slitPlane`. -/
theorem continuousOn_besselJ_slitPlane :
    ContinuousOn (fun p : ℂ × ℂ ↦ besselJ p.1 p.2) (univ ×ˢ slitPlane) := by
  have heq : (fun p : ℂ × ℂ ↦ besselJ p.1 p.2) =
      fun p : ℂ × ℂ ↦ (p.2 / 2) ^ p.1 * regularizedHGFun 0 {p.1 + 1} (-(p.2 / 2) ^ 2) := by
    ext ⟨ν, z⟩; rw [besselJ_def]
  rw [heq]
  have hpow : ContinuousOn (fun p : ℂ × ℂ ↦ (p.2 / 2) ^ p.1) (univ ×ˢ slitPlane) := by
    refine ContinuousOn.cpow (continuous_snd.div_const 2).continuousOn continuous_fst.continuousOn
      fun ⟨_, z⟩ ⟨_, hz⟩ ↦ ?_
    rcases hz with h | h
    · exact Or.inl (by simp only [div_ofNat_re]; exact div_pos h two_pos)
    · exact Or.inr (by simp only [div_ofNat_im]; exact div_ne_zero h two_ne_zero)
  have hhg_arg : Continuous (fun p : ℂ × ℂ ↦ (p.1 + 1, -(p.2 / 2) ^ 2)) := by fun_prop
  have hhg : Continuous (fun p : ℂ × ℂ ↦ regularizedHGFun 0 {p.1 + 1} (-(p.2 / 2) ^ 2)) := by
    simpa only [Function.comp_def] using continuous_regularizedHGFun_zero_singleton.comp hhg_arg
  exact hpow.mul hhg.continuousOn

private lemma tendstoLocallyUniformlyOn_besselY (ν₀ : ℂ) :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ fun z ↦ besselY (ν₀ + ((n + 5 : ℕ) : ℂ)⁻¹) z)
      (besselY ν₀) atTop slitPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitPlane]
  intro K hK_sub hK_comp
  obtain ⟨δ, hδ_pos, hδ_sin⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ ζ ∈ sphere ν₀ δ, sin (Real.pi * ζ) ≠ 0 := by
    by_cases hsin : sin (Real.pi * ν₀) = 0
    · obtain ⟨k, rfl⟩ := (sin_pi_mul_eq_zero_iff ν₀).mp hsin
      refine ⟨1 / 4, by norm_num, fun ζ hζ ↦ sin_pi_mul_ne_zero_on_punctured_ball k ζ ⟨?_, ?_⟩⟩
      · exact mem_ball_iff_norm.mpr ((mem_sphere_iff_norm.mp hζ).trans_lt (by norm_num))
      · intro h0
        have h := mem_sphere_iff_norm.mp hζ
        rw [mem_singleton_iff.mp h0, sub_self, norm_zero] at h
        norm_num at h
    · have hopen : IsOpen {ζ : ℂ | sin (Real.pi * ζ) ≠ 0} :=
        (isClosed_eq (continuous_sin.comp (continuous_const.mul continuous_id))
          continuous_const).isOpen_compl
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hopen ν₀ hsin
      exact ⟨r / 2, half_pos hr, fun ζ hζ ↦
        hrs (mem_ball.mpr ((mem_sphere.mp hζ).trans_lt (half_lt_self hr)))⟩
  have hY_cont : ContinuousOn (fun p : ℂ × ℂ ↦ besselY p.1 p.2) (sphere ν₀ δ ×ˢ K) := by
    have heq : EqOn (fun p : ℂ × ℂ ↦ besselY p.1 p.2)
        (fun p : ℂ × ℂ ↦ (cos (Real.pi * p.1) * besselJ p.1 p.2 - besselJ (-p.1) p.2) /
          sin (Real.pi * p.1)) (sphere ν₀ δ ×ˢ K) := by
      rintro ⟨ζ, z⟩ ⟨hζ, hzK⟩
      exact besselY_eq_of_sin_ne_zero (slitPlane_ne_zero (hK_sub hzK)) (hδ_sin ζ hζ)
    refine ContinuousOn.congr ?_ heq
    have hJ1 : ContinuousOn (fun p : ℂ × ℂ ↦ besselJ p.1 p.2) (sphere ν₀ δ ×ˢ K) :=
      continuousOn_besselJ_slitPlane.mono (Set.prod_mono (subset_univ _) hK_sub)
    have hneg : Continuous (fun p : ℂ × ℂ ↦ (-p.1, p.2)) := by fun_prop
    have hJ2 : ContinuousOn (fun p : ℂ × ℂ ↦ besselJ (-p.1) p.2) (sphere ν₀ δ ×ˢ K) :=
      continuousOn_besselJ_slitPlane.comp hneg.continuousOn (fun p h ↦ ⟨trivial, hK_sub h.2⟩)
    refine (((continuous_cos.comp (continuous_const.mul continuous_fst)).continuousOn.mul hJ1).sub
      hJ2).div (continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn ?_
    rintro ⟨ζ, _⟩ ⟨hζ, _⟩
    exact hδ_sin ζ hζ
  obtain ⟨M₀, hM₀⟩ := ((isCompact_sphere ν₀ δ).prod hK_comp).exists_bound_of_continuousOn hY_cont
  let M : ℝ := max M₀ 0
  have hM : ∀ x ∈ sphere ν₀ δ ×ˢ K, ‖besselY x.1 x.2‖ ≤ M :=
    fun x hx ↦ (hM₀ x hx).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hν_tend : Tendsto (fun n : ℕ ↦ ν₀ + ((n + 5 : ℕ) : ℂ)⁻¹) atTop (𝓝 ν₀) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
    simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht)
  have hball : ∀ᶠ n : ℕ in atTop,
      dist (ν₀ + ((n + 5 : ℕ) : ℂ)⁻¹) ν₀ < min (δ / 2) (ε * δ / (2 * (M + 1))) :=
    hν_tend (ball_mem_nhds ν₀ (lt_min (half_pos hδ_pos) (by positivity)))
  filter_upwards [hball] with n hn z hzK
  have hz0 : z ≠ 0 := slitPlane_ne_zero (hK_sub hzK)
  set ν := ν₀ + ((n + 5 : ℕ) : ℂ)⁻¹
  have hν_ball : ν ∈ ball ν₀ δ :=
    mem_ball.mpr (hn.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le))
  have hν₀_ball : ν₀ ∈ ball ν₀ δ := mem_ball_self hδ_pos
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ besselY ζ z) (closedBall ν₀ δ) :=
    (differentiable_besselY_order hz0).differentiableOn
  have hc1 := hdiff.circleIntegral_sub_inv_smul hν_ball
  have hc0 := hdiff.circleIntegral_sub_inv_smul hν₀_ball
  have hi1 : CircleIntegrable (fun ζ ↦ (ζ - ν)⁻¹ • besselY ζ z) ν₀ δ := by
    refine ContinuousOn.circleIntegrable hδ_pos.le ?_
    refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
      (differentiable_besselY_order hz0).continuous.continuousOn
    intro ζ hζ hsub
    dsimp only [Pi.sub_apply, id_eq] at hsub
    have : dist ζ ν₀ = δ := mem_sphere.mp hζ
    have : dist ν ν₀ < δ := mem_ball.mp hν_ball
    rw [sub_eq_zero.mp hsub] at *
    linarith
  have hi0 : CircleIntegrable (fun ζ ↦ (ζ - ν₀)⁻¹ • besselY ζ z) ν₀ δ := by
    refine ContinuousOn.circleIntegrable hδ_pos.le ?_
    refine ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
      (differentiable_besselY_order hz0).continuous.continuousOn
    intro ζ hζ hsub
    dsimp only [Pi.sub_apply, id_eq] at hsub
    have : dist ζ ν₀ = δ := mem_sphere.mp hζ
    rw [sub_eq_zero.mp hsub, dist_self] at *
    linarith
  have hsub_eq : besselY ν z - besselY ν₀ z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∮ ζ in C(ν₀, δ), ((ζ - ν)⁻¹ - (ζ - ν₀)⁻¹) • besselY ζ z := by
    have h2pi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    rw [eq_inv_smul_iff₀ h2pi, smul_sub, ← hc1, ← hc0, ← circleIntegral.integral_sub hi1 hi0]
    congr 1; ext ζ; simp only [smul_eq_mul]; ring
  have hbound : ∀ ζ ∈ sphere ν₀ δ,
      ‖((ζ - ν)⁻¹ - (ζ - ν₀)⁻¹) • besselY ζ z‖ ≤ 2 * (M + 1) * dist ν ν₀ / δ ^ 2 := by
    intro ζ hζ
    have hζδ : ‖ζ - ν₀‖ = δ := mem_sphere_iff_norm.mp hζ
    have hνδ : ‖ν - ν₀‖ < δ / 2 := by rw [← dist_eq_norm]; exact hn.trans_le (min_le_left _ _)
    have hζν : δ / 2 ≤ ‖ζ - ν‖ := by
      have htri := norm_add_le (ζ - ν) (ν - ν₀)
      rw [show (ζ - ν) + (ν - ν₀) = ζ - ν₀ by ring, hζδ] at htri
      linarith
    have hζν_pos : 0 < ‖ζ - ν‖ := by linarith
    have hrat : ‖(ζ - ν)⁻¹ - (ζ - ν₀)⁻¹‖ = ‖ν - ν₀‖ / (‖ζ - ν‖ * ‖ζ - ν₀‖) := by
      rw [show (ζ - ν)⁻¹ - (ζ - ν₀)⁻¹ = (ν - ν₀) / ((ζ - ν) * (ζ - ν₀)) by
        field_simp [norm_pos_iff.mp hζν_pos, norm_pos_iff.mp (hδ_pos.trans_eq hζδ.symm)]; ring,
        norm_div, norm_mul]
    rw [norm_smul, hrat, hζδ]
    have hMY : ‖besselY ζ z‖ ≤ M + 1 := (hM (ζ, z) ⟨hζ, hzK⟩).trans (by linarith)
    calc ‖ν - ν₀‖ / (‖ζ - ν‖ * δ) * ‖besselY ζ z‖
        ≤ (‖ν - ν₀‖ / (δ / 2 * δ)) * (M + 1) := by gcongr
      _ = 2 * (M + 1) * dist ν ν₀ / δ ^ 2 := by rw [dist_eq_norm]; ring
  rw [dist_eq_norm, norm_sub_rev, hsub_eq]
  calc ‖(2 * Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(ν₀, δ), ((ζ - ν)⁻¹ - (ζ - ν₀)⁻¹) • besselY ζ z‖
      ≤ δ * (2 * (M + 1) * dist ν ν₀ / δ ^ 2) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ_pos.le hbound
    _ = 2 * (M + 1) / δ * dist ν ν₀ := by field_simp [hδ_pos.ne']
    _ < 2 * (M + 1) / δ * (ε * δ / (2 * (M + 1))) := by
        gcongr; exact hn.trans_le (min_le_right _ _)
    _ = ε := by field_simp [hδ_pos.ne', (by positivity : (2 * (M + 1) : ℝ) ≠ 0)]

private lemma hasDerivAt_besselY_div_of_sin_ne_zero {ν z : ℂ} (hz : z ∈ slitPlane)
    (hsin : sin (Real.pi * ν) ≠ 0) :
    HasDerivAt (besselY ν) ((besselY (ν - 1) z - besselY (ν + 1) z) / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_besselJ_div ν hz
  have h2 := hasDerivAt_besselJ_div (-ν) hz
  have hd := (((h1.const_mul (cos (Real.pi * ν))).sub h2).div_const (sin (Real.pi * ν)))
  have hev : besselY ν =ᶠ[𝓝 z]
      fun w : ℂ ↦ (cos (Real.pi * ν) * besselJ ν w - besselJ (-ν) w) / sin (Real.pi * ν) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact besselY_eq_of_sin_ne_zero (slitPlane_ne_zero hw) hsin
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hsin_m : sin (Real.pi * (ν - 1)) = -sin (Real.pi * ν) := by rw [mul_sub, mul_one, sin_sub_pi]
  have hsin_p : sin (Real.pi * (ν + 1)) = -sin (Real.pi * ν) := by rw [mul_add, mul_one, sin_add_pi]
  have hcos_m : cos (Real.pi * (ν - 1)) = -cos (Real.pi * ν) := by rw [mul_sub, mul_one, cos_sub_pi]
  have hcos_p : cos (Real.pi * (ν + 1)) = -cos (Real.pi * ν) := by rw [mul_add, mul_one, cos_add_pi]
  rw [besselY_eq_of_sin_ne_zero hz0 (by rw [hsin_m]; exact neg_ne_zero.mpr hsin),
    besselY_eq_of_sin_ne_zero hz0 (by rw [hsin_p]; exact neg_ne_zero.mpr hsin),
    hsin_m, hsin_p, hcos_m, hcos_p, show -ν - 1 = -(ν + 1) by ring,
    show -ν + 1 = -(ν - 1) by ring]
  field_simp [hsin]
  ring

private lemma eventually_sin_pi_mul_add_inv_ne_zero (ν₀ : ℂ) :
    ∀ᶠ n : ℕ in atTop, sin (Real.pi * (ν₀ + ((n + 5 : ℕ) : ℂ)⁻¹)) ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨n, hsin_n⟩ := h.exists
  obtain ⟨m, hsin_m, hnm⟩ := (h.and_eventually (eventually_gt_atTop n)).exists
  rw [not_ne_iff] at hsin_n hsin_m
  obtain ⟨kn, hkn⟩ := (sin_pi_mul_eq_zero_iff _).mp hsin_n
  obtain ⟨km, hkm⟩ := (sin_pi_mul_eq_zero_iff _).mp hsin_m
  have hdiff :
      (((km - kn : ℤ) : ℝ) : ℂ) =
        ((((m + 5 : ℕ) : ℝ)⁻¹ - ((n + 5 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    have h1 : ((km - kn : ℤ) : ℂ) = ((m + 5 : ℕ) : ℂ)⁻¹ - ((n + 5 : ℕ) : ℂ)⁻¹ := by
      rw [Int.cast_sub]
      linear_combination -(hkm - hkn)
    simpa only [ofReal_sub, ofReal_intCast, ofReal_inv, ofReal_natCast] using h1
  have hre : ((km - kn : ℤ) : ℝ) = ((m + 5 : ℕ) : ℝ)⁻¹ - ((n + 5 : ℕ) : ℝ)⁻¹ :=
    ofReal_inj.mp hdiff
  have hlt0 : ((km - kn : ℤ) : ℝ) < 0 := by
    rw [hre, sub_lt_zero]
    exact inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hnm 5)
  have hgt_neg1 : (-1 : ℝ) < ((km - kn : ℤ) : ℝ) := by
    rw [hre]
    have h1 : (0 : ℝ) < ((m + 5 : ℕ) : ℝ)⁻¹ := by positivity
    have h2 : ((n + 5 : ℕ) : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 5))
    linarith
  have hk0 : km - kn < 0 := by exact_mod_cast hlt0
  have hk1 : -1 < km - kn := by exact_mod_cast hgt_neg1
  omega

/-- For every fixed `ν : ℂ`, `Complex.besselY ν` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_besselY (ν : ℂ) : DifferentiableOn ℂ (besselY ν) slitPlane := by
  refine (tendstoLocallyUniformlyOn_besselY ν).differentiableOn ?_ isOpen_slitPlane
  filter_upwards [eventually_sin_pi_mul_add_inv_ne_zero ν] with n hn z hz
  exact (hasDerivAt_besselY_div_of_sin_ne_zero hz hn).differentiableAt.differentiableWithinAt

/-- For every fixed `ν : ℂ`, `Complex.besselY ν` is `ℂ`-analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_besselY (ν : ℂ) : AnalyticOnNhd ℂ (besselY ν) slitPlane :=
  (differentiableOn_besselY ν).analyticOnNhd isOpen_slitPlane

/-- Symmetric derivative `Y_ν'(z) = (Y_{ν - 1}(z) - Y_{ν + 1}(z)) / 2` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselY_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) ((besselY (ν - 1) z - besselY (ν + 1) z) / 2) z := by
  refine ((analyticOnNhd_besselY ν z hz).differentiableAt.hasDerivAt).congr_deriv ?_
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hderiv_lim :
      Tendsto (fun n : ℕ ↦ deriv (besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹)) z) atTop
        (𝓝 (deriv (besselY ν) z)) :=
    ((tendstoLocallyUniformlyOn_besselY ν).deriv
      ((eventually_sin_pi_mul_add_inv_ne_zero ν).mono fun n hn w hw ↦
        (hasDerivAt_besselY_div_of_sin_ne_zero hw hn).differentiableAt.differentiableWithinAt)
      isOpen_slitPlane).tendsto_at hz
  have hν_tend : Tendsto (fun n : ℕ ↦ ν + ((n + 5 : ℕ) : ℂ)⁻¹) atTop (𝓝 ν) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n + 5 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
    simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht)
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ (besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹ - 1) z -
          besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹ + 1) z) / 2) atTop
        (𝓝 ((besselY (ν - 1) z - besselY (ν + 1) z) / 2)) := by
    have hcont := (differentiable_besselY_order hz0).continuous
    exact (((hcont.continuousAt.tendsto.comp (hν_tend.sub_const 1)).sub
      (hcont.continuousAt.tendsto.comp (hν_tend.add_const 1))).div_const 2)
  have hev : ∀ᶠ n : ℕ in atTop, deriv (besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹)) z =
      (besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹ - 1) z -
        besselY (ν + ((n + 5 : ℕ) : ℂ)⁻¹ + 1) z) / 2 := by
    filter_upwards [eventually_sin_pi_mul_add_inv_ne_zero ν] with n hn
    exact (hasDerivAt_besselY_div_of_sin_ne_zero hz hn).deriv
  exact tendsto_nhds_unique hderiv_lim (hrhs_lim.congr' (hev.mono fun _ h ↦ h.symm))

/-- Order-raising derivative `Y_ν'(z) = (ν / z) Y_ν(z) - Y_{ν + 1}(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselY (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (ν / z * besselY ν z - besselY (ν + 1) z) z := by
  refine (hasDerivAt_besselY_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination -(two_mul_self_mul_besselY ν z)

/-- Order-lowering derivative `Y_ν'(z) = Y_{ν - 1}(z) - (ν / z) Y_ν(z)` on `Complex.slitPlane`. -/
theorem hasDerivAt_besselY_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselY ν) (besselY (ν - 1) z - ν / z * besselY ν z) z := by
  refine (hasDerivAt_besselY_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination two_mul_self_mul_besselY ν z

/-- Formula `deriv (Complex.besselY ν) z = (Y_{ν - 1}(z) - Y_{ν + 1}(z)) / 2` on `slitPlane`. -/
theorem deriv_besselY_eq_sub_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselY ν) z = (besselY (ν - 1) z - besselY (ν + 1) z) / 2 :=
  (hasDerivAt_besselY_div ν hz).deriv

/-- For every fixed `ν : ℂ`, `Complex.hankelH1 ν` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_hankelH1 (ν : ℂ) : DifferentiableOn ℂ (hankelH1 ν) slitPlane := by
  refine DifferentiableOn.congr ?_ (fun z hz ↦ hankelH1_eq ν (slitPlane_ne_zero hz))
  exact (analyticOnNhd_besselJ ν).differentiableOn.add
    (differentiableOn_const I |>.mul (differentiableOn_besselY ν))

/-- For every fixed `ν : ℂ`, `Complex.hankelH1 ν` is `ℂ`-analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_hankelH1 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH1 ν) slitPlane :=
  (differentiableOn_hankelH1 ν).analyticOnNhd isOpen_slitPlane

/-- Symmetric derivative `H_ν^{(1)}'(z) = (H_{ν - 1}^{(1)}(z) - H_{ν + 1}^{(1)}(z)) / 2`
on `Complex.slitPlane`. -/
theorem hasDerivAt_hankelH1_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) ((hankelH1 (ν - 1) z - hankelH1 (ν + 1) z) / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hev : hankelH1 ν =ᶠ[𝓝 z] fun w ↦ besselJ ν w + I * besselY ν w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact hankelH1_eq ν (slitPlane_ne_zero hw)
  refine (((hasDerivAt_besselJ_div ν hz).add
    ((hasDerivAt_besselY_div ν hz).const_mul I)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hankelH1_eq (ν - 1) hz0, hankelH1_eq (ν + 1) hz0]
  ring

/-- Order-raising derivative `H_ν^{(1)}'(z) = (ν / z) H_ν^{(1)}(z) - H_{ν + 1}^{(1)}(z)`
on `Complex.slitPlane`. -/
theorem hasDerivAt_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (ν / z * hankelH1 ν z - hankelH1 (ν + 1) z) z := by
  refine (hasDerivAt_hankelH1_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination -(two_mul_self_mul_hankelH1 ν z)

/-- Order-lowering derivative `H_ν^{(1)}'(z) = H_{ν - 1}^{(1)}(z) - (ν / z) H_ν^{(1)}(z)`
on `Complex.slitPlane`. -/
theorem hasDerivAt_hankelH1_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (hankelH1 (ν - 1) z - ν / z * hankelH1 ν z) z := by
  refine (hasDerivAt_hankelH1_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination two_mul_self_mul_hankelH1 ν z

/-- Real-scaling derivative `(d / dL) H_ν^{(1)}(2 L) = H_{ν - 1}^{(1)}(2 L) - H_{ν + 1}^{(1)}(2 L)`
for `0 < L`. -/
theorem hasDerivAt_hankelH1_two_mul (ν : ℂ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun t : ℝ ↦ hankelH1 ν ((2 * t : ℝ) : ℂ))
      (hankelH1 (ν - 1) ((2 * L : ℝ) : ℂ) - hankelH1 (ν + 1) ((2 * L : ℝ) : ℂ)) L := by
  have h2L : ((2 * L : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (mul_pos two_pos hL)
  have hline : HasDerivAt (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ)) (2 : ℂ) L := by
    have h1 := ((hasDerivAt_id' L).const_mul (2 : ℝ)).ofReal_comp
    simpa using h1
  refine ((hasDerivAt_hankelH1_div ν h2L).comp L hline).congr_deriv ?_
  ring

/-- For every fixed `ν : ℂ`, `Complex.hankelH2 ν` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_hankelH2 (ν : ℂ) : DifferentiableOn ℂ (hankelH2 ν) slitPlane := by
  refine DifferentiableOn.congr ?_ (fun z hz ↦ hankelH2_eq ν (slitPlane_ne_zero hz))
  exact (analyticOnNhd_besselJ ν).differentiableOn.sub
    (differentiableOn_const I |>.mul (differentiableOn_besselY ν))

/-- For every fixed `ν : ℂ`, `Complex.hankelH2 ν` is `ℂ`-analytic on `Complex.slitPlane`. -/
theorem analyticOnNhd_hankelH2 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH2 ν) slitPlane :=
  (differentiableOn_hankelH2 ν).analyticOnNhd isOpen_slitPlane

/-- Symmetric derivative `H_ν^{(2)}'(z) = (H_{ν - 1}^{(2)}(z) - H_{ν + 1}^{(2)}(z)) / 2`
on `Complex.slitPlane`. -/
theorem hasDerivAt_hankelH2_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) ((hankelH2 (ν - 1) z - hankelH2 (ν + 1) z) / 2) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hev : hankelH2 ν =ᶠ[𝓝 z] fun w ↦ besselJ ν w - I * besselY ν w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact hankelH2_eq ν (slitPlane_ne_zero hw)
  refine (((hasDerivAt_besselJ_div ν hz).sub
    ((hasDerivAt_besselY_div ν hz).const_mul I)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hankelH2_eq (ν - 1) hz0, hankelH2_eq (ν + 1) hz0]
  ring

/-- Order-raising derivative `H_ν^{(2)}'(z) = (ν / z) H_ν^{(2)}(z) - H_{ν + 1}^{(2)}(z)`
on `Complex.slitPlane`. -/
theorem hasDerivAt_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (ν / z * hankelH2 ν z - hankelH2 (ν + 1) z) z := by
  refine (hasDerivAt_hankelH2_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination -(two_mul_self_mul_hankelH2 ν z)

/-- **Bessel's differential equation** for `Complex.besselY ν` on `Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_besselY_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselY ν)) z + z * deriv (besselY ν) z +
      (z ^ 2 - ν ^ 2) * besselY ν z = 0 := by
  have hev : deriv (besselY ν) =ᶠ[𝓝 z] fun w ↦ (besselY (ν - 1) w - besselY (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using deriv_besselY_eq_sub_div ν hw
  have hd2 := (((hasDerivAt_besselY_div (ν - 1) hz).sub
    (hasDerivAt_besselY_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselY ν z
  have hm := two_mul_self_mul_besselY (ν - 1) z
  have hp := two_mul_self_mul_besselY (ν + 1) z
  rw [hd2.deriv, deriv_besselY_eq_sub_div ν hz]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - ν / 2 * h0

/-- **Bessel's differential equation** for `Complex.hankelH1 ν` on `Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_hankelH1_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (hankelH1 ν)) z + z * deriv (hankelH1 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH1 ν z = 0 := by
  have hev : deriv (hankelH1 ν) =ᶠ[𝓝 z] fun w ↦ (hankelH1 (ν - 1) w - hankelH1 (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using
      (hasDerivAt_hankelH1_div ν hw).deriv
  have hd2 := (((hasDerivAt_hankelH1_div (ν - 1) hz).sub
    (hasDerivAt_hankelH1_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_hankelH1 ν z
  have hm := two_mul_self_mul_hankelH1 (ν - 1) z
  have hp := two_mul_self_mul_hankelH1 (ν + 1) z
  rw [hd2.deriv, (hasDerivAt_hankelH1_div ν hz).deriv]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - ν / 2 * h0

/-- **Bessel's differential equation** for `Complex.hankelH2 ν` on `Complex.slitPlane`. -/
theorem sq_mul_deriv_deriv_hankelH2_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (hankelH2 ν)) z + z * deriv (hankelH2 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH2 ν z = 0 := by
  have hev : deriv (hankelH2 ν) =ᶠ[𝓝 z] fun w ↦ (hankelH2 (ν - 1) w - hankelH2 (ν + 1) w) / 2 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw using
      (hasDerivAt_hankelH2_div ν hw).deriv
  have hd2 := (((hasDerivAt_hankelH2_div (ν - 1) hz).sub
    (hasDerivAt_hankelH2_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_hankelH2 ν z
  have hm := two_mul_self_mul_hankelH2 (ν - 1) z
  have hp := two_mul_self_mul_hankelH2 (ν + 1) z
  rw [hd2.deriv, (hasDerivAt_hankelH2_div ν hz).deriv]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢
  rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - ν / 2 * h0

/-! ### Lommel's cross-product Wronskians -/

private lemma hasDerivAt_besselJ_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z := by
  refine (hasDerivAt_besselJ_div ν hz).congr_deriv ?_
  field_simp [slitPlane_ne_zero hz]
  linear_combination two_mul_self_mul_besselJ ν z

/-- **Lommel's `J_ν` cross-product identity**:
`J_ν(z) J_{-(ν + 1)}(z) + J_{ν + 1}(z) J_{-ν}(z) = -2 sin(π ν) / (π z)` for all `ν : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem besselJ_mul_besselJ_neg_add_one_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * besselJ (-(ν + 1)) z + besselJ (ν + 1) z * besselJ (-ν) z =
      -2 * sin (Real.pi * ν) / (Real.pi * z) := by
  have hconst_of_sin_ne : ∀ κ : ℂ, sin (Real.pi * κ) ≠ 0 →
      ∀ w ∈ slitPlane,
        besselJ κ w * besselJ (-(κ + 1)) w + besselJ (κ + 1) w * besselJ (-κ) w =
          -2 * sin (Real.pi * κ) / (Real.pi * w) := by
    intro κ hsin w hw
    let F : ℂ → ℂ := fun u ↦
      u * (besselJ κ u * besselJ (-(κ + 1)) u + besselJ (κ + 1) u * besselJ (-κ) u)
    have hF_deriv : ∀ u ∈ slitPlane, HasDerivAt F 0 u := by
      intro u hu
      have hu0 : u ≠ 0 := slitPlane_ne_zero hu
      have hd1 := hasDerivAt_besselJ κ hu
      have hd2 := hasDerivAt_besselJ (-(κ + 1)) hu
      have hd3 := hasDerivAt_besselJ_sub (κ + 1) hu
      have hd4 := hasDerivAt_besselJ_sub (-κ) hu
      have hprod := (hasDerivAt_id' u).mul ((hd1.mul hd2).add (hd3.mul hd4))
      refine hprod.congr_deriv ?_
      dsimp only [Pi.mul_apply, Pi.add_apply, id_eq]
      rw [show -(κ + 1) + 1 = -κ by ring, show κ + 1 - 1 = κ by ring,
        show -κ - 1 = -(κ + 1) by ring]
      field_simp [hu0]
      ring
    have hF_diff : DifferentiableOn ℂ F slitPlane :=
      fun u hu ↦ (hF_deriv u hu).differentiableAt.differentiableWithinAt
    have hF_zero : ∀ u ∈ slitPlane, deriv F u = 0 :=
      fun u hu ↦ (hF_deriv u hu).deriv
    obtain ⟨C, hC⟩ := isOpen_slitPlane.exists_is_const_of_deriv_eq_zero
      (starConvex_one_slitPlane.isPathConnected
        (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
      hF_diff hF_zero
    have hF_lim : Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (-2 * sin (Real.pi * κ) / Real.pi)) := by
      have hlim_hg (b : ℂ) : Tendsto (fun x : ℝ ↦ regularizedHGFun 0 {b} (-((x : ℂ) / 2) ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (Gamma b)⁻¹) := by
        have h0 : regularizedHGFun 0 {b} 0 = (Gamma b)⁻¹ := by
          have hs := hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) 0
          have hs0 : HasSum (fun j : ℕ ↦ regularizedHGFunCoeff 0 {b} j * (0 : ℂ) ^ j)
              (regularizedHGFunCoeff 0 {b} 0) := by
            convert hasSum_ite_eq 0 (regularizedHGFunCoeff 0 {b} 0) using 1
            ext j; rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; simp [hj.ne']]
          rw [hs.unique hs0, regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero,
            Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
        rw [← h0]
        have hq : Tendsto (fun x : ℝ ↦ -((x : ℂ) / 2) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          have hc : Continuous fun x : ℝ ↦ -((x : ℂ) / 2) ^ 2 := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (analyticAt_regularizedHGFun_zero 0).continuousAt.tendsto.comp hq
      have hlim1 : Tendsto (fun x : ℝ ↦ (x : ℂ) * besselJ κ x * besselJ (-(κ + 1)) x)
          (𝓝[>] (0 : ℝ)) (𝓝 (2 * (Gamma (κ + 1))⁻¹ * (Gamma (-κ))⁻¹)) := by
        have ht := ((tendsto_const_nhds (x := (2 : ℂ))).mul (hlim_hg (κ + 1))).mul (hlim_hg (-κ))
        refine ht.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
        have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
        dsimp only
        simp_rw [besselJ_def]
        rw [show -(κ + 1) + 1 = -κ by ring]
        have hcp : (2 / (x : ℂ)) = ((x : ℂ) / 2) ^ κ * ((x : ℂ) / 2) ^ (-(κ + 1)) := by
          rw [← cpow_add _ _ hx2, show κ + -(κ + 1) = -1 by ring, cpow_neg_one, inv_div]
        calc 2 * regularizedHGFun 0 {κ + 1} (-((x : ℂ) / 2) ^ 2) *
              regularizedHGFun 0 {-κ} (-((x : ℂ) / 2) ^ 2)
            = (x : ℂ) * (2 / (x : ℂ)) * regularizedHGFun 0 {κ + 1} (-((x : ℂ) / 2) ^ 2) *
                regularizedHGFun 0 {-κ} (-((x : ℂ) / 2) ^ 2) := by
              rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hx.ne')]
          _ = (x : ℂ) * (((x : ℂ) / 2) ^ κ * regularizedHGFun 0 {κ + 1} (-((x : ℂ) / 2) ^ 2)) *
                (((x : ℂ) / 2) ^ (-(κ + 1)) * regularizedHGFun 0 {-κ} (-((x : ℂ) / 2) ^ 2)) := by
              nth_rw 1 [hcp]; ring
      have hlim2 : Tendsto (fun x : ℝ ↦ (x : ℂ) * besselJ (κ + 1) x * besselJ (-κ) x)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hq : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ 2 / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          have hc : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 / 2 := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have ht := (hq.mul (hlim_hg (κ + 2))).mul (hlim_hg (1 - κ))
        rw [zero_mul, zero_mul] at ht
        refine ht.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
        have hx2 : (x : ℂ) / 2 ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero
        dsimp only
        simp_rw [besselJ_def]
        rw [show κ + 1 + 1 = κ + 2 by ring, show -κ + 1 = 1 - κ by ring]
        have hcp : (x : ℂ) / 2 = ((x : ℂ) / 2) ^ (κ + 1) * ((x : ℂ) / 2) ^ (-κ) := by
          rw [← cpow_add _ _ hx2, show κ + 1 + -κ = 1 by ring, cpow_one]
        calc (x : ℂ) ^ 2 / 2 * regularizedHGFun 0 {κ + 2} (-((x : ℂ) / 2) ^ 2) *
              regularizedHGFun 0 {1 - κ} (-((x : ℂ) / 2) ^ 2)
            = (x : ℂ) * ((x : ℂ) / 2) * regularizedHGFun 0 {κ + 2} (-((x : ℂ) / 2) ^ 2) *
                regularizedHGFun 0 {1 - κ} (-((x : ℂ) / 2) ^ 2) := by ring
          _ = (x : ℂ) * (((x : ℂ) / 2) ^ (κ + 1) *
                regularizedHGFun 0 {κ + 2} (-((x : ℂ) / 2) ^ 2)) *
                (((x : ℂ) / 2) ^ (-κ) * regularizedHGFun 0 {1 - κ} (-((x : ℂ) / 2) ^ 2)) := by
              nth_rw 1 [hcp]; ring
      have href : 2 * (Gamma (κ + 1))⁻¹ * (Gamma (-κ))⁻¹ = -2 * sin (Real.pi * κ) / Real.pi := by
        have hκ0 : κ ≠ 0 := fun h ↦ hsin (by simp [h])
        have hG1 : Gamma (κ + 1) = κ * Gamma κ := Gamma_add_one κ hκ0
        have hG2 : Gamma (1 - κ) = -κ * Gamma (-κ) := by
          simpa [sub_eq_add_neg, add_comm] using Gamma_add_one (-κ) (neg_ne_zero.mpr hκ0)
        have hE : Gamma κ * Gamma (1 - κ) = Real.pi / sin (Real.pi * κ) := by
          simpa [mul_comm] using Gamma_mul_Gamma_one_sub κ
        have hGne1 : Gamma κ ≠ 0 := fun h ↦ by
          have : (Real.pi : ℂ) / sin (Real.pi * κ) = 0 := by rw [← hE, h, zero_mul]
          exact (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hsin) this
        have hGne2 : Gamma (1 - κ) ≠ 0 := fun h ↦ by
          have : (Real.pi : ℂ) / sin (Real.pi * κ) = 0 := by rw [← hE, h, mul_zero]
          exact (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hsin) this
        rw [hG1]
        have hprod : (κ * Gamma κ) * Gamma (-κ) = -(Gamma κ * Gamma (1 - κ)) := by
          rw [hG2]
          field_simp [hκ0]
        rw [mul_assoc (2 : ℂ), ← mul_inv, hprod, hE]
        field_simp [hsin, ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [← href, ← add_zero (2 * (Gamma (κ + 1))⁻¹ * (Gamma (-κ))⁻¹)]
      exact (hlim1.add hlim2).congr fun x ↦ by dsimp [F]; ring
    have hF_const : Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 C) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
        (hC (x : ℂ) (ofReal_mem_slitPlane.mpr hx)).symm)
    have hC_eq : C = -2 * sin (Real.pi * κ) / Real.pi := tendsto_nhds_unique hF_const hF_lim
    have hFw : w * (besselJ κ w * besselJ (-(κ + 1)) w + besselJ (κ + 1) w * besselJ (-κ) w) =
        -2 * sin (Real.pi * κ) / Real.pi := by
      simpa [F, hC_eq] using hC w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    field_simp [hw0, ofReal_ne_zero.mpr Real.pi_ne_zero] at hFw ⊢
    linear_combination hFw
  refine eq_of_eq_on_sin_ne_zero ?_ ?_ (fun κ hsin ↦ hconst_of_sin_ne κ hsin z hz) ν
  · have hJ := (differentiable_besselJ_order (slitPlane_ne_zero hz)).continuous
    exact (hJ.mul (hJ.comp (continuous_neg.comp (continuous_id.add continuous_const)))).add
      ((hJ.comp (continuous_id.add continuous_const)).mul (hJ.comp continuous_neg))
  · exact (continuous_const.mul (continuous_sin.comp
      (continuous_const.mul continuous_id))).div_const _

/-- **Lommel's Wronskian** for `(J_ν, Y_ν)`:
`J_ν(z) Y_{ν + 1}(z) - J_{ν + 1}(z) Y_ν(z) = -2 / (π z)` for all `ν : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem besselJ_mul_besselY_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * besselY (ν + 1) z - besselJ (ν + 1) z * besselY ν z =
      -2 / (Real.pi * z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine eq_of_eq_on_sin_ne_zero
    (f := fun κ : ℂ ↦ besselJ κ z * besselY (κ + 1) z - besselJ (κ + 1) z * besselY κ z)
    (g := fun _ : ℂ ↦ -2 / (Real.pi * z)) ?_ continuous_const (fun κ hsin ↦ ?_) ν
  · have hJ := (differentiable_besselJ_order hz0).continuous
    have hY := (differentiable_besselY_order hz0).continuous
    exact (hJ.mul (hY.comp (continuous_id.add continuous_const))).sub
      ((hJ.comp (continuous_id.add continuous_const)).mul hY)
  · have hsin_p : sin (Real.pi * (κ + 1)) = -sin (Real.pi * κ) := by
      rw [mul_add, mul_one, sin_add_pi]
    have hcos_p : cos (Real.pi * (κ + 1)) = -cos (Real.pi * κ) := by
      rw [mul_add, mul_one, cos_add_pi]
    rw [besselY_eq_of_sin_ne_zero hz0 hsin,
      besselY_eq_of_sin_ne_zero hz0 (by rw [hsin_p]; exact neg_ne_zero.mpr hsin),
      hsin_p, hcos_p]
    have hLom' : (Real.pi * z) *
        (besselJ κ z * besselJ (-(κ + 1)) z + besselJ (κ + 1) z * besselJ (-κ) z) =
        -2 * sin (Real.pi * κ) := by
      rw [besselJ_mul_besselJ_neg_add_one_add κ hz]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, hz0]
    set s : ℂ := sin (Real.pi * κ)
    set c : ℂ := cos (Real.pi * κ)
    have hs : s ≠ 0 := hsin
    field_simp [hs, ofReal_ne_zero.mpr Real.pi_ne_zero, hz0]
    linear_combination hLom'

/-- **Lommel's Wronskian** for `(J_ν, H_ν^{(1)})`:
`J_ν(z) H_{ν + 1}^{(1)}(z) - J_{ν + 1}(z) H_ν^{(1)}(z) = -2 i / (π z)` for all `ν : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem besselJ_mul_hankelH1_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * hankelH1 (ν + 1) z - besselJ (ν + 1) z * hankelH1 ν z =
      -2 * I / (Real.pi * z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [hankelH1_eq (ν + 1) hz0, hankelH1_eq ν hz0]
  linear_combination I * besselJ_mul_besselY_sub ν hz

/-- Equivalent form `J_ν(z) H_{ν + 1}^{(1)}(z) - J_{ν + 1}(z) H_ν^{(1)}(z) = 2 / (π i z)`
on `Complex.slitPlane`. -/
theorem besselJ_mul_hankelH1_sub_eq_two_div (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * hankelH1 (ν + 1) z - besselJ (ν + 1) z * hankelH1 ν z =
      2 / (Real.pi * I * z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [besselJ_mul_hankelH1_sub ν hz, div_eq_div_iff (mul_ne_zero hpi hz0)
    (mul_ne_zero (mul_ne_zero hpi I_ne_zero) hz0)]
  linear_combination -2 * (Real.pi : ℂ) * z * I_sq

/-- Normalized Lommel Wronskian at `z = 2 L` (`L > 0`):
`i π L (J_ν(2 L) H_{ν + 1}^{(1)}(2 L) - J_{ν + 1}(2 L) H_ν^{(1)}(2 L)) = 1`. -/
theorem I_mul_pi_mul_besselJ_mul_hankelH1_sub (ν : ℂ) {L : ℝ} (hL : 0 < L) :
    I * Real.pi * L *
        (besselJ ν ((2 * L : ℝ) : ℂ) * hankelH1 (ν + 1) ((2 * L : ℝ) : ℂ) -
          besselJ (ν + 1) ((2 * L : ℝ) : ℂ) * hankelH1 ν ((2 * L : ℝ) : ℂ)) = 1 := by
  have h2L : ((2 * L : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr (mul_pos two_pos hL)
  rw [besselJ_mul_hankelH1_sub ν h2L]
  push_cast
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, ofReal_ne_zero.mpr hL.ne']
  linear_combination -I_sq

/-- **Lommel's Wronskian** for `(J_ν, H_ν^{(2)})`:
`J_ν(z) H_{ν + 1}^{(2)}(z) - J_{ν + 1}(z) H_ν^{(2)}(z) = 2 i / (π z)` for all `ν : ℂ` and
`z ∈ Complex.slitPlane`. -/
theorem besselJ_mul_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * hankelH2 (ν + 1) z - besselJ (ν + 1) z * hankelH2 ν z =
      2 * I / (Real.pi * z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [hankelH2_eq (ν + 1) hz0, hankelH2_eq ν hz0]
  linear_combination -I * besselJ_mul_besselY_sub ν hz

/-! ### Half-integer non-vacuity witnesses -/

/-- Half-integer identity `Y_{1/2}(z) = -J_{-1/2}(z)` for `z ≠ 0`. -/
theorem besselY_one_half {z : ℂ} (hz : z ≠ 0) :
    besselY (1 / 2 : ℂ) z = -besselJ (-1 / 2 : ℂ) z := by
  have hsin : sin (Real.pi * (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin, Real.sin_pi_div_two]; simp
  have hcos : cos (Real.pi * (1 / 2 : ℂ)) = 0 := by
    rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cos, Real.cos_pi_div_two]; simp
  rw [besselY_eq_of_sin_ne_zero hz (by rw [hsin]; exact one_ne_zero), hsin, hcos]
  ring_nf

/-- Half-integer identity `Y_{-1/2}(z) = J_{1/2}(z)` for `z ≠ 0`. -/
theorem besselY_neg_one_half {z : ℂ} (hz : z ≠ 0) :
    besselY (-1 / 2 : ℂ) z = besselJ (1 / 2 : ℂ) z := by
  have hsin : sin (Real.pi * (-1 / 2 : ℂ)) = -1 := by
    rw [show (Real.pi : ℂ) * (-1 / 2 : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      sin_neg, ← ofReal_sin, Real.sin_pi_div_two]; simp
  have hcos : cos (Real.pi * (-1 / 2 : ℂ)) = 0 := by
    rw [show (Real.pi : ℂ) * (-1 / 2 : ℂ) = -((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      cos_neg, ← ofReal_cos, Real.cos_pi_div_two]; simp
  rw [besselY_eq_of_sin_ne_zero hz (by rw [hsin]; norm_num), hsin, hcos]
  ring_nf

/-- Spherical closed form `H_{1/2}^{(1)}(x) = √(2 / (π x)) (sin x - i cos x)` for `0 < x`. -/
theorem hankelH1_one_half {x : ℝ} (hx : 0 < x) :
    hankelH1 (1 / 2 : ℂ) (x : ℂ) =
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * (Real.sin x - I * Real.cos x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [hankelH1_eq _ hx0, besselY_one_half hx0]
  have h1 : besselJ (1 / 2 : ℂ) (x : ℂ) = (Real.besselJ (1 / 2) x : ℂ) := by
    simpa using (Real.ofReal_besselJ_of_pos (1 / 2 : ℝ) hx).symm
  have h2 : besselJ (-1 / 2 : ℂ) (x : ℂ) = (Real.besselJ (-1 / 2) x : ℂ) := by
    simpa using (Real.ofReal_besselJ_of_pos (-1 / 2 : ℝ) hx).symm
  rw [h1, h2, Real.besselJ_one_half hx, Real.besselJ_neg_one_half hx]
  push_cast; ring

/-- Spherical closed form `H_{1/2}^{(2)}(x) = √(2 / (π x)) (sin x + i cos x)` for `0 < x`. -/
theorem hankelH2_one_half {x : ℝ} (hx : 0 < x) :
    hankelH2 (1 / 2 : ℂ) (x : ℂ) =
      (Real.sqrt (2 / (Real.pi * x)) : ℂ) * (Real.sin x + I * Real.cos x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [hankelH2_eq _ hx0, besselY_one_half hx0]
  have h1 : besselJ (1 / 2 : ℂ) (x : ℂ) = (Real.besselJ (1 / 2) x : ℂ) := by
    simpa using (Real.ofReal_besselJ_of_pos (1 / 2 : ℝ) hx).symm
  have h2 : besselJ (-1 / 2 : ℂ) (x : ℂ) = (Real.besselJ (-1 / 2) x : ℂ) := by
    simpa using (Real.ofReal_besselJ_of_pos (-1 / 2 : ℝ) hx).symm
  rw [h1, h2, Real.besselJ_one_half hx, Real.besselJ_neg_one_half hx]
  push_cast; ring

end Complex
