/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import PaperLib.Analysis.Complex.PositiveRealPart
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Planar Subdisk Area Integrals and Half-Plane Carathéodory Bounds

This module develops two foundational analytic tools on the open unit disk `Metric.ball (0 : ℂ) 1`
used in improved and half-plane Bohr / Bohr–Rogosinski theory:

1. **Planar subdisk Dirichlet/area integral $S_\rho(h)$ (`Complex.subdiskAreaIntegral`)**:
   the planar Lebesgue integral $S_\rho(h) = \int_{B(0, \rho)} \|h'(z)\|^2\,\mathrm{d}A(z)$,
   its scaling, ball-congruence, and derivative-domination monotonicity properties, the exact
   area series identity
   $$\frac{S_\rho(h)}{\pi} = \sum_{n=0}^{\infty} (n + 1) \|a_{n+1}(h)\|^2 \rho^{2(n+1)}
     = \sum_{n=0}^{\infty} n \|a_n(h)\|^2 \rho^{2n} \qquad (0 \le \rho < 1),$$
   Wiener's sharp upper bound
   $$\frac{S_\rho(h)}{\pi} \le (1 - \|h(0)\|^2)^2 \frac{\rho^2}{(1 - \rho^2)^2}$$
   for bounded holomorphic self-maps of `Metric.closedBall (0 : ℂ) 1`, and its exact closed-form
   evaluation on `Complex.blaschkeInvol a`.
2. **Half-plane Carathéodory bounds and the extremal half-plane map (`Complex.halfPlaneExtremal`)**:
   the Taylor-coefficient bridge from `Complex.IsCaratheodoryOnDisc` to `Complex.taylorCoeffZero`,
   coefficient and growth estimates for holomorphic maps with $\mathrm{Re}\, h(z) \le 1$ on
   `Metric.ball (0 : ℂ) 1`, and the extremal half-plane map
   $h_a(z) = a + 2(1 - a)\frac{z}{1 + z} = 1 - (1 - a)\frac{1 - z}{1 + z}$ attaining exact equality
   in both coefficient and growth bounds.

## Main declarations

- `Complex.subdiskAreaIntegral`, `Complex.subdiskAreaIntegral_def`,
  `Complex.subdiskAreaIntegral_nonneg`, `Complex.subdiskAreaIntegral_of_nonpos`,
  `Complex.subdiskAreaIntegral_zero`, `Complex.subdiskAreaIntegral_const`,
  `Complex.subdiskAreaIntegral_const_mul`, `Complex.subdiskAreaIntegral_div_const`,
  `Complex.subdiskAreaIntegral_congr_on_ball`,
  `Complex.subdiskAreaIntegral_le_mul_of_norm_deriv_le`.
- `Complex.hasSum_subdiskAreaIntegral_div_pi`, `Complex.hasSum_subdiskAreaIntegral_div_pi'`,
  `Complex.subdiskAreaIntegral_div_pi_eq_tsum`, `Complex.subdiskAreaIntegral_div_pi_eq_tsum'`,
  `Complex.subdiskAreaIntegral_div_pi_le`, `Complex.subdiskAreaIntegral_blaschkeInvol_div_pi`.
- `Complex.norm_taylorCoeffZero_le_two_mul_re_zero_of_re_nonneg`,
  `Complex.norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one`,
  `Complex.norm_sub_zero_le_two_mul_one_sub_re_zero_of_re_le_one`.
- `Complex.halfPlaneExtremal`, `Complex.halfPlaneExtremal_def`,
  `Complex.halfPlaneExtremal_apply`, `Complex.halfPlaneExtremal_zero`,
  `Complex.differentiableOn_halfPlaneExtremal`, `Complex.hasDerivAt_halfPlaneExtremal`,
  `Complex.deriv_halfPlaneExtremal_ne_zero`, `Complex.re_halfPlaneExtremal_lt_one`,
  `Complex.re_halfPlaneExtremal_le_one`, `Complex.hasSum_halfPlaneExtremal`,
  `Complex.taylorCoeffZero_halfPlaneExtremal`, `Complex.norm_taylorCoeffZero_halfPlaneExtremal`,
  `Complex.norm_halfPlaneExtremal_neg_ofReal_sub`.

## References

* Raju Biswas, Rajib Mandal, *The Bohr's Phenomenon for the class of K-quasiconformal harmonic
  mappings*, arXiv:2411.03352 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Nat

/-! ### 1. Planar subdisk area integral `subdiskAreaIntegral` and basic API -/

section PlanarAreaIntegral

/-- The planar Dirichlet/area integral
$S_\rho(h) = \int_{B(0, \rho)} \|h'(z)\|^2 \, \mathrm{d}A(z)$ with respect to two-dimensional
Lebesgue measure `volume` on `ℂ`. -/
noncomputable def subdiskAreaIntegral (h : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) ρ, ‖deriv h z‖ ^ 2

/-- Definitional expansion of `Complex.subdiskAreaIntegral`. -/
theorem subdiskAreaIntegral_def (h : ℂ → ℂ) (ρ : ℝ) :
    subdiskAreaIntegral h ρ = ∫ z in ball (0 : ℂ) ρ, ‖deriv h z‖ ^ 2 :=
  rfl

/-- `Complex.subdiskAreaIntegral` is always nonnegative. -/
theorem subdiskAreaIntegral_nonneg (h : ℂ → ℂ) (ρ : ℝ) :
    0 ≤ subdiskAreaIntegral h ρ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- For nonpositive radius `ρ ≤ 0`, `Complex.subdiskAreaIntegral h ρ = 0`. -/
theorem subdiskAreaIntegral_of_nonpos (h : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    subdiskAreaIntegral h ρ = 0 := by
  rw [subdiskAreaIntegral_def, Metric.ball_eq_empty.mpr hρ, setIntegral_empty]

/-- At radius `0`, `Complex.subdiskAreaIntegral h 0 = 0`. -/
@[simp]
theorem subdiskAreaIntegral_zero (h : ℂ → ℂ) :
    subdiskAreaIntegral h 0 = 0 :=
  subdiskAreaIntegral_of_nonpos h le_rfl

/-- Every constant function has vanishing `Complex.subdiskAreaIntegral`. -/
@[simp]
theorem subdiskAreaIntegral_const (c : ℂ) (ρ : ℝ) :
    subdiskAreaIntegral (fun _ ↦ c) ρ = 0 := by
  simp [subdiskAreaIntegral_def]

/-- Left multiplication by a complex constant `c` scales `Complex.subdiskAreaIntegral` by
`‖c‖ ^ 2`. -/
@[simp]
theorem subdiskAreaIntegral_const_mul (c : ℂ) (h : ℂ → ℂ) (ρ : ℝ) :
    subdiskAreaIntegral (fun z ↦ c * h z) ρ = ‖c‖ ^ 2 * subdiskAreaIntegral h ρ := by
  rw [subdiskAreaIntegral_def, subdiskAreaIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  rw [deriv_const_mul_field, norm_mul, mul_pow]

/-- Division by a complex constant `c` scales `Complex.subdiskAreaIntegral` by `‖c‖ ^ (-2)`. -/
@[simp]
theorem subdiskAreaIntegral_div_const (h : ℂ → ℂ) (c : ℂ) (ρ : ℝ) :
    subdiskAreaIntegral (fun z ↦ h z / c) ρ = subdiskAreaIntegral h ρ / ‖c‖ ^ 2 := by
  have hfun : (fun z ↦ h z / c) = fun z ↦ c⁻¹ * h z := funext fun z ↦ by rw [div_eq_inv_mul]
  rw [hfun, subdiskAreaIntegral_const_mul, norm_inv, inv_pow, inv_mul_eq_div]

/-- Two functions agreeing on the open unit disk `Metric.ball (0 : ℂ) 1` have identical planar
subdisk area integrals for every radius `ρ ≤ 1`. -/
theorem subdiskAreaIntegral_congr_on_ball {h₁ h₂ : ℂ → ℂ} {ρ : ℝ}
    (heq : EqOn h₁ h₂ (ball (0 : ℂ) 1)) (hρ : ρ ≤ 1) :
    subdiskAreaIntegral h₁ ρ = subdiskAreaIntegral h₂ ρ := by
  rw [subdiskAreaIntegral_def, subdiskAreaIntegral_def]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hnhds : h₁ =ᶠ[𝓝 z] h₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hρ hz))
  rw [hnhds.deriv_eq]

private lemma integrableOn_norm_deriv_sq_ball {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ : ρ < 1) :
    IntegrableOn (fun z ↦ ‖deriv h z‖ ^ 2) (ball (0 : ℂ) ρ) volume := by
  have hcont : ContinuousOn (fun z ↦ ‖deriv h z‖ ^ 2) (closedBall (0 : ℂ) ρ) :=
    (((hh.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hρ)).norm).pow 2
  exact (hcont.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall

/-- Monotonicity of `Complex.subdiskAreaIntegral` under pointwise derivative domination: if `h`
and `g` are holomorphic on `Metric.ball (0 : ℂ) 1` with `‖deriv g z‖ ≤ k * ‖deriv h z‖` on
`Metric.ball (0 : ℂ) 1`, then `subdiskAreaIntegral g ρ ≤ k ^ 2 * subdiskAreaIntegral h ρ` for
every `ρ < 1`. -/
theorem subdiskAreaIntegral_le_mul_of_norm_deriv_le {h g : ℂ → ℂ} {k ρ : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hρ : ρ < 1) :
    subdiskAreaIntegral g ρ ≤ k ^ 2 * subdiskAreaIntegral h ρ := by
  rw [subdiskAreaIntegral_def, subdiskAreaIntegral_def, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_norm_deriv_sq_ball hg hρ)
    ((integrableOn_norm_deriv_sq_ball hh hρ).const_mul (k ^ 2)) measurableSet_ball fun z hz ↦ ?_
  calc
    ‖deriv g z‖ ^ 2 ≤ (k * ‖deriv h z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbd z (ball_subset_ball hρ.le hz)) 2
    _ = k ^ 2 * ‖deriv h z‖ ^ 2 := mul_pow k ‖deriv h z‖ 2

end PlanarAreaIntegral

/-! ### 2. Exact area series identity, Wiener upper bound, and Blaschke evaluation -/

section AreaSeriesIdentity

private lemma setIntegral_norm_partialSum_sq_diskAreaMeasure (b : ℕ → ℂ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (N : ℕ) :
    ∫ z in ball (0 : ℂ) ρ, ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 ∂diskAreaMeasure =
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (ρ ^ (2 * n + 2) / (n + 1 : ℝ)) := by
  apply Complex.ofReal_injective
  have hofReal :
      ((∫ z in ball (0 : ℂ) ρ, ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 ∂diskAreaMeasure : ℝ) : ℂ) =
        ∫ z in ball (0 : ℂ) ρ, ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)
          ∂diskAreaMeasure :=
    integral_ofReal.symm
  rw [hofReal]
  have hpt : ∀ z : ℂ,
      ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (b m) * b n) * (star (z ^ m) * z ^ n) := fun z ↦ by
    set S : ℂ := ∑ n ∈ Finset.range N, b n * z ^ n
    have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = star S * S := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsq]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul']
    ring
  have hint_mn : ∀ m n : ℕ,
      IntegrableOn (fun z : ℂ ↦ (star (b m) * b n) * (star (z ^ m) * z ^ n))
        (ball (0 : ℂ) ρ) diskAreaMeasure := fun m n ↦ by
    have hcont : Continuous (fun z : ℂ ↦ (star (b m) * b n) * (star (z ^ m) * z ^ n)) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  simp_rw [hpt]
  rw [integral_finsetSum (Finset.range N) fun m _ ↦
    integrable_finsetSum (Finset.range N) fun n _ ↦ hint_mn m n]
  push_cast
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum (Finset.range N) fun n _ ↦ hint_mn m n]
  simp_rw [integral_const_mul, setIntegral_star_pow_mul_pow_diskAreaMeasure hρ0 hρ1 m]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
    have hbm : star (b m) * b m = ((‖b m‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hbm]
    push_cast
    rfl
  · intro n _ hnm
    simp [hnm.symm]
  · intro hmem
    exact absurd hm hmem

/-- **Exact planar area series identity**: for every holomorphic function `h` on
`Metric.ball (0 : ℂ) 1` and every `0 ≤ ρ < 1`,
$$\frac{S_\rho(h)}{\pi} = \sum_{n=0}^{\infty} (n + 1) \|a_{n+1}(h)\|^2 \rho^{2(n+1)}.$$ -/
theorem hasSum_subdiskAreaIntegral_div_pi {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum
      (fun n : ℕ ↦ (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)))
      (subdiskAreaIntegral h ρ / Real.pi) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  let b : ℕ → ℂ := taylorCoeffZero (deriv h)
  let P : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, b n * z ^ n
  have hsum_eq : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
      ∫ z in ball (0 : ℂ) ρ, ‖P N z‖ ^ 2 ∂diskAreaMeasure := fun N ↦ by
    rw [setIntegral_norm_partialSum_sq_diskAreaMeasure b hρ0 hρ1.le N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hbn : ‖b n‖ = (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ := by
      dsimp only [b]
      rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hbn, show 2 * (n + 1) = 2 * n + 2 by omega]
    field_simp [hn1_ne]
  have htarget :
      subdiskAreaIntegral h ρ / Real.pi =
        ∫ z in ball (0 : ℂ) ρ, ‖deriv h z‖ ^ 2 ∂diskAreaMeasure := by
    rw [setIntegral_diskAreaMeasure_eq measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hρ1.le), smul_eq_mul, inv_mul_eq_div,
      subdiskAreaIntegral_def]
  simp_rw [hsum_eq, htarget]
  have hsum_ρ : Summable (fun n : ℕ ↦ ‖b n‖ * ρ ^ n) :=
    summable_norm_taylorCoeffZero_mul_pow_of_nonneg (hh.deriv isOpen_ball) hρ0 hρ1
  set M : ℝ := ∑' n : ℕ, ‖b n‖ * ρ ^ n
  let s : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, ‖b n‖ * ρ ^ n
  have hM_nn : 0 ≤ M := tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 n)
  have htail : ∀ N : ℕ, ∑' k : ℕ, ‖b (k + N)‖ * ρ ^ (k + N) = M - s N := fun N ↦ by
    have hsplit := hsum_ρ.sum_add_tsum_nat_add N
    dsimp only [M, s]
    linarith
  have hint_dh : IntegrableOn (fun z ↦ ‖deriv h z‖ ^ 2) (ball (0 : ℂ) ρ) diskAreaMeasure := by
    have hcont : ContinuousOn (fun z ↦ ‖deriv h z‖ ^ 2) (closedBall (0 : ℂ) ρ) :=
      (((hh.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hρ1)).norm).pow 2
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hint_P : ∀ N : ℕ, IntegrableOn (fun z ↦ ‖P N z‖ ^ 2) (ball (0 : ℂ) ρ) diskAreaMeasure :=
    fun N ↦ by
      have hcont : Continuous (fun z : ℂ ↦ ‖P N z‖ ^ 2) := by
        dsimp only [P]
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
        ball_subset_closedBall
  have hdiff_le : ∀ N : ℕ,
      ‖(∫ z in ball (0 : ℂ) ρ, ‖P N z‖ ^ 2 ∂diskAreaMeasure) -
          (∫ z in ball (0 : ℂ) ρ, ‖deriv h z‖ ^ 2 ∂diskAreaMeasure)‖ ≤
        diskAreaMeasure.real (ball (0 : ℂ) ρ) * ((M - s N) * (2 * M)) := fun N ↦ by
    rw [← integral_sub (hint_P N) hint_dh]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst : ∫ _ in ball (0 : ℂ) ρ, (M - s N) * (2 * M) ∂diskAreaMeasure =
        diskAreaMeasure.real (ball (0 : ℂ) ρ) * ((M - s N) * (2 * M)) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    refine setIntegral_mono_on ((hint_P N).sub hint_dh).norm
      (integrableOn_const (measure_ne_top _ _)) measurableSet_ball fun z hz ↦ ?_
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hρ1.le hz
    have hzρ : ‖z‖ ≤ ρ := (mem_ball_zero_iff.mp hz).le
    have hsum_z := hasSum_taylorCoeffZero_mul_pow (hh.deriv isOpen_ball) hz1
    have hterm_le : ∀ n : ℕ, ‖b n * z ^ n‖ ≤ ‖b n‖ * ρ ^ n := fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ n) (norm_nonneg _)
    have hsum_zn : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_ρ
    have hdh_le : ‖deriv h z‖ ≤ M := by
      rw [← hsum_z.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsum_zn).trans (hsum_zn.tsum_le_tsum hterm_le hsum_ρ)
    have hP_le : ‖P N z‖ ≤ M := by
      calc
        ‖P N z‖ ≤ ∑ n ∈ Finset.range N, ‖b n * z ^ n‖ := norm_sum_le _ _
        _ ≤ s N := Finset.sum_le_sum fun n _ ↦ hterm_le n
        _ ≤ M := hsum_ρ.sum_le_tsum (Finset.range N) fun n _ ↦
              mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 n)
    have hsub_eq : deriv h z - P N z = ∑' k : ℕ, b (k + N) * z ^ (k + N) := by
      have hsplit := hsum_z.summable.sum_add_tsum_nat_add N
      rw [hsum_z.tsum_eq] at hsplit
      dsimp only [P]
      linear_combination -hsplit
    have hsub_le : ‖P N z - deriv h z‖ ≤ M - s N := by
      rw [norm_sub_rev, hsub_eq]
      have hsum_zn_shift : Summable (fun k : ℕ ↦ ‖b (k + N) * z ^ (k + N)‖) :=
        (summable_nat_add_iff N).mpr hsum_zn
      have hsum_ρ_shift : Summable (fun k : ℕ ↦ ‖b (k + N)‖ * ρ ^ (k + N)) :=
        (summable_nat_add_iff N).mpr hsum_ρ
      calc
        ‖∑' k : ℕ, b (k + N) * z ^ (k + N)‖
            ≤ ∑' k : ℕ, ‖b (k + N) * z ^ (k + N)‖ := norm_tsum_le_tsum_norm hsum_zn_shift
        _ ≤ ∑' k : ℕ, ‖b (k + N)‖ * ρ ^ (k + N) :=
              hsum_zn_shift.tsum_le_tsum (fun k ↦ hterm_le (k + N)) hsum_ρ_shift
        _ = M - s N := htail N
    have hsq_diff :
        ‖‖P N z‖ ^ 2 - ‖deriv h z‖ ^ 2‖ = |‖P N z‖ - ‖deriv h z‖| * (‖P N z‖ + ‖deriv h z‖) := by
      rw [Real.norm_eq_abs, show ‖P N z‖ ^ 2 - ‖deriv h z‖ ^ 2 =
        (‖P N z‖ - ‖deriv h z‖) * (‖P N z‖ + ‖deriv h z‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsq_diff]
    calc
      |‖P N z‖ - ‖deriv h z‖| * (‖P N z‖ + ‖deriv h z‖)
          ≤ ‖P N z - deriv h z‖ * (M + M) :=
            mul_le_mul (abs_norm_sub_norm_le _ _) (add_le_add hP_le hdh_le)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (M - s N) * (2 * M) := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_right hsub_le (by linarith)
  have hlim_rhs :
      Tendsto (fun N : ℕ ↦ diskAreaMeasure.real (ball (0 : ℂ) ρ) * ((M - s N) * (2 * M)))
        atTop (𝓝 0) := by
    have hs_tendsto : Tendsto s atTop (𝓝 M) := hsum_ρ.hasSum.tendsto_sum_nat
    have hsub_tendsto : Tendsto (fun N : ℕ ↦ M - s N) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := M)).sub hs_tendsto
    simpa using (hsub_tendsto.mul_const (2 * M)).const_mul (diskAreaMeasure.real (ball (0 : ℂ) ρ))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le hlim_rhs)

/-- `tsum` form of the planar area series identity (shifted index `n + 1`):
`subdiskAreaIntegral h ρ / Real.pi = ∑' n, (n + 1) * ‖taylorCoeffZero h (n + 1)‖^2 * ρ^(2*(n+1))`
for `h` holomorphic on `Metric.ball (0 : ℂ) 1` and `0 ≤ ρ < 1`. -/
theorem subdiskAreaIntegral_div_pi_eq_tsum {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    subdiskAreaIntegral h ρ / Real.pi =
      ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
  (hasSum_subdiskAreaIntegral_div_pi hh hρ0 hρ1).tsum_eq.symm

/-- `0`-indexed `HasSum` form of the planar area series identity:
`HasSum (fun n ↦ (n : ℝ) * ‖taylorCoeffZero h n‖^2 * ρ^(2*n)) (subdiskAreaIntegral h ρ / Real.pi)`
for `h` holomorphic on `Metric.ball (0 : ℂ) 1` and `0 ≤ ρ < 1`. -/
theorem hasSum_subdiskAreaIntegral_div_pi' {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero h n‖ ^ 2 * ρ ^ (2 * n))
      (subdiskAreaIntegral h ρ / Real.pi) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Nat.cast_add, Nat.cast_one] using hasSum_subdiskAreaIntegral_div_pi hh hρ0 hρ1

/-- `0`-indexed `tsum` form of the planar area series identity:
`subdiskAreaIntegral h ρ / Real.pi = ∑' n, (n : ℝ) * ‖taylorCoeffZero h n‖^2 * ρ^(2*n)`
for `h` holomorphic on `Metric.ball (0 : ℂ) 1` and `0 ≤ ρ < 1`. -/
theorem subdiskAreaIntegral_div_pi_eq_tsum' {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    subdiskAreaIntegral h ρ / Real.pi =
      ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero h n‖ ^ 2 * ρ ^ (2 * n) :=
  (hasSum_subdiskAreaIntegral_div_pi' hh hρ0 hρ1).tsum_eq.symm

private lemma hasSum_nat_add_one_mul_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * x ^ n) ((1 - x) ^ 2)⁻¹ := by
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
  have h2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_lt_one hx0 hx1
  have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hval : x / (1 - x) ^ 2 + (1 - x)⁻¹ = ((1 - x) ^ 2)⁻¹ := by
    field_simp [h1x_ne]
    ring
  rw [← hval]
  exact (h1.add h2).congr_fun fun n ↦ by ring

/-- **Wiener upper bound for the planar area integral**: if `h` is holomorphic on
`Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into `Metric.closedBall (0 : ℂ) 1`, then
for every `0 ≤ ρ < 1`,
$$\frac{S_\rho(h)}{\pi} \le (1 - \|h(0)\|^2)^2 \frac{\rho^2}{(1 - \rho^2)^2}.$$ -/
theorem subdiskAreaIntegral_div_pi_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    subdiskAreaIntegral h ρ / Real.pi ≤ (1 - ‖h 0‖ ^ 2) ^ 2 * (ρ ^ 2 / (1 - ρ ^ 2) ^ 2) := by
  have hhs := hasSum_subdiskAreaIntegral_div_pi hh hρ0 hρ1
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hgeom :=
    (hasSum_nat_add_one_mul_pow (sq_nonneg ρ) hρ2_lt).mul_left ((1 - ‖h 0‖ ^ 2) ^ 2 * ρ ^ 2)
  have hle :
      subdiskAreaIntegral h ρ / Real.pi ≤
        ((1 - ‖h 0‖ ^ 2) ^ 2 * ρ ^ 2) * ((1 - ρ ^ 2) ^ 2)⁻¹ := by
    refine hasSum_le (fun n ↦ ?_) hhs hgeom
    have hcoeff : ‖taylorCoeffZero h (n + 1)‖ ^ 2 ≤ (1 - ‖h 0‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)) 2
    have hpow : ρ ^ (2 * (n + 1)) = ρ ^ 2 * (ρ ^ 2) ^ n := by
      rw [pow_mul, pow_succ']
    calc
      (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))
          ≤ (n + 1 : ℝ) * (1 - ‖h 0‖ ^ 2) ^ 2 * ρ ^ (2 * (n + 1)) := by gcongr
      _ = (1 - ‖h 0‖ ^ 2) ^ 2 * ρ ^ 2 * ((n + 1 : ℝ) * (ρ ^ 2) ^ n) := by
            rw [hpow]
            ring
  exact hle.trans_eq (by ring)

/-- Exact planar area integral of the real Blaschke involution `Complex.blaschkeInvol a`: for
`|a| < 1` and `0 ≤ ρ < 1`,
$$\frac{S_\rho(h_a)}{\pi} = \frac{(1 - a^2)^2 \rho^2}{(1 - a^2 \rho^2)^2}.$$ -/
theorem subdiskAreaIntegral_blaschkeInvol_div_pi {a ρ : ℝ}
    (ha : |a| < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    subdiskAreaIntegral (blaschkeInvol a) ρ / Real.pi =
      (1 - a ^ 2) ^ 2 * ρ ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  have hhs := hasSum_subdiskAreaIntegral_div_pi (differentiableOn_blaschkeInvol ha) hρ0 hρ1
  have ha2_lt : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
  have ha2ρ2_nn : 0 ≤ a ^ 2 * ρ ^ 2 := by positivity
  have ha2ρ2_lt : a ^ 2 * ρ ^ 2 < 1 := by nlinarith [sq_nonneg a, sq_nonneg ρ]
  have hgeom :=
    (hasSum_nat_add_one_mul_pow ha2ρ2_nn ha2ρ2_lt).mul_left ((1 - a ^ 2) ^ 2 * ρ ^ 2)
  have hterm : ∀ n : ℕ,
      (n + 1 : ℝ) * ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) =
        (1 - a ^ 2) ^ 2 * ρ ^ 2 * ((n + 1 : ℝ) * (a ^ 2 * ρ ^ 2) ^ n) := fun n ↦ by
    rw [taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n), Nat.succ_sub_one,
      norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm n 2, pow_mul,
      sq_abs, mul_pow, pow_mul, pow_succ']
    ring
  have heq := hhs.unique (hgeom.congr_fun fun n ↦ hterm n)
  exact heq.trans (by ring)

end AreaSeriesIdentity

/-! ### 3. Half-plane Carathéodory coefficient and growth bounds -/

section HalfPlaneBounds

/-- Bridge from `Complex.IsCaratheodoryOnDisc` to `Complex.taylorCoeffZero`: if `p` is holomorphic
on `Metric.ball (0 : ℂ) 1` with `0 ≤ (p z).re` throughout `Metric.ball (0 : ℂ) 1`, then
`‖taylorCoeffZero p n‖ ≤ 2 * (p 0).re` for every `1 ≤ n`. -/
theorem norm_taylorCoeffZero_le_two_mul_re_zero_of_re_nonneg {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (p z).re)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ 2 * (p 0).re := by
  rw [taylorCoeffZero_def]
  exact (isCaratheodoryOnDisc_iff.mpr ⟨hp, hre⟩).norm_iteratedDeriv_zero_div_factorial_le hn

/-- Half-plane Carathéodory coefficient bound: if `h` is holomorphic on `Metric.ball (0 : ℂ) 1`
with `(h z).re ≤ 1` throughout `Metric.ball (0 : ℂ) 1`, then
`‖taylorCoeffZero h n‖ ≤ 2 * (1 - (h 0).re)` for every `1 ≤ n`. -/
theorem norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (h z).re ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero h n‖ ≤ 2 * (1 - (h 0).re) := by
  let p : ℂ → ℂ := (fun _ ↦ (1 : ℂ)) - h
  have hp : DifferentiableOn ℂ p (ball (0 : ℂ) 1) := (differentiableOn_const (1 : ℂ)).sub hh
  have hp_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (p z).re := fun z hz ↦ by
    simpa [p] using sub_nonneg.mpr (hre z hz)
  have hcoeff : taylorCoeffZero p n = -taylorCoeffZero h n := by
    rw [taylorCoeffZero_sub (differentiableOn_const (1 : ℂ)) hh n,
      taylorCoeffZero_const_of_ne_zero (1 : ℂ) (Nat.pos_iff_ne_zero.mp hn), zero_sub]
  simpa [p, hcoeff] using norm_taylorCoeffZero_le_two_mul_re_zero_of_re_nonneg hp hp_re hn

/-- Half-plane growth bound: if `h` is holomorphic on `Metric.ball (0 : ℂ) 1` with `(h z).re ≤ 1`
throughout `Metric.ball (0 : ℂ) 1`, then for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖h z - h 0‖ ≤ 2 * (1 - (h 0).re) * (‖z‖ / (1 - ‖z‖))`. -/
theorem norm_sub_zero_le_two_mul_one_sub_re_zero_of_re_le_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, (h z).re ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖h z - h 0‖ ≤ 2 * (1 - (h 0).re) * (‖z‖ / (1 - ‖z‖)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum_h : HasSum (fun n : ℕ ↦ taylorCoeffZero h (n + 1) * z ^ (n + 1)) (h z - h 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hh hz)
  have hgeom :
      HasSum (fun n : ℕ ↦ (2 * (1 - (h 0).re) * ‖z‖) * ‖z‖ ^ n)
        ((2 * (1 - (h 0).re) * ‖z‖) * (1 - ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_left (2 * (1 - (h 0).re) * ‖z‖)
  have hterm : ∀ n : ℕ,
      ‖taylorCoeffZero h (n + 1) * z ^ (n + 1)‖ ≤ (2 * (1 - (h 0).re) * ‖z‖) * ‖z‖ ^ n :=
    fun n ↦ by
      rw [norm_mul, norm_pow, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one hh hre (Nat.succ_pos n))
          (norm_nonneg z))
        (pow_nonneg (norm_nonneg z) n)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h (n + 1) * z ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom.summable
  calc
    ‖h z - h 0‖ = ‖∑' n : ℕ, taylorCoeffZero h (n + 1) * z ^ (n + 1)‖ := by
          rw [hsum_h.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖taylorCoeffZero h (n + 1) * z ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (2 * (1 - (h 0).re) * ‖z‖) * ‖z‖ ^ n :=
          hsum_norm.tsum_le_tsum hterm hgeom.summable
    _ = 2 * (1 - (h 0).re) * (‖z‖ / (1 - ‖z‖)) := by
          rw [hgeom.tsum_eq]
          ring

end HalfPlaneBounds

/-! ### 4. Extremal half-plane map `halfPlaneExtremal` -/

section HalfPlaneExtremal

/-- The extremal half-plane map
$h_a(z) = a + 2(1 - a)\frac{z}{1 + z} = 1 - (1 - a)\frac{1 - z}{1 + z}$ (`a : ℝ`), mapping
`Metric.ball (0 : ℂ) 1` into `{w : ℂ | w.re < 1}` for `a < 1` with `h_a(0) = a`. -/
noncomputable def halfPlaneExtremal (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) + 2 * (1 - (a : ℂ)) * (z / (1 + z))

/-- Function-level unfolding of `Complex.halfPlaneExtremal`. -/
theorem halfPlaneExtremal_def (a : ℝ) :
    halfPlaneExtremal a = fun z : ℂ ↦ (a : ℂ) + 2 * (1 - (a : ℂ)) * (z / (1 + z)) :=
  rfl

/-- Pointwise evaluation of `Complex.halfPlaneExtremal`. -/
@[simp, grind =]
theorem halfPlaneExtremal_apply (a : ℝ) (z : ℂ) :
    halfPlaneExtremal a z = (a : ℂ) + 2 * (1 - (a : ℂ)) * (z / (1 + z)) :=
  rfl

/-- At the origin, `halfPlaneExtremal a 0 = a`. -/
theorem halfPlaneExtremal_zero (a : ℝ) :
    halfPlaneExtremal a 0 = (a : ℂ) := by
  simp

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : ℂ) + z ≠ 0 := by
  intro h0
  have hz_eq : z = -1 := eq_neg_of_add_eq_zero_right h0
  have hlt := mem_ball_zero_iff.mp hz
  simp [hz_eq] at hlt

/-- For every `a : ℝ`, `Complex.halfPlaneExtremal a` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_halfPlaneExtremal (a : ℝ) :
    DifferentiableOn ℂ (halfPlaneExtremal a) (ball (0 : ℂ) 1) := by
  rw [halfPlaneExtremal_def]
  exact (differentiableOn_const (a : ℂ)).add
    ((differentiableOn_const _).mul
      (differentiableOn_id.div ((differentiableOn_const (1 : ℂ)).add differentiableOn_id)
        fun _ hz ↦ one_add_ne_zero_of_mem_ball hz))

/-- Exact derivative of `Complex.halfPlaneExtremal a` at any point `z : ℂ` with `1 + z ≠ 0`:
`h_a'(z) = 2 * (1 - a) / (1 + z) ^ 2`. -/
theorem hasDerivAt_halfPlaneExtremal (a : ℝ) {z : ℂ} (hz : (1 : ℂ) + z ≠ 0) :
    HasDerivAt (halfPlaneExtremal a) (2 * (1 - (a : ℂ)) / (1 + z) ^ 2) z := by
  have hquot : HasDerivAt (fun w : ℂ ↦ w / (1 + w)) (1 / (1 + z) ^ 2) z := by
    refine ((hasDerivAt_id' z).div ((hasDerivAt_id' z).const_add (1 : ℂ)) hz).congr_deriv ?_
    field_simp [hz]
    ring
  rw [halfPlaneExtremal_def]
  refine ((hquot.const_mul (2 * (1 - (a : ℂ)))).const_add (a : ℂ)).congr_deriv ?_
  ring

/-- For `a ≠ 1`, `Complex.halfPlaneExtremal a` has nonvanishing derivative throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem deriv_halfPlaneExtremal_ne_zero {a : ℝ} (ha : a ≠ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (halfPlaneExtremal a) z ≠ 0 := by
  have h1z : (1 : ℂ) + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  rw [(hasDerivAt_halfPlaneExtremal a h1z).deriv]
  have h1a : (1 : ℂ) - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.symm)
  exact div_ne_zero (mul_ne_zero two_ne_zero h1a) (pow_ne_zero 2 h1z)

private lemma one_sub_re_halfPlaneExtremal (a : ℝ) {z : ℂ} (hz : (1 : ℂ) + z ≠ 0) :
    1 - (halfPlaneExtremal a z).re = (1 - a) * ((1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2) := by
  have h1sub : (1 : ℂ) - halfPlaneExtremal a z = (1 - (a : ℂ)) * ((1 - z) / (1 + z)) := by
    rw [halfPlaneExtremal_apply]
    field_simp [hz]
    ring
  have hre_cayley : ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq (1 + z), ← Complex.normSq_eq_norm_sq z]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, Complex.normSq_apply]
    ring
  have hre := congrArg Complex.re h1sub
  have h1a_c : (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) := by push_cast; ring
  rw [h1a_c, Complex.re_ofReal_mul, hre_cayley] at hre
  simpa using hre

/-- For `a < 1`, `Complex.halfPlaneExtremal a` maps `Metric.ball (0 : ℂ) 1` into the strict open
left half-plane `{w : ℂ | w.re < 1}`. -/
theorem re_halfPlaneExtremal_lt_one {a : ℝ} (ha : a < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (halfPlaneExtremal a z).re < 1 := by
  have h1z : (1 : ℂ) + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hden_pos : 0 < ‖(1 : ℂ) + z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z)
  have hpos : 0 < 1 - (halfPlaneExtremal a z).re := by
    rw [one_sub_re_halfPlaneExtremal a h1z]
    exact mul_pos (sub_pos.mpr ha) (div_pos h1z2_pos hden_pos)
  linarith

/-- For `a ≤ 1`, `Complex.halfPlaneExtremal a` satisfies `(halfPlaneExtremal a z).re ≤ 1` on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_halfPlaneExtremal_le_one {a : ℝ} (ha : a ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (halfPlaneExtremal a z).re ≤ 1 := by
  rcases ha.eq_or_lt with rfl | hlt
  · simp
  · exact (re_halfPlaneExtremal_lt_one hlt hz).le

/-- Power series expansion of `Complex.halfPlaneExtremal a` on `Metric.ball (0 : ℂ) 1`:
$h_a(z) = a + \sum_{n=1}^{\infty} 2 (1 - a) (-1)^{n - 1} z^n$. -/
theorem hasSum_halfPlaneExtremal (a : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (a : ℂ) else 2 * (1 - (a : ℂ)) * (-1) ^ (n - 1)) * z ^ n)
      (halfPlaneExtremal a z) := by
  have hz_neg : ‖-z‖ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hgeom : HasSum (fun k : ℕ ↦ (-z) ^ k) (1 + z)⁻¹ := by
    simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one hz_neg
  have hmul :
      HasSum (fun k : ℕ ↦ (2 * (1 - (a : ℂ)) * z) * (-z) ^ k)
        (2 * (1 - (a : ℂ)) * (z / (1 + z))) := by
    simpa [div_eq_mul_inv, mul_assoc] using hgeom.mul_left (2 * (1 - (a : ℂ)) * z)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, halfPlaneExtremal_apply,
    add_sub_cancel_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  refine hmul.congr_fun fun k ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow, pow_succ']
  ring

/-- Positive-order Taylor coefficients (`1 ≤ n`) of `Complex.halfPlaneExtremal a`:
$a_n(h_a) = 2 (1 - a) (-1)^{n - 1}$. -/
theorem taylorCoeffZero_halfPlaneExtremal (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (halfPlaneExtremal a) n = 2 * (1 - (a : ℂ)) * (-1) ^ (n - 1) := by
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_halfPlaneExtremal a hz) n]
  simp [Nat.pos_iff_ne_zero.mp hn]

/-- Modulus of every positive-order Taylor coefficient (`1 ≤ n`) of `Complex.halfPlaneExtremal a`
for `a ≤ 1`: `‖taylorCoeffZero (halfPlaneExtremal a) n‖ = 2 * (1 - a)`. -/
theorem norm_taylorCoeffZero_halfPlaneExtremal {a : ℝ} (ha : a ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (halfPlaneExtremal a) n‖ = 2 * (1 - a) := by
  rw [taylorCoeffZero_halfPlaneExtremal a hn, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, norm_ofNat,
    show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (sub_nonneg.mpr ha)]

/-- Sharpness of the half-plane growth bound along the negative real ray: for `a ≤ 1` and
`0 ≤ ρ < 1`, `‖halfPlaneExtremal a (-(ρ : ℂ)) - (a : ℂ)‖ = 2 * (1 - a) * (ρ / (1 - ρ))`. -/
theorem norm_halfPlaneExtremal_neg_ofReal_sub {a ρ : ℝ}
    (ha : a ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖halfPlaneExtremal a (-(ρ : ℂ)) - (a : ℂ)‖ = 2 * (1 - a) * (ρ / (1 - ρ)) := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have hval :
      halfPlaneExtremal a (-(ρ : ℂ)) - (a : ℂ) = -(((2 * (1 - a) * (ρ / (1 - ρ)) : ℝ) : ℂ)) := by
    rw [halfPlaneExtremal_apply, add_sub_cancel_left]
    push_cast
    ring
  rw [hval, norm_neg, Complex.norm_of_nonneg (by positivity)]

end HalfPlaneExtremal

end Complex
