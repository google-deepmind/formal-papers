module

public import PaperLib.Probability.Concentration.AveragedMGF.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Moment Recurrence, Radial ODE, Barrier Lower Bound, and AMGF Concentration

This module completes the Averaged Moment Generating Function (AMGF) theory built on
`PaperLib.Probability.Concentration.AveragedMGF.Basic`:

1. **Moment recurrence and radial ODE**: proves the exact coordinate-moment recurrence
   `(2 * k + 2) * (2 * k + d) * sphereMomentCoeff d (k + 1) = sphereMomentCoeff d k` for `0 < d`
   (combining the `d = 1` Rademacher/circle sphere reduction with the `d ≥ 2` symmetric Beta law),
   and deduces the kernel ODE `4 * q * K''(q) + 2 * d * K'(q) = K(q)` and radial ODE
   `r * R''(r) + (d - 1) * R'(r) = r * R(r)`.
2. **Riccati barrier and exponential lower bound**: using the barrier ratio
   `g(r) = 2 * r / (d + Real.sqrt (d ^ 2 + 4 * r ^ 2))`, establishes `R'(r) ≥ g(r) * R(r)` for
   `r ≥ 0`, integrates `g` via its exact antiderivative, and applies Legendre duality to obtain
   `ProbabilityTheory.exp_mul_le_sphericalAMGFRadial` and
   `ProbabilityTheory.weightedSphericalAMGF_ge_of_posSemidef`.
3. **Jensen power inequality and sub-Gaussian AMGF tail concentration**: proves
   `ProbabilityTheory.weightedSphericalAMGF_pow_le`, defines `ProbabilityTheory.amgfEpsOne` and
   `ProbabilityTheory.amgfEpsTwo`, and proves
   `ProbabilityTheory.weightedSphericalAMGF_concentration` for all `0 ≤ ϑ` (with explicit
   `Integrable` guard) together with its `lintegral` counterpart
   `ProbabilityTheory.weightedSphericalAMGF_concentration_lintegral`.
4. **Domain-authentic witnesses**: explicit `Fin 1` (`cosh`), `Fin 2` non-diagonal positive-definite
   matrix concentration witness, and `d = 0` sharpness witness.

## Main declarations

* `ProbabilityTheory.sphereMomentCoeff_recurrence`, `ProbabilityTheory.sphereMomentCoeff_pos`.
* `ProbabilityTheory.four_mul_deriv2_add_two_mul_dim_mul_deriv_sphericalAMGFKernel`,
  `ProbabilityTheory.sphericalAMGFRadial_ode`.
* `ProbabilityTheory.exp_mul_le_sphericalAMGFRadial`,
  `ProbabilityTheory.weightedSphericalAMGF_ge`,
  `ProbabilityTheory.weightedSphericalAMGF_ge_of_posSemidef`.
* `ProbabilityTheory.weightedSphericalAMGF_pow_le`,
  `ProbabilityTheory.amgfEpsOne`, `ProbabilityTheory.amgfEpsOne_def`,
  `ProbabilityTheory.amgfEpsOne_pos`, `ProbabilityTheory.amgfEpsTwo`,
  `ProbabilityTheory.amgfEpsTwo_def`, `ProbabilityTheory.amgfEpsTwo_pos`,
  `ProbabilityTheory.weightedSphericalAMGF_concentration`,
  `ProbabilityTheory.weightedSphericalAMGF_concentration_lintegral`.
* `ProbabilityTheory.sphericalAMGFRadial_one_eq_cosh`,
  `ProbabilityTheory.weightedSphericalAMGF_fin_one_witness`,
  `ProbabilityTheory.weightedSphericalAMGF_concentration_witness_fin_two`,
  `ProbabilityTheory.sphericalAMGFRadial_zero_dim_sharpness`.

## References

* Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin Chen, *Concentration of Stochastic System
  Trajectories with Time-varying Contraction Conditions*, arXiv:2604.01403 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Nat Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace Topology

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### 1. Moment Recurrence and Radial ODE -/

section RecurrenceAndODE

private lemma sphereMomentCoeff_one_dim (k : ℕ) :
    sphereMomentCoeff 1 k = 1 / ((2 * k).factorial : ℝ) := by
  rw [sphereMomentCoeff_def]
  simp only [Nat.one_pos, ↓reduceDIte]
  have hsq : ∀ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ((l : EuclideanSpace ℝ (Fin 1)) ⟨0, Nat.one_pos⟩) ^ 2 = 1 := by
    intro l
    have hnorm : ‖(l : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp l.property
    have hsum := EuclideanSpace.real_norm_sq_eq (l : EuclideanSpace ℝ (Fin 1))
    rw [hnorm, one_pow, Fin.sum_univ_one] at hsum
    exact hsum.symm
  have hpow : ∀ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ((l : EuclideanSpace ℝ (Fin 1)) ⟨0, Nat.one_pos⟩) ^ (2 * k) = 1 := by
    intro l
    rw [pow_mul, hsq l, one_pow]
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact Nat.one_pos
  simp_rw [hpow]
  simp

/-- **Moment coefficient recurrence**: in positive dimension `0 < d`,
`(2 * k + 2) * (2 * k + d) * sphereMomentCoeff d (k + 1) = sphereMomentCoeff d k`. -/
theorem sphereMomentCoeff_recurrence {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (d : ℝ)) * sphereMomentCoeff d (k + 1) =
      sphereMomentCoeff d k := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [sphereMomentCoeff_one_dim k, sphereMomentCoeff_one_dim (k + 1)]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hne1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    push_cast
    field_simp [hne1, hne2, hne3]
  · have hd_ge2 : 2 ≤ d := by omega
    have hdim2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      exact hd_ge2
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let a : ℝ := ((d : ℝ) - 1) / 2
    have ha : 0 < a := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
      dsimp [a]
      linarith
    have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) =
        (betaMeasure a a).map (fun x ↦ -1 + 2 * x) := by
      have hm := map_inner_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin d)) hdim2 e₀
      have hinner (l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
          ⟪e₀, (l : EuclideanSpace ℝ (Fin d))⟫_ℝ = (l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ := by
        rw [show e₀ = EuclideanSpace.single ⟨0, hd⟩ 1 from rfl, EuclideanSpace.inner_single_left]
        simp
      simp_rw [hinner, he₀_norm, one_mul, finrank_euclideanSpace_fin] at hm
      exact hm
    have hmoment (m : ℕ) :
        ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ (2 * m)
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          beta (((2 * (m : ℝ)) + 1) / 2) a / beta (1 / 2) a := by
      have hid : (fun z : ℝ ↦ z ^ (2 * m)) = fun z : ℝ ↦ z ^ (2 * m) * (1 - z ^ 2) ^ (0 : ℝ) := by
        ext z; simp
      calc ∫ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              ((l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩) ^ (2 * m)
              ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          = ∫ z : ℝ, z ^ (2 * m) ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
              (fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
                (l : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩)) := by
              rw [integral_map (by fun_prop) (by fun_prop)]
        _ = ∫ z : ℝ, z ^ (2 * m) * (1 - z ^ 2) ^ (0 : ℝ)
              ∂((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) := by rw [hmap, ← hid]
        _ = beta ((((2 * m : ℕ) : ℝ) + 1) / 2) (a + 0) / beta (1 / 2) a := by
              rw [integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha
                (by linarith) (2 * m)]
              simp
        _ = beta (((2 * (m : ℝ)) + 1) / 2) a / beta (1 / 2) a := by
              push_cast; rw [add_zero]
    have hstep : beta (((2 * ((k + 1 : ℕ) : ℝ)) + 1) / 2) a =
        (((2 * (k : ℝ)) + 1) / 2) / ((((2 * (k : ℝ)) + 1) / 2) + a) *
          beta (((2 * (k : ℝ)) + 1) / 2) a := by
      have harg : (((2 * ((k + 1 : ℕ) : ℝ)) + 1) / 2) = (((2 * (k : ℝ)) + 1) / 2) + 1 := by
        push_cast; ring
      rw [harg]
      exact beta_add_one_left (by positivity) (by positivity)
    have hsum_a : (((2 * (k : ℝ)) + 1) / 2) + a = (2 * (k : ℝ) + (d : ℝ)) / 2 := by
      dsimp [a]; ring
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [sphereMomentCoeff_def, sphereMomentCoeff_def]
    simp only [hd, ↓reduceDIte]
    rw [hmoment (k + 1), hmoment k, hstep, hsum_a, hfac]
    have hne1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : (2 * (k : ℝ) + (d : ℝ)) ≠ 0 := by positivity
    have hne4 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : beta (1 / 2) a ≠ 0 := (beta_pos (by norm_num) ha).ne'
    field_simp [hne1, hne2, hne3, hne4, hne5]

/-- In positive dimension `0 < d`, every normalized even moment coefficient
`sphereMomentCoeff d k` is strictly positive. -/
theorem sphereMomentCoeff_pos {d : ℕ} (hd : 0 < d) (k : ℕ) : 0 < sphereMomentCoeff d k := by
  induction k with
  | zero =>
    rw [sphereMomentCoeff_zero_order hd]
    exact zero_lt_one
  | succ k ih =>
    have hrec := sphereMomentCoeff_recurrence hd k
    have hden : (0 : ℝ) < (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (d : ℝ)) := by positivity
    have hpos : 0 < (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (d : ℝ)) * sphereMomentCoeff d (k + 1) :=
      hrec.symm ▸ ih
    exact (mul_pos_iff_of_pos_left hden).mp hpos

/-- **Kernel differential equation**: for `0 < d` and every `q : ℝ`,
`4 * q * deriv (deriv (sphericalAMGFKernel d)) q + 2 * d * deriv (sphericalAMGFKernel d) q`
`= sphericalAMGFKernel d q`. -/
theorem four_mul_deriv2_add_two_mul_dim_mul_deriv_sphericalAMGFKernel {d : ℕ} (hd : 0 < d)
    (q : ℝ) :
    4 * q * deriv (deriv (sphericalAMGFKernel d)) q +
        2 * (d : ℝ) * deriv (sphericalAMGFKernel d) q =
      sphericalAMGFKernel d q := by
  have h1 := (hasSum_deriv_sphericalAMGFKernel d q).mul_left (2 * (d : ℝ))
  have h2_shift : HasSum (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) * (k : ℝ) * sphereMomentCoeff d (k + 1) * q ^ (k - 1))
      (deriv (deriv (sphericalAMGFKernel d)) q) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    convert hasSum_deriv_deriv_sphericalAMGFKernel d q using 1
    · ext k; push_cast; ring
    · simp
  have h2 := h2_shift.mul_left (4 * q)
  have h2_simp : HasSum (fun k : ℕ ↦
      4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k)
      (4 * q * deriv (deriv (sphericalAMGFKernel d)) q) := by
    convert h2 using 1
    ext k
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hsum := h2_simp.add h1
  have hterm : (fun k : ℕ ↦
      4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k +
      2 * (d : ℝ) * (((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k)) =
      fun k : ℕ ↦ sphereMomentCoeff d k * q ^ k := by
    ext k
    have hcoeff := sphereMomentCoeff_recurrence hd k
    calc 4 * ((k + 1 : ℕ) : ℝ) * (k : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k +
          2 * (d : ℝ) * (((k + 1 : ℕ) : ℝ) * sphereMomentCoeff d (k + 1) * q ^ k)
        = ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + (d : ℝ)) * sphereMomentCoeff d (k + 1)) * q ^ k := by
          push_cast; ring
      _ = sphereMomentCoeff d k * q ^ k := by rw [hcoeff]
  rw [hterm] at hsum
  rw [sphericalAMGFKernel_def]
  exact hsum.unique (summable_sphereMomentCoeff_mul_pow d q).hasSum

/-- **Radial AMGF ordinary differential equation**: for `0 < d` and every `r : ℝ`,
`r * deriv (deriv (sphericalAMGFRadial d)) r + (d - 1) * deriv (sphericalAMGFRadial d) r`
`= r * sphericalAMGFRadial d r`. -/
theorem sphericalAMGFRadial_ode {d : ℕ} (hd : 0 < d) (r : ℝ) :
    r * deriv (deriv (sphericalAMGFRadial d)) r +
        ((d : ℝ) - 1) * deriv (sphericalAMGFRadial d) r =
      r * sphericalAMGFRadial d r := by
  let K := sphericalAMGFKernel d
  have hKdiff : ContDiff ℝ ⊤ K := contDiff_sphericalAMGFKernel d
  have hK1 : Differentiable ℝ K := hKdiff.differentiable (by simp)
  have hK2 : Differentiable ℝ (deriv K) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hKdiff.of_le (by simp))).2.2.differentiable (by simp)
  have hR_eq : sphericalAMGFRadial d = fun s ↦ K (s ^ 2) :=
    funext (sphericalAMGFRadial_eq_sphericalAMGFKernel d)
  have hderiv1 (s : ℝ) :
      HasDerivAt (sphericalAMGFRadial d) (2 * s * deriv K (s ^ 2)) s := by
    rw [hR_eq]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact ((hK1 (s ^ 2)).hasDerivAt.scomp s hsq).congr_deriv (by simp [smul_eq_mul])
  have hd1_fun : deriv (sphericalAMGFRadial d) = fun s ↦ 2 * s * deriv K (s ^ 2) :=
    funext fun s ↦ (hderiv1 s).deriv
  have hderiv2 :
      HasDerivAt (deriv (sphericalAMGFRadial d))
        (2 * deriv K (r ^ 2) + 4 * r ^ 2 * deriv (deriv K) (r ^ 2)) r := by
    rw [hd1_fun]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hK'_comp := (hK2 (r ^ 2)).hasDerivAt.scomp r hsq
    have hK' : HasDerivAt (fun t : ℝ ↦ deriv K (t ^ 2))
        ((2 * r) * deriv (deriv K) (r ^ 2)) r :=
      hK'_comp.congr_deriv (by simp [smul_eq_mul])
    have h2r : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
      simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
    exact (h2r.mul hK').congr_deriv (by ring)
  rw [(hderiv1 r).deriv, hderiv2.deriv, sphericalAMGFRadial_eq_sphericalAMGFKernel]
  have hode := four_mul_deriv2_add_two_mul_dim_mul_deriv_sphericalAMGFKernel hd (r ^ 2)
  change 4 * r ^ 2 * deriv (deriv K) (r ^ 2) + 2 * (d : ℝ) * deriv K (r ^ 2) = K (r ^ 2) at hode
  calc r * (2 * deriv K (r ^ 2) + 4 * r ^ 2 * deriv (deriv K) (r ^ 2)) +
        ((d : ℝ) - 1) * (2 * r * deriv K (r ^ 2))
      = r * (4 * r ^ 2 * deriv (deriv K) (r ^ 2) + 2 * (d : ℝ) * deriv K (r ^ 2)) := by ring
    _ = r * K (r ^ 2) := by rw [hode]

end RecurrenceAndODE

/-! ### 2. Riccati Barrier and Exponential Lower Bound -/

section Barrier

private def amgfBarrierRatio (d : ℕ) (r : ℝ) : ℝ :=
  2 * r / ((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2))

private def amgfBarrierPot (d : ℕ) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) - (d : ℝ) -
    (d : ℝ) * Real.log (((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)) / (2 * (d : ℝ))))

private lemma amgfBarrier_sqrt_pos {d : ℕ} (hd : 0 < d) (r : ℝ) :
    0 < Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact Real.sqrt_pos.mpr (by positivity)

private lemma amgfBarrier_dim_le_sqrt {d : ℕ} (r : ℝ) :
    (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) := by
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) = Real.sqrt ((d : ℝ) ^ 2) := (Real.sqrt_sq hdnn).symm
    _ ≤ Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])

private lemma amgfBarrier_dim_lt_sqrt {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (d : ℝ) < Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) := by
  have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (d : ℝ) = Real.sqrt ((d : ℝ) ^ 2) := (Real.sqrt_sq hdnn).symm
    _ < Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hr])

private lemma amgfBarrier_denom_pos {d : ℕ} (hd : 0 < d) (r : ℝ) :
    0 < (d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  linarith [amgfBarrier_sqrt_pos hd r]

private lemma amgfBarrier_ratio_nonneg {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ amgfBarrierRatio d r :=
  div_nonneg (by positivity) (amgfBarrier_denom_pos hd r).le

private lemma amgfBarrier_ratio_pos {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    0 < amgfBarrierRatio d r :=
  div_pos (by positivity) (amgfBarrier_denom_pos hd r)

private lemma amgfBarrier_ratio_eq_sub {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : r ≠ 0) :
    amgfBarrierRatio d r = (Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2) - (d : ℝ)) / (2 * r) := by
  set s := Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)
  have hdenom : (d : ℝ) + s ≠ 0 := (amgfBarrier_denom_pos hd r).ne'
  have hs2 : s ^ 2 = (d : ℝ) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  rw [amgfBarrierRatio, div_eq_div_iff hdenom (by positivity)]
  nlinarith [hs2]

private lemma amgfBarrier_ratio_sq_add {d : ℕ} (hd : 0 < d) (r : ℝ) :
    r * amgfBarrierRatio d r ^ 2 + (d : ℝ) * amgfBarrierRatio d r = r := by
  rw [amgfBarrierRatio]
  set s := Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)
  have hdenom : (d : ℝ) + s ≠ 0 := (amgfBarrier_denom_pos hd r).ne'
  have hs2 : s ^ 2 = (d : ℝ) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  rw [← sub_eq_zero]
  have hdiff :
      r * (2 * r / ((d : ℝ) + s)) ^ 2 + (d : ℝ) * (2 * r / ((d : ℝ) + s)) - r =
        r * ((d : ℝ) ^ 2 + 4 * r ^ 2 - s ^ 2) / ((d : ℝ) + s) ^ 2 := by
    field_simp [hdenom]
    ring
  rw [hdiff, hs2, sub_self, mul_zero, zero_div]

private lemma hasDerivAt_amgfBarrierSqrt {d : ℕ} (hd : 0 < d) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2))
      (4 * r / Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)) r := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpos : (d : ℝ) ^ 2 + 4 * r ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ (d : ℝ) ^ 2 + 4 * t ^ 2) (8 * r) r := by
    have hpow := (hasDerivAt_pow 2 r).const_mul (4 : ℝ)
    convert (hasDerivAt_const r ((d : ℝ) ^ 2)).add hpow using 1
    ring
  convert hinner.sqrt hpos using 1
  field_simp
  ring

private lemma hasDerivAt_amgfBarrierRatio {d : ℕ} (hd : 0 < d) (r : ℝ) :
    HasDerivAt (amgfBarrierRatio d)
      (2 * (d : ℝ) /
        (((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)) * Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)))
      r := by
  set s := Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)
  have hspos : 0 < s := amgfBarrier_sqrt_pos hd r
  have hdenom : 0 < (d : ℝ) + s := amgfBarrier_denom_pos hd r
  have hs2 : s ^ 2 = (d : ℝ) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ (d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2))
      (4 * r / s) r :=
    (hasDerivAt_amgfBarrierSqrt hd r).const_add (d : ℝ)
  have hdiv := hnum.div hden hdenom.ne'
  refine hdiv.congr_deriv ?_
  field_simp [hspos.ne', hdenom.ne']
  nlinarith [hs2]

private lemma hasDerivAt_amgfBarrierPot {d : ℕ} (hd : 0 < d) (r : ℝ) :
    HasDerivAt (amgfBarrierPot d) (amgfBarrierRatio d r) r := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set s := Real.sqrt ((d : ℝ) ^ 2 + 4 * r ^ 2)
  have hspos : 0 < s := amgfBarrier_sqrt_pos hd r
  have hdenom : 0 < (d : ℝ) + s := amgfBarrier_denom_pos hd r
  have harg : HasDerivAt
      (fun t : ℝ ↦ ((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2)) / (2 * (d : ℝ)))
      ((4 * r / s) / (2 * (d : ℝ))) r :=
    ((hasDerivAt_amgfBarrierSqrt hd r).const_add (d : ℝ)).div_const _
  have harg_ne : ((d : ℝ) + s) / (2 * (d : ℝ)) ≠ 0 := (div_pos hdenom (by positivity)).ne'
  have hlog := (harg.log harg_ne).const_mul (d : ℝ)
  have hsqrt := ((hasDerivAt_amgfBarrierSqrt hd r).sub_const (d : ℝ)).sub hlog
  have hres : HasDerivAt (amgfBarrierPot d)
      ((1 / 2 : ℝ) * (4 * r / s - (d : ℝ) * ((4 * r / s / (2 * (d : ℝ))) /
        (((d : ℝ) + s) / (2 * (d : ℝ)))))) r :=
    hsqrt.const_mul (1 / 2 : ℝ)
  refine hres.congr_deriv ?_
  simp only [amgfBarrierRatio, s]
  field_simp [hdpos.ne', hspos.ne', hdenom.ne']
  ring

private lemma amgfBarrierPot_zero {d : ℕ} (hd : 0 < d) : amgfBarrierPot d 0 = 0 := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp only [amgfBarrierPot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, Real.sqrt_sq hdpos.le, sub_self]
  have hdiv : ((d : ℝ) + (d : ℝ)) / (2 * (d : ℝ)) = 1 := by field_simp [hdpos.ne']; ring
  rw [hdiv, Real.log_one]
  ring

private lemma deriv_sphericalAMGFRadial_zero (d : ℕ) :
    deriv (sphericalAMGFRadial d) 0 = 0 := by
  have hev : sphericalAMGFRadial d = fun t ↦ sphericalAMGFKernel d (t ^ 2) :=
    funext (sphericalAMGFRadial_eq_sphericalAMGFKernel d)
  rw [hev]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hK : HasDerivAt (sphericalAMGFKernel d) (deriv (sphericalAMGFKernel d) 0) 0 :=
    ((contDiff_sphericalAMGFKernel d).differentiable (by simp) 0).hasDerivAt
  have hd0 : HasDerivAt (fun t : ℝ ↦ sphericalAMGFKernel d (t ^ 2)) 0 0 := by
    simpa [Function.comp_def] using hK.scomp_of_eq (0 : ℝ) hsq (by simp)
  exact hd0.deriv

private lemma barrier_deriv_ineq {d : ℕ} (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    amgfBarrierRatio d r * sphericalAMGFRadial d r ≤ deriv (sphericalAMGFRadial d) r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [amgfBarrierRatio, deriv_sphericalAMGFRadial_zero d]
  · by_contra hlt
    push Not at hlt
    let R := sphericalAMGFRadial d
    let g := amgfBarrierRatio d
    let U : ℝ → ℝ := fun t ↦ deriv R t - g t * R t
    have hU_r : U r < 0 := sub_lt_zero.mpr hlt
    have hR_diff : ContDiff ℝ ⊤ R := contDiff_sphericalAMGFRadial d
    have hR1 : Differentiable ℝ R := hR_diff.differentiable (by simp)
    have hR2 : Differentiable ℝ (deriv R) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (hR_diff.of_le (by simp))).2.2.differentiable (by simp)
    have hg_diff : Differentiable ℝ g := fun t ↦ (hasDerivAt_amgfBarrierRatio hd t).differentiableAt
    have hU_cont : Continuous U := (hR2.continuous).sub (hg_diff.continuous.mul hR1.continuous)
    have hU0 : U 0 = 0 := by
      simp [U, R, g, amgfBarrierRatio, deriv_sphericalAMGFRadial_zero d]
    let m : ℕ := d - 1
    have hm_cast : (m : ℝ) = (d : ℝ) - 1 := by
      have : 1 ≤ d := hd
      simp only [m, Nat.cast_sub this, Nat.cast_one]
    let psi : ℝ → ℝ := fun t ↦ t ^ m * U t
    have hpsi_cont : Continuous psi := (continuous_pow m).mul hU_cont
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hr_pos.le) hpsi_cont.continuousOn
    have hpsi0 : psi 0 = 0 := by simp [psi, hU0]
    have hpsir : psi r < 0 := mul_neg_of_pos_of_neg (pow_pos hr_pos m) hU_r
    have hpsit₀_lt : psi t₀ < 0 := lt_of_le_of_lt (ht₀_min ⟨hr_pos.le, le_rfl⟩) hpsir
    have ht₀_ne : t₀ ≠ 0 := fun h ↦ by rw [h, hpsi0] at hpsit₀_lt; exact lt_irrefl 0 hpsit₀_lt
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 ht₀_ne.symm
    have hUt₀_neg : U t₀ < 0 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_nonneg (pow_nonneg ht₀_pos.le m) hge) hpsit₀_lt
    let g' := 2 * (d : ℝ) /
      (((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2)) * Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2))
    let U' := deriv (deriv R) t₀ - (g' * R t₀ + g t₀ * deriv R t₀)
    have hU_deriv : HasDerivAt U U' t₀ :=
      (hR2 t₀).hasDerivAt.sub ((hasDerivAt_amgfBarrierRatio hd t₀).mul (hR1 t₀).hasDerivAt)
    have hpsi_deriv : HasDerivAt psi ((m : ℝ) * t₀ ^ (m - 1) * U t₀ + t₀ ^ m * U') t₀ :=
      (hasDerivAt_pow m t₀).mul hU_deriv
    have hpsi_deriv_nonpos : (m : ℝ) * t₀ ^ (m - 1) * U t₀ + t₀ ^ m * U' ≤ 0 := by
      have htend : Tendsto (slope psi t₀) (𝓝[<] t₀)
          (𝓝 ((m : ℝ) * t₀ ^ (m - 1) * U t₀ + t₀ ^ m * U')) :=
        (hasDerivAt_iff_tendsto_slope.mp hpsi_deriv).mono_left
          (nhdsWithin_mono t₀ fun t (ht : t ∈ Set.Iio t₀) ↦ ht.ne)
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
      have ht_mem : t ∈ Set.Icc 0 r := ⟨ht.1.le, ht.2.le.trans ht₀_mem.2⟩
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ht₀_min ht_mem))
        (sub_nonpos.mpr ht.2.le)
    have hmul_nonpos : t₀ * ((m : ℝ) * t₀ ^ (m - 1) * U t₀ + t₀ ^ m * U') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hpsi_deriv_nonpos
    have hmul_eq : t₀ * ((m : ℝ) * t₀ ^ (m - 1) * U t₀ + t₀ ^ m * U') =
        t₀ ^ m * ((m : ℝ) * U t₀ + t₀ * U') := by
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hU_eq : (m : ℝ) * U t₀ + t₀ * U' =
        -t₀ * g t₀ * U t₀ + (g t₀ - t₀ * g') * R t₀ := by
      have hode := sphericalAMGFRadial_ode hd t₀
      have hsq := amgfBarrier_ratio_sq_add hd t₀
      change t₀ * deriv (deriv R) t₀ + ((d : ℝ) - 1) * deriv R t₀ = t₀ * R t₀ at hode
      change t₀ * g t₀ ^ 2 + (d : ℝ) * g t₀ = t₀ at hsq
      simp only [U, U']
      rw [hm_cast]
      calc ((d : ℝ) - 1) * (deriv R t₀ - g t₀ * R t₀) +
            t₀ * (deriv (deriv R) t₀ - (g' * R t₀ + g t₀ * deriv R t₀))
          = (t₀ * deriv (deriv R) t₀ + ((d : ℝ) - 1) * deriv R t₀) -
              (t₀ * g t₀ ^ 2 + (d : ℝ) * g t₀) * R t₀ +
              (-t₀ * g t₀ * (deriv R t₀ - g t₀ * R t₀) + (g t₀ - t₀ * g') * R t₀) := by ring
        _ = t₀ * R t₀ - t₀ * R t₀ +
              (-t₀ * g t₀ * (deriv R t₀ - g t₀ * R t₀) + (g t₀ - t₀ * g') * R t₀) := by
            rw [hode, hsq]
        _ = -t₀ * g t₀ * (deriv R t₀ - g t₀ * R t₀) + (g t₀ - t₀ * g') * R t₀ := by ring
    have hgp : t₀ * g' < g t₀ := by
      have hspos : 0 < Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2) := amgfBarrier_sqrt_pos hd t₀
      have hlt_s : (d : ℝ) < Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2) :=
        amgfBarrier_dim_lt_sqrt ht₀_pos
      have hdiv_lt : (d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2) < 1 :=
        (div_lt_one hspos).mpr hlt_s
      have hgpos : 0 < g t₀ := amgfBarrier_ratio_pos hd ht₀_pos
      have heq_g : t₀ * g' = ((d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 + 4 * t₀ ^ 2)) * g t₀ := by
        simp only [g', g, amgfBarrierRatio]
        field_simp [hspos.ne', (amgfBarrier_denom_pos hd t₀).ne']
      rw [heq_g]
      simpa using mul_lt_mul_of_pos_right hdiv_lt hgpos
    have hpos_term1 : 0 < -t₀ * g t₀ * U t₀ := by
      have hgpos : 0 < g t₀ := amgfBarrier_ratio_pos hd ht₀_pos
      have hmul : 0 < t₀ * g t₀ * (-U t₀) := mul_pos (mul_pos ht₀_pos hgpos) (neg_pos.mpr hUt₀_neg)
      linarith
    have hpos_term2 : 0 < (g t₀ - t₀ * g') * R t₀ :=
      mul_pos (sub_pos.mpr hgp) (sphericalAMGFRadial_pos hd t₀)
    have hpos_rhs : 0 < t₀ ^ m * ((m : ℝ) * U t₀ + t₀ * U') := by
      rw [hU_eq]
      exact mul_pos (pow_pos ht₀_pos m) (add_pos hpos_term1 hpos_term2)
    linarith [hmul_nonpos, hmul_eq, hpos_rhs]

/-- **AMGF Exponential Lower Bound**: for `0 < d`, `ε ∈ (0, 1)`, and `0 ≤ r`,
`(1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * r) ≤ sphericalAMGFRadial d r`. -/
theorem exp_mul_le_sphericalAMGFRadial {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * r) ≤ sphericalAMGFRadial d r := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1e : 0 < 1 - ε ^ 2 := by nlinarith
  have hpot_le : Real.exp (amgfBarrierPot d r) ≤ sphericalAMGFRadial d r := by
    let ψ : ℝ → ℝ := fun t ↦ Real.log (sphericalAMGFRadial d t) - amgfBarrierPot d t
    have hR_diff : Differentiable ℝ (sphericalAMGFRadial d) :=
      (contDiff_sphericalAMGFRadial d).differentiable (by simp)
    have hpot_diff : Differentiable ℝ (amgfBarrierPot d) :=
      fun t ↦ (hasDerivAt_amgfBarrierPot hd t).differentiableAt
    have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (Real.continuousOn_log.comp hR_diff.continuous.continuousOn
          fun t _ ↦ (sphericalAMGFRadial_pos hd t).ne').sub
          hpot_diff.continuous.continuousOn
      · intro t _
        exact (((hR_diff t).hasDerivAt.log (sphericalAMGFRadial_pos hd t).ne').sub
          (hasDerivAt_amgfBarrierPot hd t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_Ici (a := (0 : ℝ)) ▸ ht).le
        have hderiv : HasDerivAt ψ
            (deriv (sphericalAMGFRadial d) t / sphericalAMGFRadial d t - amgfBarrierRatio d t) t :=
          ((hR_diff t).hasDerivAt.log (sphericalAMGFRadial_pos hd t).ne').sub
            (hasDerivAt_amgfBarrierPot hd t)
        rw [hderiv.deriv]
        have hRpos := sphericalAMGFRadial_pos hd t
        have hineq := barrier_deriv_ineq hd t ht0
        rw [sub_nonneg, le_div_iff₀ hRpos]
        linarith
    have h0 : ψ 0 ≤ ψ r := hψ_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hr hr
    have hψ0 : ψ 0 = 0 := by simp [ψ, sphericalAMGFRadial_zero_arg hd, amgfBarrierPot_zero hd]
    rw [hψ0] at h0
    have hlog : amgfBarrierPot d r ≤ Real.log (sphericalAMGFRadial d r) := by linarith
    simpa only [Real.exp_log (sphericalAMGFRadial_pos hd r)] using Real.exp_le_exp.mpr hlog
  let rStar : ℝ := (d : ℝ) * ε / (1 - ε ^ 2)
  have hrStar_pos : 0 < rStar := by positivity
  have hs_star : Real.sqrt ((d : ℝ) ^ 2 + 4 * rStar ^ 2) =
      (d : ℝ) * (1 + ε ^ 2) / (1 - ε ^ 2) := by
    have hsq : ((d : ℝ) * (1 + ε ^ 2) / (1 - ε ^ 2)) ^ 2 = (d : ℝ) ^ 2 + 4 * rStar ^ 2 := by
      simp only [rStar]; field_simp [h1e.ne']; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hval_star : amgfBarrierPot d rStar - ε * rStar = ((d : ℝ) / 2) * Real.log (1 - ε ^ 2) := by
    simp only [amgfBarrierPot, hs_star]
    have hdiv1 : ((d : ℝ) + (d : ℝ) * (1 + ε ^ 2) / (1 - ε ^ 2)) / (2 * (d : ℝ)) =
        (1 - ε ^ 2)⁻¹ := by
      field_simp [hdpos.ne', h1e.ne']; ring
    have hsub1 : (d : ℝ) * (1 + ε ^ 2) / (1 - ε ^ 2) - (d : ℝ) = 2 * ε * rStar := by
      simp only [rStar]; field_simp [h1e.ne']; ring
    rw [hdiv1, Real.log_inv, hsub1]
    ring
  have hdiff_ident (t : ℝ) :
      (ε * Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2)) ^ 2 - (2 * t - ε * (d : ℝ)) ^ 2 =
        4 * t * (1 - ε ^ 2) * (rStar - t) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp only [rStar]
    field_simp [h1e.ne']
    ring
  have hle_eps {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ rStar) : amgfBarrierRatio d t ≤ ε := by
    rw [amgfBarrierRatio, div_le_iff₀ (amgfBarrier_denom_pos hd t)]
    by_cases hsign : 2 * t - ε * (d : ℝ) ≤ 0
    · have hspos := amgfBarrier_sqrt_pos hd t
      nlinarith
    · push Not at hsign
      have hsq : (2 * t - ε * (d : ℝ)) ^ 2 ≤ (ε * Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2)) ^ 2 := by
        have hdiff := hdiff_ident t
        have hrhs : 0 ≤ 4 * t * (1 - ε ^ 2) * (rStar - t) := by
          have : 0 ≤ rStar - t := sub_nonneg.mpr ht1
          positivity
        linarith
      have hlt_abs := sq_le_sq.mp hsq
      rw [abs_of_pos hsign, abs_of_nonneg (by positivity)] at hlt_abs
      linarith
  have hge_eps {t : ℝ} (ht1 : rStar ≤ t) : ε ≤ amgfBarrierRatio d t := by
    rw [amgfBarrierRatio, le_div_iff₀ (amgfBarrier_denom_pos hd t)]
    have hsign : 0 ≤ 2 * t - ε * (d : ℝ) := by
      have h2r : ε * (d : ℝ) ≤ 2 * rStar := by
        simp only [rStar, mul_div_assoc']
        rw [le_div_iff₀ h1e]
        have hnn : 0 ≤ (d : ℝ) * ε * (1 + ε ^ 2) := by positivity
        linarith
      linarith
    have hsq : (ε * Real.sqrt ((d : ℝ) ^ 2 + 4 * t ^ 2)) ^ 2 ≤ (2 * t - ε * (d : ℝ)) ^ 2 := by
      have hdiff := hdiff_ident t
      have hrhs : 4 * t * (1 - ε ^ 2) * (rStar - t) ≤ 0 := by
        have ht0 : 0 ≤ t := hrStar_pos.le.trans ht1
        have hsub : rStar - t ≤ 0 := sub_nonpos.mpr ht1
        have hmul1 : 0 ≤ 4 * t * (1 - ε ^ 2) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hmul1 hsub
      linarith
    have hlt_abs := sq_le_sq.mp hsq
    rw [abs_of_nonneg hsign, abs_of_nonneg (by positivity)] at hlt_abs
    linarith
  let f : ℝ → ℝ := fun t ↦ amgfBarrierPot d t - ε * t
  have hf_diff : Differentiable ℝ f :=
    fun t ↦ ((hasDerivAt_amgfBarrierPot hd t).sub ((hasDerivAt_id t).const_mul ε)).differentiableAt
  have hf_min : ((d : ℝ) / 2) * Real.log (1 - ε ^ 2) ≤ f r := by
    rw [← hval_star]
    by_cases hr_le : r ≤ rStar
    · have hf_anti : AntitoneOn f (Set.Icc 0 rStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 rStar) hf_diff.continuous.continuousOn
          (fun t _ ↦ hf_diff.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have hd_f : HasDerivAt f (amgfBarrierRatio d t - ε * 1) t :=
          (hasDerivAt_amgfBarrierPot hd t).sub ((hasDerivAt_id t).const_mul ε)
        rw [hd_f.deriv, mul_one, sub_nonpos]
        exact hle_eps ht.1.le ht.2.le
      exact hf_anti ⟨hr, hr_le⟩ ⟨hrStar_pos.le, le_rfl⟩ hr_le
    · push Not at hr_le
      have hf_mono : MonotoneOn f (Set.Ici rStar) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici rStar) hf_diff.continuous.continuousOn
          (fun t _ ↦ hf_diff.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        have ht0 : rStar ≤ t := (interior_Ici (a := rStar) ▸ ht).le
        have hd_f : HasDerivAt f (amgfBarrierRatio d t - ε * 1) t :=
          (hasDerivAt_amgfBarrierPot hd t).sub ((hasDerivAt_id t).const_mul ε)
        rw [hd_f.deriv, mul_one, sub_nonneg]
        exact hge_eps ht0
      exact hf_mono (by simp : rStar ∈ Set.Ici rStar) hr_le.le hr_le.le
  have hpot_lower : ((d : ℝ) / 2) * Real.log (1 - ε ^ 2) + ε * r ≤ amgfBarrierPot d r := by
    dsimp [f] at hf_min; linarith
  calc (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * r)
      = Real.exp (Real.log (1 - ε ^ 2) * ((d : ℝ) / 2)) * Real.exp (ε * r) := by
          rw [Real.rpow_def_of_pos h1e]
    _ = Real.exp (((d : ℝ) / 2) * Real.log (1 - ε ^ 2) + ε * r) := by
          rw [← Real.exp_add, mul_comm (Real.log (1 - ε ^ 2)) ((d : ℝ) / 2)]
    _ ≤ Real.exp (amgfBarrierPot d r) := Real.exp_le_exp.mpr hpot_lower
    _ ≤ sphericalAMGFRadial d r := hpot_le

/-- Weighted AMGF exponential lower bound in terms of `M.weightedNorm x` for positive
semidefinite `M`: for nonempty `ι`, `ε ∈ (0, 1)`, `lam : ℝ`, and `x : EuclideanSpace ℝ ι`,
`(1 - ε ^ 2) ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (ε * |lam| * M.weightedNorm x)`
`≤ weightedSphericalAMGF M lam x`. -/
theorem weightedSphericalAMGF_ge {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    (1 - ε ^ 2) ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (ε * |lam| * M.weightedNorm x) ≤
      weightedSphericalAMGF M lam x := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have h1 := exp_mul_le_sphericalAMGFRadial hcard hε0 hε1
    (mul_nonneg (abs_nonneg lam) (Matrix.weightedNorm_nonneg M x))
  have hr_eq : sphericalAMGFRadial (Fintype.card ι) (|lam| * M.weightedNorm x) =
      weightedSphericalAMGF M lam x := by
    rw [weightedSphericalAMGF_eq_sphericalAMGFRadial hcard hM]
    rcases le_or_gt 0 lam with hlam | hlam
    · rw [abs_of_nonneg hlam]
    · rw [abs_of_neg hlam, neg_mul, sphericalAMGFRadial_neg]
  simpa only [mul_assoc, hr_eq] using h1

/-- Weighted AMGF exponential lower bound for positive semidefinite `M`:
`(1 - ε ^ 2) ^ ((Fintype.card ι : ℝ) / 2) *`
`Real.exp (ε * |lam| * Real.sqrt ⟪x, M.toEuclideanLin x⟫_ℝ) ≤ weightedSphericalAMGF M lam x`. -/
theorem weightedSphericalAMGF_ge_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    (1 - ε ^ 2) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (ε * |lam| * Real.sqrt ⟪x, M.toEuclideanLin x⟫_ℝ) ≤
      weightedSphericalAMGF M lam x := by
  rw [← Matrix.weightedNorm_def M x]
  exact weightedSphericalAMGF_ge hM hε0 hε1 lam x

end Barrier

/-! ### 3. Jensen Power Inequality and Tail Concentration -/

section Concentration

/-- **Jensen power inequality** for the weighted spherical AMGF: for `0 < Fintype.card ι` and
`k : ℕ`, `(weightedSphericalAMGF M lam x) ^ k ≤ weightedSphericalAMGF M ((k : ℝ) * lam) x`. -/
theorem weightedSphericalAMGF_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 0 < Fintype.card ι) (M : Matrix ι ι ℝ) (lam : ℝ) (x : EuclideanSpace ℝ ι) (k : ℕ) :
    (weightedSphericalAMGF M lam x) ^ k ≤ weightedSphericalAMGF M ((k : ℝ) * lam) x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  let y : EuclideanSpace ℝ ι := (CFC.sqrt M).toEuclideanLin x
  let f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun l ↦ Real.exp (lam * ⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ)
  have hf_int_param (s : ℝ) :
      Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        Real.exp (s * ⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ))
        (uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (|s| * ‖y‖))
      (Filter.Eventually.of_forall fun l ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 : |⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ| ≤ ‖y‖ := by
      simpa [mem_sphere_zero_iff_norm.mp l.property] using
        abs_real_inner_le_norm (l : EuclideanSpace ℝ ι) y
    calc s * ⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ ≤ |s * ⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ| :=
          le_abs_self _
      _ = |s| * |⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ| := abs_mul _ _
      _ ≤ |s| * ‖y‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
  have hf_pow : (fun l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (f l) ^ k) =
      fun l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        Real.exp (((k : ℝ) * lam) * ⟪(l : EuclideanSpace ℝ ι), y⟫_ℝ) := by
    ext l
    simp only [f, ← Real.exp_natCast_mul]
    ring_nf
  have hf_pow_int :
      Integrable ((fun t : ℝ ↦ t ^ k) ∘ f) (uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
    change Integrable (fun l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (f l) ^ k)
      (uniformSphereMeasure (EuclideanSpace ℝ ι))
    rw [hf_pow]
    exact hf_int_param ((k : ℝ) * lam)
  have hjensen := (convexOn_pow (𝕜 := ℝ) k).map_integral_le (continuousOn_pow k) isClosed_Ici
    (Filter.Eventually.of_forall fun l ↦ (Real.exp_pos _).le) (hf_int_param lam) hf_pow_int
  change (∫ l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, f l
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) ^ k ≤
      ∫ l : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (f l) ^ k
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) at hjensen
  rw [hf_pow] at hjensen
  simpa only [weightedSphericalAMGF_def, sphericalAMGF_def, y] using hjensen

/-- First AMGF concentration constant `ε₁(ε) = log (1 / (1 - ε ^ 2)) / ε ^ 2`. -/
def amgfEpsOne (ε : ℝ) : ℝ := Real.log (1 / (1 - ε ^ 2)) / ε ^ 2

/-- Definitional unfolding of `ProbabilityTheory.amgfEpsOne`. -/
lemma amgfEpsOne_def (ε : ℝ) : amgfEpsOne ε = Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 := by rfl

/-- At `ε = 0`, `amgfEpsOne 0 = 0`. -/
@[simp, grind =]
lemma amgfEpsOne_zero : amgfEpsOne 0 = 0 := by simp [amgfEpsOne_def]

/-- On `(0, 1)`, `amgfEpsOne ε` is strictly positive. -/
lemma amgfEpsOne_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < amgfEpsOne ε := by
  have h1e : 0 < 1 - ε ^ 2 := by nlinarith
  have hlt1 : 1 - ε ^ 2 < 1 := by nlinarith [sq_pos_of_pos hε0]
  have hgt1 : 1 < 1 / (1 - ε ^ 2) := (one_lt_div h1e).mpr hlt1
  rw [amgfEpsOne_def]
  exact div_pos (Real.log_pos hgt1) (sq_pos_of_pos hε0)

/-- Second AMGF concentration constant `ε₂(ε) = 2 / ε ^ 2`. -/
def amgfEpsTwo (ε : ℝ) : ℝ := 2 / ε ^ 2

/-- Definitional unfolding of `ProbabilityTheory.amgfEpsTwo`. -/
lemma amgfEpsTwo_def (ε : ℝ) : amgfEpsTwo ε = 2 / ε ^ 2 := by rfl

/-- At `ε = 0`, `amgfEpsTwo 0 = 0`. -/
@[simp, grind =]
lemma amgfEpsTwo_zero : amgfEpsTwo 0 = 0 := by simp [amgfEpsTwo_def]

/-- For nonzero `ε`, `amgfEpsTwo ε` is strictly positive. -/
lemma amgfEpsTwo_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < amgfEpsTwo ε := by
  rw [amgfEpsTwo_def]
  exact div_pos two_pos (sq_pos_of_pos hε0)

private lemma amgf_tail_exponent_eq_of_lt_one {d : ℕ} {ϑ δ ε r lam : ℝ}
    (hϑ : 0 < ϑ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : r = ϑ * Real.sqrt (amgfEpsOne ε * (d : ℝ) + amgfEpsTwo ε * Real.log (1 / δ)))
    (hlam : lam = ε * r / ϑ ^ 2) :
    (1 - ε ^ 2) ^ (-((d : ℝ) / 2)) * Real.exp (lam ^ 2 * ϑ ^ 2 / 2 - ε * lam * r) = δ := by
  have h1e : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hrad_nonneg : 0 ≤ amgfEpsOne ε * (d : ℝ) + amgfEpsTwo ε * Real.log (1 / δ) := by
    have h1 := (amgfEpsOne_pos hε0 hε1).le
    have h2 := (amgfEpsTwo_pos hε0).le
    positivity
  have hr2 : r ^ 2 = ϑ ^ 2 * (amgfEpsOne ε * (d : ℝ) + amgfEpsTwo ε * Real.log (1 / δ)) := by
    rw [hr, mul_pow, Real.sq_sqrt hrad_nonneg]
  have hexp_arg : lam ^ 2 * ϑ ^ 2 / 2 - ε * lam * r =
      ((d : ℝ) / 2) * Real.log (1 - ε ^ 2) + Real.log δ := by
    rw [hlam]
    have hcalc1 : (ε * r / ϑ ^ 2) ^ 2 * ϑ ^ 2 / 2 - ε * (ε * r / ϑ ^ 2) * r =
        -(ε ^ 2 / 2) * (r ^ 2 / ϑ ^ 2) := by
      field_simp [hϑ.ne']; ring
    rw [hcalc1, hr2]
    have hdiv : ϑ ^ 2 * (amgfEpsOne ε * (d : ℝ) + amgfEpsTwo ε * Real.log (1 / δ)) / ϑ ^ 2 =
        amgfEpsOne ε * (d : ℝ) + amgfEpsTwo ε * Real.log (1 / δ) := by
      field_simp [hϑ.ne']
    rw [hdiv, amgfEpsOne_def, amgfEpsTwo_def]
    simp_rw [one_div, Real.log_inv]
    field_simp [hε0.ne']
    ring
  rw [hexp_arg, Real.exp_add, Real.rpow_def_of_pos h1e, mul_comm (Real.log (1 - ε ^ 2)),
    ← mul_assoc, ← Real.exp_add]
  have hzero :
      -((d : ℝ) / 2) * Real.log (1 - ε ^ 2) + ((d : ℝ) / 2) * Real.log (1 - ε ^ 2) = 0 := by
    ring
  rw [hzero, Real.exp_zero, one_mul, Real.exp_log hδ0]

private lemma weightedNorm_eq_zero_of_weightedSphericalAMGF_one_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {x : EuclideanSpace ℝ ι}
    (hx : weightedSphericalAMGF M 1 x = 1) :
    M.weightedNorm x = 0 := by
  have hkern : sphericalAMGFKernel (Fintype.card ι) (M.weightedNorm x ^ 2) = 1 := by
    rw [← hx, weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM, one_pow, one_mul]
  have hsum : HasSum (fun k : ℕ ↦ sphereMomentCoeff (Fintype.card ι) k * (M.weightedNorm x ^ 2) ^ k)
      1 := by
    rw [← hkern, sphericalAMGFKernel_def]
    exact (summable_sphereMomentCoeff_mul_pow (Fintype.card ι) _).hasSum
  have hsum01 : sphereMomentCoeff (Fintype.card ι) 0 * (M.weightedNorm x ^ 2) ^ 0 +
      sphereMomentCoeff (Fintype.card ι) 1 * (M.weightedNorm x ^ 2) ^ 1 ≤ 1 := by
    have hle := sum_le_hasSum ({0, 1} : Finset ℕ) (fun k _ ↦
      mul_nonneg (sphereMomentCoeff_nonneg (Fintype.card ι) k)
        (pow_nonneg (sq_nonneg _) k)) hsum
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  rw [sphereMomentCoeff_zero_order hcard, pow_zero, mul_one, pow_one,
    sphereMomentCoeff_one hcard] at hsum01
  have hnorm_sq : M.weightedNorm x ^ 2 ≤ 0 := by
    have hpos : (0 : ℝ) < 1 / (2 * (Fintype.card ι : ℝ)) := by positivity
    nlinarith
  have h0 : M.weightedNorm x ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
  exact sq_eq_zero_iff.mp h0

/-- **Weighted AMGF sub-Gaussian concentration inequality**: for nonempty `ι`, any positive
semidefinite matrix `M : Matrix ι ι ℝ`, and any random vector `X : Ω → EuclideanSpace ℝ ι` on a
probability space satisfying `∫ ω, weightedSphericalAMGF M lam (X ω) ∂P ≤ exp (lam ^ 2 * ϑ ^ 2 / 2)`
(with explicit `Integrable` guard) for `0 ≤ ϑ` and `δ, ε ∈ (0, 1)`,
`1 - δ ≤ P.real {ω | M.weightedNorm (X ω) ≤ ϑ * √(ε₁ * card ι + ε₂ * log (1 / δ))}`
where `ε₁ = amgfEpsOne ε` and `ε₂ = amgfEpsTwo ε`. -/
theorem weightedSphericalAMGF_concentration {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {X : Ω → EuclideanSpace ℝ ι}
    (hX_int : ∀ lam : ℝ, Integrable (fun ω ↦ weightedSphericalAMGF M lam (X ω)) P)
    {ϑ δ ε : ℝ} (hϑ : 0 ≤ ϑ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmgf : ∀ lam : ℝ,
      ∫ ω, weightedSphericalAMGF M lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) :
    1 - δ ≤ P.real {ω | M.weightedNorm (X ω) ≤
      ϑ * Real.sqrt (amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ))} := by
  set r : ℝ :=
    ϑ * Real.sqrt (amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ))
  rcases hϑ.eq_or_lt with rfl | hϑ_pos
  · have hr0 : r = 0 := by simp [r]
    rw [hr0]
    have h1_le : (fun _ : Ω ↦ (1 : ℝ)) ≤ᵐ[P] fun ω ↦ weightedSphericalAMGF M 1 (X ω) :=
      Filter.Eventually.of_forall fun ω ↦ one_le_weightedSphericalAMGF M 1 (X ω)
    have hint_diff : Integrable (fun ω ↦ weightedSphericalAMGF M 1 (X ω) - 1) P :=
      (hX_int 1).sub (integrable_const 1)
    have hdiff_nonneg : 0 ≤ᵐ[P] fun ω ↦ weightedSphericalAMGF M 1 (X ω) - 1 :=
      h1_le.mono fun ω hω ↦ sub_nonneg.mpr hω
    have hdiff_int_le : ∫ ω, (weightedSphericalAMGF M 1 (X ω) - 1) ∂P ≤ 0 := by
      rw [integral_sub (hX_int 1) (integrable_const 1), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
      have hm1 := hmgf 1
      simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero] at hm1
      linarith
    have hae0 : (fun ω ↦ weightedSphericalAMGF M 1 (X ω) - 1) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hint_diff).mp
        (le_antisymm hdiff_int_le (integral_nonneg_of_ae hdiff_nonneg))
    have hae_norm0 : ∀ᵐ ω ∂P, M.weightedNorm (X ω) ≤ 0 := by
      filter_upwards [hae0] with ω hω
      have h1 : weightedSphericalAMGF M 1 (X ω) = 1 := sub_eq_zero.mp hω
      exact (weightedNorm_eq_zero_of_weightedSphericalAMGF_one_eq_one hM h1).le
    have hnull : P {ω | ¬ (M.weightedNorm (X ω) ≤ 0)} = 0 := ae_iff.mp hae_norm0
    have hreal_compl : P.real {ω | 0 < M.weightedNorm (X ω)} = 0 := by
      have heq : {ω | 0 < M.weightedNorm (X ω)} = {ω | ¬ (M.weightedNorm (X ω) ≤ 0)} := by
        ext ω; simp [not_le]
      rw [heq, Measure.real, hnull, ENNReal.toReal_zero]
    have huniv : P.real Set.univ ≤
        P.real {ω | M.weightedNorm (X ω) ≤ 0} + P.real {ω | 0 < M.weightedNorm (X ω)} := by
      have hu : (Set.univ : Set Ω) ⊆
          {ω | M.weightedNorm (X ω) ≤ 0} ∪ {ω | 0 < M.weightedNorm (X ω)} := fun ω _ ↦
        le_or_gt (M.weightedNorm (X ω)) 0
      exact (measureReal_mono hu).trans (measureReal_union_le _ _)
    rw [probReal_univ, hreal_compl, add_zero] at huniv
    linarith [hδ0]
  · set lam : ℝ := ε * r / ϑ ^ 2
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hrad_pos :
        0 < amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ) := by
      have h1 := amgfEpsOne_pos hε0 hε1
      have h2 := (amgfEpsTwo_pos hε0).le
      have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    have hr_pos : 0 < r := mul_pos hϑ_pos (Real.sqrt_pos.mpr hrad_pos)
    have hlam_pos : 0 < lam := by positivity
    set d : ℕ := Fintype.card ι
    have h1e : 0 < 1 - ε ^ 2 := by nlinarith
    set c : ℝ := (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * r)
    have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos h1e _) (Real.exp_pos _)
    have hmarkov : c * P.real {ω | c ≤ weightedSphericalAMGF M lam (X ω)} ≤
        ∫ ω, weightedSphericalAMGF M lam (X ω) ∂P :=
      mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun ω ↦ weightedSphericalAMGF_nonneg M lam (X ω))
        (hX_int lam) c
    have hsub : {ω | r < M.weightedNorm (X ω)} ⊆
        {ω | c ≤ weightedSphericalAMGF M lam (X ω)} := by
      intro ω hω
      have hlt : r < M.weightedNorm (X ω) := hω
      have hbar := weightedSphericalAMGF_ge hM hε0 hε1 lam (X ω)
      rw [abs_of_pos hlam_pos] at hbar
      have hexp_le : Real.exp (ε * lam * r) ≤ Real.exp (ε * lam * M.weightedNorm (X ω)) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hε0.le hlam_pos.le)
      calc c = (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * r) := rfl
        _ ≤ (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * M.weightedNorm (X ω)) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg h1e.le _)
        _ ≤ weightedSphericalAMGF M lam (X ω) := hbar
    have htail : P.real {ω | r < M.weightedNorm (X ω)} ≤ δ := by
      have hcm : c * P.real {ω | r < M.weightedNorm (X ω)} ≤ Real.exp (lam ^ 2 * ϑ ^ 2 / 2) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
          (hmarkov.trans (hmgf lam))
      have hdiv := (le_div_iff₀' hc_pos).mpr hcm
      have hdiv_eq : Real.exp (lam ^ 2 * ϑ ^ 2 / 2) / c =
          (1 - ε ^ 2) ^ (-((d : ℝ) / 2)) * Real.exp (lam ^ 2 * ϑ ^ 2 / 2 - ε * lam * r) := by
        simp only [c]
        rw [Real.rpow_neg h1e.le, Real.exp_sub]
        ring
      rw [hdiv_eq, amgf_tail_exponent_eq_of_lt_one hϑ_pos hδ0 hδ1 hε0 hε1 rfl rfl] at hdiv
      exact hdiv
    have huniv : P.real Set.univ ≤
        P.real {ω | M.weightedNorm (X ω) ≤ r} + P.real {ω | r < M.weightedNorm (X ω)} := by
      have hu : (Set.univ : Set Ω) ⊆
          {ω | M.weightedNorm (X ω) ≤ r} ∪ {ω | r < M.weightedNorm (X ω)} := fun ω _ ↦
        le_or_gt (M.weightedNorm (X ω)) r
      exact (measureReal_mono hu).trans (measureReal_union_le _ _)
    rw [probReal_univ] at huniv
    linarith

/-- Outer-measure / Lebesgue-integral (`lintegral`) variant of
`ProbabilityTheory.weightedSphericalAMGF_concentration`, requiring positive semidefinite `M`,
`AEMeasurable` of `ω ↦ M.weightedNorm (X ω)`, and an extended-nonnegative integral bound
`∫⁻ ω, ENNReal.ofReal (weightedSphericalAMGF M lam (X ω)) ∂P`
`≤ ENNReal.ofReal (exp (lam ^ 2 * ϑ ^ 2 / 2))`. -/
theorem weightedSphericalAMGF_concentration_lintegral {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {X : Ω → EuclideanSpace ℝ ι}
    (hX_meas : AEMeasurable (fun ω ↦ M.weightedNorm (X ω)) P)
    {ϑ δ ε : ℝ} (hϑ : 0 ≤ ϑ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmgf : ∀ lam : ℝ,
      ∫⁻ ω, ENNReal.ofReal (weightedSphericalAMGF M lam (X ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (lam ^ 2 * ϑ ^ 2 / 2))) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | M.weightedNorm (X ω) ≤
        ϑ * Real.sqrt (amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ))} := by
  set r : ℝ :=
    ϑ * Real.sqrt (amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ))
  have hae_amgf (lam : ℝ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (weightedSphericalAMGF M lam (X ω))) P := by
    simp_rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM]
    have hcont : Continuous fun t : ℝ ↦
        ENNReal.ofReal (sphericalAMGFKernel (Fintype.card ι) (lam ^ 2 * t ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((contDiff_sphericalAMGFKernel _).continuous.comp (continuous_const.mul (continuous_pow 2)))
    exact hcont.measurable.comp_aemeasurable hX_meas
  rcases hϑ.eq_or_lt with rfl | hϑ_pos
  · have hr0 : r = 0 := by simp [r]
    rw [hr0]
    have h1_le : (fun _ : Ω ↦ (1 : ℝ≥0∞)) ≤ᵐ[P]
        fun ω ↦ ENNReal.ofReal (weightedSphericalAMGF M 1 (X ω)) :=
      Filter.Eventually.of_forall fun ω ↦ by
        simpa using ENNReal.ofReal_le_ofReal (one_le_weightedSphericalAMGF M 1 (X ω))
    have hmgf1 : ∫⁻ ω, ENNReal.ofReal (weightedSphericalAMGF M 1 (X ω)) ∂P ≤ 1 := by
      simpa using hmgf 1
    have hae1 : (fun _ : Ω ↦ (1 : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (weightedSphericalAMGF M 1 (X ω)) :=
      ae_eq_of_ae_le_of_lintegral_le h1_le (by simp) (hae_amgf 1) (by simpa using hmgf1)
    have hae_norm0 : ∀ᵐ ω ∂P, M.weightedNorm (X ω) ≤ 0 := by
      filter_upwards [hae1] with ω hω
      have h1 : weightedSphericalAMGF M 1 (X ω) = 1 := by
        have hpos : 0 ≤ weightedSphericalAMGF M 1 (X ω) := weightedSphericalAMGF_nonneg M 1 (X ω)
        rw [← ENNReal.toReal_ofReal hpos, ← hω, ENNReal.toReal_one]
      exact (weightedNorm_eq_zero_of_weightedSphericalAMGF_one_eq_one hM h1).le
    have hP1 : P {ω | M.weightedNorm (X ω) ≤ 0} = 1 := by
      have hcompl : P {ω | ¬ (M.weightedNorm (X ω) ≤ 0)} = 0 := ae_iff.mp hae_norm0
      have huniv : P Set.univ ≤
          P {ω | M.weightedNorm (X ω) ≤ 0} + P {ω | ¬ (M.weightedNorm (X ω) ≤ 0)} := by
        have hu : (Set.univ : Set Ω) ⊆
            {ω | M.weightedNorm (X ω) ≤ 0} ∪ {ω | ¬ (M.weightedNorm (X ω) ≤ 0)} := fun ω _ ↦
          em (M.weightedNorm (X ω) ≤ 0)
        exact (measure_mono hu).trans (measure_union_le _ _)
      rw [measure_univ, hcompl, add_zero] at huniv
      exact le_antisymm (prob_le_one) huniv
    rw [hP1]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  · set lam : ℝ := ε * r / ϑ ^ 2
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hrad_pos :
        0 < amgfEpsOne ε * (Fintype.card ι : ℝ) + amgfEpsTwo ε * Real.log (1 / δ) := by
      have h1 := amgfEpsOne_pos hε0 hε1
      have h2 := (amgfEpsTwo_pos hε0).le
      have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    have hr_pos : 0 < r := mul_pos hϑ_pos (Real.sqrt_pos.mpr hrad_pos)
    have hlam_pos : 0 < lam := by positivity
    set d : ℕ := Fintype.card ι
    have h1e : 0 < 1 - ε ^ 2 := by nlinarith
    set c : ℝ := (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * r)
    have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos h1e _) (Real.exp_pos _)
    have hmarkov := mul_meas_ge_le_lintegral₀ (hae_amgf lam) (ENNReal.ofReal c)
    have hsub : {ω | r < M.weightedNorm (X ω)} ⊆
        {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (weightedSphericalAMGF M lam (X ω))} := by
      intro ω hω
      have hlt : r < M.weightedNorm (X ω) := hω
      have hbar := weightedSphericalAMGF_ge hM hε0 hε1 lam (X ω)
      rw [abs_of_pos hlam_pos] at hbar
      have hexp_le : Real.exp (ε * lam * r) ≤ Real.exp (ε * lam * M.weightedNorm (X ω)) := by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hε0.le hlam_pos.le)
      exact ENNReal.ofReal_le_ofReal (by
        calc c = (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * r) := rfl
          _ ≤ (1 - ε ^ 2) ^ ((d : ℝ) / 2) * Real.exp (ε * lam * M.weightedNorm (X ω)) :=
              mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg h1e.le _)
          _ ≤ weightedSphericalAMGF M lam (X ω) := hbar)
    have htail : P {ω | r < M.weightedNorm (X ω)} ≤ ENNReal.ofReal δ := by
      have h1 : ENNReal.ofReal c * P {ω | r < M.weightedNorm (X ω)} ≤
          ENNReal.ofReal (Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) := by
        calc ENNReal.ofReal c * P {ω | r < M.weightedNorm (X ω)}
            ≤ ENNReal.ofReal c *
                P {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (weightedSphericalAMGF M lam (X ω))} := by
              gcongr
          _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) := hmarkov.trans (hmgf lam)
      have hc_ne0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_pos.mpr hc_pos |>.ne'
      have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv : P {ω | r < M.weightedNorm (X ω)} ≤
          ENNReal.ofReal (Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) / ENNReal.ofReal c := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_top), mul_comm]
        exact h1
      have hdiv_eq : ENNReal.ofReal (Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) / ENNReal.ofReal c =
          ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_div_of_pos hc_pos]
        congr 1
        have hcalc : Real.exp (lam ^ 2 * ϑ ^ 2 / 2) / c =
            (1 - ε ^ 2) ^ (-((d : ℝ) / 2)) * Real.exp (lam ^ 2 * ϑ ^ 2 / 2 - ε * lam * r) := by
          simp only [c]
          rw [Real.rpow_neg h1e.le, Real.exp_sub]
          ring
        rw [hcalc, amgf_tail_exponent_eq_of_lt_one hϑ_pos hδ0 hδ1 hε0 hε1 rfl rfl]
      rwa [hdiv_eq] at hdiv
    have huniv : P Set.univ ≤
        P {ω | M.weightedNorm (X ω) ≤ r} + P {ω | r < M.weightedNorm (X ω)} := by
      have hu : (Set.univ : Set Ω) ⊆
          {ω | M.weightedNorm (X ω) ≤ r} ∪ {ω | r < M.weightedNorm (X ω)} := fun ω _ ↦
        le_or_gt (M.weightedNorm (X ω)) r
      exact (measure_mono hu).trans (measure_union_le _ _)
    rw [measure_univ] at huniv
    have hsplit : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel, ENNReal.ofReal_one]
    have hadd_le : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ ≤
        P {ω | M.weightedNorm (X ω) ≤ r} + ENNReal.ofReal δ := by
      rw [hsplit]
      exact huniv.trans (add_le_add_right htail _)
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hadd_le

end Concentration

/-! ### 4. Domain-Authentic Witnesses -/

section Witnesses

/-- Exact `d = 1` radial profile: `sphericalAMGFRadial 1 r = Real.cosh r`. -/
theorem sphericalAMGFRadial_one_eq_cosh (r : ℝ) : sphericalAMGFRadial 1 r = Real.cosh r := by
  rw [sphericalAMGFRadial_def]
  simp only [Nat.one_pos, ↓reduceDIte]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  have h1 := integral_exp_inner_uniformSphereMeasure_of_finrank_eq_one hdim
    (r • (e₀ : EuclideanSpace ℝ (Fin 1))) e₀
  have hlhs : ∀ l : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      Real.exp ⟪r • (e₀ : EuclideanSpace ℝ (Fin 1)), (l : EuclideanSpace ℝ (Fin 1))⟫_ℝ =
        Real.exp (r * (l : EuclideanSpace ℝ (Fin 1)) ⟨0, Nat.one_pos⟩) := by
    intro l
    rw [real_inner_smul_left, show (e₀ : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1
      from rfl, EuclideanSpace.inner_single_left]
    simp
  have he₀_norm : ‖(e₀ : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp e₀.property
  have hrhs : ⟪r • (e₀ : EuclideanSpace ℝ (Fin 1)), (e₀ : EuclideanSpace ℝ (Fin 1))⟫_ℝ = r := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
  simp_rw [hlhs, hrhs] at h1
  exact h1

/-- **`Fin 1` positive-definite witness**: for the `1 × 1` positive-definite matrix `M = 4 • 1`
on `Fin 1`, `M.PosDef`, `M.weightedNorm x = 2 * |x 0|`, and
`weightedSphericalAMGF M lam x = Real.cosh (2 * lam * x 0)`. -/
theorem weightedSphericalAMGF_fin_one_witness (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let M : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    M.PosDef ∧ M.weightedNorm x = 2 * |x 0| ∧
      weightedSphericalAMGF M lam x = Real.cosh (2 * lam * x 0) := by
  intro M
  have hM_pd : M.PosDef := by
    simpa [M] using (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 4)
  have hM_sq : CFC.sqrt M = (2 : ℝ) • 1 := by
    refine (CFC.sqrt_eq_iff M ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hM_pd.posSemidef.nonneg
      (((Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef.nonneg))).mpr ?_
    ext i j
    fin_cases i; fin_cases j
    simp [M]
    norm_num
  have hnorm : M.weightedNorm x = 2 * |x 0| := by
    rw [hM_pd.posSemidef.weightedNorm_eq_norm_sqrt, hM_sq, map_smul, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hx_norm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [hx_norm]
  have hamgf : weightedSphericalAMGF M lam x = Real.cosh (2 * lam * x 0) := by
    rw [weightedSphericalAMGF_eq_sphericalAMGFRadial (by simp) hM_pd.posSemidef, hnorm,
      Fintype.card_fin, sphericalAMGFRadial_one_eq_cosh]
    have hcosh : Real.cosh (lam * (2 * |x 0|)) = Real.cosh (2 * lam * x 0) := by
      rcases le_or_gt 0 (x 0) with hx | hx
      · rw [abs_of_nonneg hx]; ring_nf
      · rw [abs_of_neg hx]
        have heq : lam * (2 * -(x 0)) = -(2 * lam * x 0) := by ring
        rw [heq, Real.cosh_neg]
    exact hcosh
  exact ⟨hM_pd, hnorm, hamgf⟩

/-- **`Fin 2` nontrivial SPD concentration witness**: for the non-diagonal positive-definite
symmetric matrix `[[5, 3], [3, 5]]` (`λ_min = 2 < 8 = λ_max`) and the uniform
two-point symmetric vector `X` on `Fin 2` taking values `± (1, -1)` (`M.weightedNorm (X ω) = 2`),
every hypothesis of `weightedSphericalAMGF_concentration` is satisfied with `ϑ = 2`, yielding
high-probability weighted-norm concentration for all `δ, ε ∈ (0, 1)`. -/
theorem weightedSphericalAMGF_concentration_witness_fin_two {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℝ) else 3
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω = 0 then v₀ else -v₀
    M.PosDef ∧ M ≠ 1 ∧ IsProbabilityMeasure μ ∧
      (∀ ω, M.weightedNorm (X ω) = 2) ∧
      (∀ lam : ℝ, ∫ ω, weightedSphericalAMGF M lam (X ω) ∂μ ≤ Real.exp (lam ^ 2 * 2 ^ 2 / 2)) ∧
      1 - δ ≤ μ.real {ω | M.weightedNorm (X ω) ≤
        2 * Real.sqrt (amgfEpsOne ε * 2 + amgfEpsTwo ε * Real.log (1 / δ))} := by
  intro M μ v₀ X
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hM_symm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM_symm)
      fun v hv ↦ ?_
    have hq : star v ⬝ᵥ M.mulVec v =
        3 * (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hM_ne : M ≠ 1 := by
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    simp [M] at h00
  have hv₀_norm : M.weightedNorm v₀ = 2 := by
    have hsq : M.weightedNorm v₀ ^ 2 = 4 := by
      rw [hM_pd.posSemidef.sq_weightedNorm_eq_inner v₀]
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, M, v₀, dotProduct,
        Fin.sum_univ_two]
      dsimp only [Matrix.vecHead, Matrix.vecTail]
      norm_num
    have hnn := Matrix.weightedNorm_nonneg M v₀
    nlinarith
  have hX_norm : ∀ ω : Fin 2, M.weightedNorm (X ω) = 2 := by
    intro ω
    dsimp [X]
    split_ifs
    · exact hv₀_norm
    · rw [Matrix.weightedNorm_neg, hv₀_norm]
  have hmgf : ∀ lam : ℝ,
      ∫ ω, weightedSphericalAMGF M lam (X ω) ∂μ ≤ Real.exp (lam ^ 2 * 2 ^ 2 / 2) := by
    intro lam
    have hpt (ω : Fin 2) : weightedSphericalAMGF M lam (X ω) ≤ Real.exp (lam ^ 2 * 2 ^ 2 / 2) := by
      rw [weightedSphericalAMGF_eq_sphericalAMGFKernel_weightedNorm hM_pd.posSemidef,
        hX_norm ω, Fintype.card_fin]
      exact sphericalAMGFKernel_le_exp_half (by norm_num) (by positivity)
    calc ∫ ω, weightedSphericalAMGF M lam (X ω) ∂μ
        ≤ ∫ _ : Fin 2, Real.exp (lam ^ 2 * 2 ^ 2 / 2) ∂μ :=
          integral_mono Integrable.of_finite (integrable_const _) hpt
      _ = Real.exp (lam ^ 2 * 2 ^ 2 / 2) := by simp
  have hconc := weightedSphericalAMGF_concentration hM_pd.posSemidef (X := X) (P := μ)
    (fun _ ↦ Integrable.of_finite) (by norm_num : (0 : ℝ) ≤ 2) hδ0 hδ1 hε0 hε1 hmgf
  refine ⟨hM_pd, hM_ne, hμ_prob, hX_norm, hmgf, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hconc

/-- **`d = 0` sharpness witness**: when `d = 0`, `sphericalAMGFRadial 0 0 = 0 < 1`, refuting the
exponential lower bound at `d = 0` and showing positivity `0 < d` is necessary. -/
theorem sphericalAMGFRadial_zero_dim_sharpness {ε : ℝ} :
    sphericalAMGFRadial 0 0 = 0 ∧
      (1 - ε ^ 2) ^ ((0 : ℝ) / 2) * Real.exp (ε * 0) = 1 ∧
      ¬ ((1 - ε ^ 2) ^ ((0 : ℝ) / 2) * Real.exp (ε * 0) ≤ sphericalAMGFRadial 0 0) := by
  refine ⟨sphericalAMGFRadial_zero_dim 0, ?_, ?_⟩
  · simp
  · simp

end Witnesses

end ProbabilityTheory
