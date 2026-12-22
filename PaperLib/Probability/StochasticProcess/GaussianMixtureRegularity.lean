module

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Probability.StochasticProcess.MeanSquareDifferentiable
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Bochner Spectral Moments and Gaussian Scale-Mixture Mean-Square Regularity

This module establishes the spectral moment characterization of mean-square differentiability for
stationary covariance kernels and radial Gaussian scale mixtures, together with canonical
`gaussianProcessLaw` separation witnesses:

1. **1D Characteristic-Function Moments and Bochner Criteria**:
   `iteratedDifferentiableAt_re_charFun_zero_iff_integrable`,
   `iteratedDifferentiableAt_re_charFun_zero_iff_memLp`,
   `contDiff_re_charFun_of_iteratedDifferentiableAt_zero`, and directional/global Bochner spectral
   moment criteria (`iteratedDifferentiableAt_dir_bochner_iff`,
   `forall_iteratedDifferentiableAt_bochner_iff`, `isMeanSquareDifferentiable_iff_bochner`).
2. **Gaussian Scale Mixtures**: `gaussianMixtureProfile`, `gaussianMixtureKernel`, continuity,
   `TauCeti.IsPositiveDefiniteSub`, `IsCovarianceKernel`, and the subordination moment theorem
   `isMeanSquareDifferentiable_iff_gaussianMixture`.
3. **Canonical `gaussianProcessLaw` Witnesses**: on `EuclideanSpace ℝ (Fin 1)`, Matérn $\nu = 1/2$
   fails `1`-MSD, Matérn $\nu = 3/2$ is `1`-MSD and not `2`-MSD, and polynomial-tail Gaussian
   scale mixtures separate orders `0`, `1`, and `2`.

## Main declarations

* `ProbabilityTheory.iteratedDifferentiableAt_re_charFun_zero_iff_integrable`,
  `ProbabilityTheory.iteratedDifferentiableAt_re_charFun_zero_iff_memLp`,
  `ProbabilityTheory.contDiff_re_charFun_of_iteratedDifferentiableAt_zero`,
  `ProbabilityTheory.iteratedDifferentiableAt_dir_bochner_iff`,
  `ProbabilityTheory.forall_iteratedDifferentiableAt_bochner_iff`,
  `ProbabilityTheory.contDiff_of_forall_iteratedDifferentiableAt_bochner`,
  `ProbabilityTheory.isMeanSquareDifferentiableAlongAt_iff_bochner`,
  `ProbabilityTheory.isMeanSquareDifferentiable_iff_bochner`.
* `ProbabilityTheory.gaussianMixtureProfile`, `ProbabilityTheory.gaussianMixtureProfile_def`,
  `ProbabilityTheory.gaussianMixtureProfile_neg`,
  `ProbabilityTheory.continuous_gaussianMixtureProfile`,
  `ProbabilityTheory.gaussianMixtureKernel`, `ProbabilityTheory.gaussianMixtureKernel_def`,
  `ProbabilityTheory.gaussianMixtureKernel_eq_profile`,
  `ProbabilityTheory.continuous_gaussianMixtureKernel`,
  `ProbabilityTheory.isPositiveDefiniteSub_gaussianMixtureKernel`,
  `ProbabilityTheory.isCovarianceKernel_gaussianMixtureKernel`,
  `ProbabilityTheory.iteratedDifferentiableAt_gaussianMixtureProfile_iff`,
  `ProbabilityTheory.contDiff_gaussianMixtureProfile_iff`,
  `ProbabilityTheory.isMeanSquareDifferentiable_iff_gaussianMixture`.
* `ProbabilityTheory.isCovarianceKernel_maternCorrelation`,
  `ProbabilityTheory.not_isMeanSquareDifferentiable_matern_one_half`,
  `ProbabilityTheory.isMeanSquareDifferentiable_matern_three_halves`,
  `ProbabilityTheory.not_isMeanSquareDifferentiable_matern_three_halves_two`,
  `ProbabilityTheory.integrableOn_inv_one_add_sq`,
  `ProbabilityTheory.integrableOn_inv_one_add_cube`,
  `ProbabilityTheory.not_isMeanSquareDifferentiable_gaussianMixture_invSq`,
  `ProbabilityTheory.isMeanSquareDifferentiable_gaussianMixture_invCube`,
  `ProbabilityTheory.not_isMeanSquareDifferentiable_gaussianMixture_invCube_two`.

## References

* Alfredo Alegría, Fabián Ramírez, Emilio Porcu, *Hybrid Parametric Classes of Isotropic
  Covariance Functions for Spatial Random Fields*, arXiv:2301.05602 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Central Differences, 1D Characteristic Functions, and Bochner Moments -/

section BochnerMomentsSection

private def centralDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + h) - 2 * f x + f (x - h)

private lemma iterated_centralDiff_zero_fun (k : ℕ) (h : ℝ) :
    (centralDiff h)^[k] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [show centralDiff h (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by
      simp [centralDiff], ih]

private lemma iterated_centralDiff_add (k : ℕ) (h : ℝ) (f g : ℝ → ℝ) :
    (centralDiff h)^[k] (fun x ↦ f x + g x) =
      fun x ↦ (centralDiff h)^[k] f x + (centralDiff h)^[k] g x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [show centralDiff h (fun x ↦ f x + g x) = fun x ↦ centralDiff h f x + centralDiff h g x
      from funext fun x ↦ by dsimp [centralDiff]; ring, ih]

private lemma iterated_centralDiff_const_mul (k : ℕ) (h c : ℝ) (f : ℝ → ℝ) :
    (centralDiff h)^[k] (fun x ↦ c * f x) = fun x ↦ c * (centralDiff h)^[k] f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [show centralDiff h (fun x ↦ c * f x) = fun x ↦ c * centralDiff h f x
      from funext fun x ↦ by dsimp [centralDiff]; ring, ih]

private lemma iterated_centralDiff_sum {ι : Type*} (s : Finset ι) (k : ℕ) (h : ℝ)
    (F : ι → ℝ → ℝ) :
    (centralDiff h)^[k] (fun x ↦ ∑ i ∈ s, F i x) =
      fun x ↦ ∑ i ∈ s, (centralDiff h)^[k] (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, iterated_centralDiff_zero_fun]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [iterated_centralDiff_add, ih]

private lemma iterated_centralDiff_bound (k : ℕ) (h : ℝ) (g : ℝ → ℝ) (x B : ℝ)
    (hB : ∀ j : ℤ, |j| ≤ k → |g (x + (j : ℝ) * h)| ≤ B) :
    |(centralDiff h)^[k] g x| ≤ (4 : ℝ) ^ k * B := by
  induction k generalizing g B with
  | zero => simpa using hB 0 (by simp)
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : |(centralDiff h)^[k] (centralDiff h g) x| ≤ (4 : ℝ) ^ k * (4 * B) := by
      refine ih (centralDiff h g) (4 * B) fun j hj ↦ ?_
      dsimp only [centralDiff]
      have b1 := hB (j + 1) (by push_cast; rw [abs_le] at hj ⊢; omega)
      have b0 := hB j (by push_cast; rw [abs_le] at hj ⊢; omega)
      have b2 := hB (j - 1) (by push_cast; rw [abs_le] at hj ⊢; omega)
      rw [show x + (j : ℝ) * h + h = x + ((j + 1 : ℤ) : ℝ) * h by push_cast; ring,
        show x + (j : ℝ) * h - h = x + ((j - 1 : ℤ) : ℝ) * h by push_cast; ring]
      have htri1 := abs_add_le (g (x + ((j + 1 : ℤ) : ℝ) * h) - 2 * g (x + (j : ℝ) * h))
        (g (x + ((j - 1 : ℤ) : ℝ) * h))
      have htri2 := abs_sub (g (x + ((j + 1 : ℤ) : ℝ) * h)) (2 * g (x + (j : ℝ) * h))
      rw [abs_mul (2 : ℝ), abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at htri2; linarith
    exact hstep.trans_eq (by rw [pow_succ]; ring)

private lemma iterated_centralDiff_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (k : ℕ) (h : ℝ) (K : ℝ → α → ℝ) (hK : ∀ y : ℝ, Integrable (K y) μ) (x : ℝ) :
    (centralDiff h)^[k] (fun y : ℝ ↦ ∫ a, K y a ∂μ) x =
      ∫ a, (centralDiff h)^[k] (fun y ↦ K y a) x ∂μ := by
  induction k generalizing K with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have hK' : ∀ y : ℝ, Integrable (fun a ↦ centralDiff h (fun z ↦ K z a) y) μ := fun y ↦
      ((hK (y + h)).sub ((hK y).const_mul 2)).add (hK (y - h))
    have hcd_eq : centralDiff h (fun y : ℝ ↦ ∫ a, K y a ∂μ) =
        fun y : ℝ ↦ ∫ a, centralDiff h (fun z ↦ K z a) y ∂μ := funext fun y ↦ by
      change ∫ a, K (y + h) a ∂μ - 2 * ∫ a, K y a ∂μ + ∫ a, K (y - h) a ∂μ =
        ∫ a, (K (y + h) a - 2 * K y a + K (y - h) a) ∂μ
      have h1 := integral_sub (hK (y + h)) ((hK y).const_mul 2)
      have h2 := integral_add ((hK (y + h)).sub ((hK y).const_mul 2)) (hK (y - h))
      have h3 : ∫ a, 2 * K y a ∂μ = 2 * ∫ a, K y a ∂μ := integral_const_mul 2 (K y)
      dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
      linarith
    rw [hcd_eq]
    exact ih (fun y a ↦ centralDiff h (fun z ↦ K z a) y) hK'

private lemma iterated_centralDiff_comp_mul (k : ℕ) (h c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (centralDiff h)^[k] (fun y ↦ f (c * y)) x = (centralDiff (c * h))^[k] f (c * x) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [show centralDiff h (fun y ↦ f (c * y)) = fun y ↦ centralDiff (c * h) f (c * y)
      from funext fun y ↦ by dsimp only [centralDiff]; ring_nf, ih (centralDiff (c * h) f)]

private lemma centralDiff_one_pow (m : ℕ) :
    centralDiff 1 (fun x : ℝ ↦ x ^ m) =
      match m with
      | 0 => fun _ ↦ 0
      | 1 => fun _ ↦ 0
      | r + 2 => fun x ↦ ((r + 2 : ℝ) * (r + 1 : ℝ)) * x ^ r +
          ∑ j ∈ Finset.range r, ((1 + (-1 : ℝ) ^ (r + 2 - j)) * ((r + 2).choose j : ℝ)) *
            x ^ j := by
  cases m with
  | zero => ext x; simp [centralDiff]; norm_num
  | succ n =>
    cases n with
    | zero => ext x; simp [centralDiff]; ring
    | succ r =>
      ext x; dsimp only [centralDiff]
      have hsub : x - 1 = x + (-1 : ℝ) := sub_eq_add_neg x 1
      rw [add_pow, hsub, add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ i ∈ Finset.range (r + 3),
          x ^ i * (-1 : ℝ) ^ (r + 2 - i) * ((r + 2).choose i : ℝ) =
            (-1 : ℝ) ^ (r + 2 - i) * ((r + 2).choose i : ℝ) * x ^ i),
        Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ i ∈ Finset.range (r + 3),
          x ^ i * ((r + 2).choose i : ℝ) = ((r + 2).choose i : ℝ) * x ^ i),
        sub_eq_add_neg, add_right_comm _ (-(2 * x ^ (r + 1 + 1))), ← Finset.sum_add_distrib,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
        show r + 2 - (r + 1) = 1 by omega, pow_one, show r + 2 - r = 2 by omega, neg_one_sq]
      have hch1 : ((r + 2).choose (r + 1) : ℝ) = (r + 2 : ℝ) := by
        rw [Nat.choose_succ_self_right]; push_cast; ring
      have hch2 : ((r + 2).choose r : ℝ) = ((r + 2 : ℝ) * (r + 1 : ℝ)) / 2 := by
        have hc := Nat.choose_symm (by omega : r ≤ r + 2)
        rw [show r + 2 - r = 2 by omega] at hc
        have hdvd : 2 ∣ (r + 2) * (r + 1) := by
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + 1) * (k + k + 1), by ring⟩
          · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
        rw [← hc, Nat.choose_two_right, show r + 2 - 1 = r + 1 by omega,
          Nat.cast_div hdvd (by positivity)]
        push_cast; ring
      rw [Finset.sum_congr rfl (fun j _ ↦ by ring :
        ∀ j ∈ Finset.range r, ((r + 2).choose j : ℝ) * x ^ j +
          (-1 : ℝ) ^ (r + 2 - j) * ((r + 2).choose j : ℝ) * x ^ j =
          ((1 + (-1 : ℝ) ^ (r + 2 - j)) * ((r + 2).choose j : ℝ)) * x ^ j), hch1, hch2]
      ring

private lemma iterated_centralDiff_one_pow (k m : ℕ) :
    (m < 2 * k → (centralDiff 1)^[k] (fun x : ℝ ↦ x ^ m) = fun _ ↦ 0) ∧
      (m = 2 * k → (centralDiff 1)^[k] (fun x : ℝ ↦ x ^ m) = fun _ ↦ ((2 * k).factorial : ℝ)) := by
  induction k generalizing m with
  | zero => exact ⟨fun h ↦ (by omega), fun hm ↦ by subst hm; simp⟩
  | succ k ih =>
    constructor
    · intro hm; simp only [Function.iterate_succ_apply]
      cases m with
      | zero => rw [centralDiff_one_pow, iterated_centralDiff_zero_fun]
      | succ n =>
        cases n with
        | zero => rw [centralDiff_one_pow, iterated_centralDiff_zero_fun]
        | succ r =>
          rw [centralDiff_one_pow, iterated_centralDiff_add, iterated_centralDiff_const_mul,
            iterated_centralDiff_sum, (ih r).1 (by omega)]
          ext x
          dsimp only
          rw [Finset.sum_eq_zero fun j hj ↦ by
            rw [iterated_centralDiff_const_mul, (ih j).1 (by have := Finset.mem_range.mp hj; omega)]
            simp]
          simp
    · intro hm; simp only [Function.iterate_succ_apply]
      obtain rfl : m = 2 * k + 2 := by omega
      rw [centralDiff_one_pow, iterated_centralDiff_add, iterated_centralDiff_const_mul,
        iterated_centralDiff_sum, (ih (2 * k)).2 rfl]
      ext x
      dsimp only
      rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [iterated_centralDiff_const_mul, (ih j).1 (Finset.mem_range.mp hj)]; simp, add_zero]
      have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [hfac]; push_cast; ring

private lemma iterated_centralDiff_pow_zero (k m : ℕ) (h : ℝ) :
    (centralDiff h)^[k] (fun x : ℝ ↦ x ^ m) 0 =
      h ^ m * (centralDiff 1)^[k] (fun x : ℝ ↦ x ^ m) 0 := by
  have hcomp := iterated_centralDiff_comp_mul k 1 h (fun x : ℝ ↦ x ^ m) 0
  rw [mul_one, mul_zero] at hcomp
  rw [← hcomp,
    show (fun y : ℝ ↦ (h * y) ^ m) = fun y ↦ h ^ m * y ^ m from funext fun y ↦ mul_pow _ _ _,
    iterated_centralDiff_const_mul]

private lemma iterated_centralDiff_cos_zero (k : ℕ) (h y : ℝ) :
    (-1 : ℝ) ^ k * (centralDiff h)^[k] (fun x : ℝ ↦ Real.cos (x * y)) 0 =
      (4 * Real.sin (h * y / 2) ^ 2) ^ k := by
  have hgen : ∀ x : ℝ, (centralDiff h)^[k] (fun t : ℝ ↦ Real.cos (t * y)) x =
      (-4 * Real.sin (h * y / 2) ^ 2) ^ k * Real.cos (x * y) := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; simp only [Function.iterate_succ', Function.comp_apply, centralDiff]
      have h1 : Real.cos ((x + h) * y) + Real.cos ((x - h) * y) =
          2 * Real.cos (x * y) * Real.cos (h * y) := by
        rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
      have h2 : Real.cos (h * y) = 1 - 2 * Real.sin (h * y / 2) ^ 2 := by
        have hhy : h * y = 2 * (h * y / 2) := by ring
        nth_rw 1 [hhy]
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (h * y / 2)]
      rw [ih (x + h), ih x, ih (x - h),
        show ((-4 * Real.sin (h * y / 2) ^ 2) ^ k * Real.cos ((x + h) * y) -
              2 * ((-4 * Real.sin (h * y / 2) ^ 2) ^ k * Real.cos (x * y)) +
              (-4 * Real.sin (h * y / 2) ^ 2) ^ k * Real.cos ((x - h) * y)) =
            (-4 * Real.sin (h * y / 2) ^ 2) ^ k *
              (Real.cos ((x + h) * y) - 2 * Real.cos (x * y) + Real.cos ((x - h) * y)) by ring,
        show Real.cos ((x + h) * y) - 2 * Real.cos (x * y) + Real.cos ((x - h) * y) =
            (-4 * Real.sin (h * y / 2) ^ 2) * Real.cos (x * y) by
          linear_combination h1 + 2 * Real.cos (x * y) * h2, pow_succ]
      ring
  rw [hgen 0, zero_mul, Real.cos_zero, mul_one, ← mul_pow]; congr 1; ring

private lemma iteratedDifferentiableAt_taylor_isLittleO {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    {x₀ : ℝ} (hf : IteratedDifferentiableAt ℝ n f x₀) :
    (fun x : ℝ ↦ f x -
      ∑ j ∈ Finset.range (n + 1),
        (iteratedDeriv j f x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j) =o[𝓝 x₀]
      (fun x : ℝ ↦ (x - x₀) ^ n) := by
  induction n generalizing f with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
        iteratedDeriv_zero, Nat.factorial_one, iteratedDeriv_one]
      simpa [sub_sub, smul_eq_mul, mul_comm] using
        (iteratedDifferentiableAt_one.mp hf).hasDerivAt.isLittleO
    | succ r =>
      have ih' := ih (by omega) (iteratedDifferentiableAt_succ_succ.mp hf).2
      let R : ℝ → ℝ := fun x ↦
        f x - ∑ j ∈ Finset.range (r + 3),
          (iteratedDeriv j f x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j
      let Q : ℝ → ℝ := fun x ↦
        deriv f x - ∑ j ∈ Finset.range (r + 2),
          (iteratedDeriv j (deriv f) x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (iteratedDifferentiableAt_succ_succ.mp hf).1
      have hnhd_eq : 𝓝[Metric.ball x₀ δ] x₀ = 𝓝 x₀ :=
        nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
      have hR_deriv : ∀ x ∈ Metric.ball x₀ δ, HasDerivWithinAt R (Q x) (Metric.ball x₀ δ) x :=
        fun x hx ↦ by
        have hpoly : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.range (r + 3),
              (iteratedDeriv j f x₀ / (j.factorial : ℝ)) * (y - x₀) ^ j)
            (∑ j ∈ Finset.range (r + 2),
              (iteratedDeriv j (deriv f) x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j) x := by
          refine (HasDerivAt.fun_sum fun j _ ↦
            ((hasDerivAt_id x).sub_const x₀ |>.pow j).const_mul _).congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, id_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← iteratedDeriv_succ', Nat.factorial_succ]; push_cast
          field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
            (by positivity : (j : ℝ) + 1 ≠ 0)]
        exact ((hδ hx).hasDerivAt.sub hpoly).hasDerivWithinAt
      have hR_o := (convex_ball x₀ δ).isLittleO_pow_succ_real (Metric.mem_ball_self hδ_pos)
        hR_deriv (by rw [hnhd_eq]; exact ih')
      rw [hnhd_eq] at hR_o
      have hR0 : R x₀ = 0 := by dsimp [R]; rw [Finset.sum_range_succ']; simp [sub_self]
      simpa only [R, hR0, sub_zero] using hR_o

private lemma tendsto_iterated_centralDiff_zero {κ : ℕ} (hκ : 1 ≤ κ) {f : ℝ → ℝ}
    (hf : IteratedDifferentiableAt ℝ (2 * κ) f 0) :
    Tendsto (fun h : ℝ ↦ (h ^ (2 * κ))⁻¹ * (centralDiff h)^[κ] f 0) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv (2 * κ) f 0)) := by
  let P : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range (2 * κ + 1), (iteratedDeriv j f 0 / (j.factorial : ℝ)) * x ^ j
  let R : ℝ → ℝ := fun x ↦ f x - P x
  have hf_o : R =o[𝓝 0] fun x ↦ x ^ (2 * κ) := by
    simpa [P, R, sub_zero] using iteratedDifferentiableAt_taylor_isLittleO (by omega) hf
  have hP_eval : ∀ h : ℝ, (centralDiff h)^[κ] P 0 = iteratedDeriv (2 * κ) f 0 * h ^ (2 * κ) := by
    intro h; dsimp only [P]; rw [iterated_centralDiff_sum]; dsimp only
    have hterm : ∀ j ∈ Finset.range (2 * κ + 1),
        (centralDiff h)^[κ] (fun x ↦ (iteratedDeriv j f 0 / (j.factorial : ℝ)) * x ^ j) 0 =
          if j = 2 * κ then iteratedDeriv (2 * κ) f 0 * h ^ (2 * κ) else 0 := fun j hj ↦ by
      rw [iterated_centralDiff_const_mul]; dsimp only; rw [iterated_centralDiff_pow_zero]
      split_ifs with hj_eq
      · subst hj_eq; rw [(iterated_centralDiff_one_pow κ (2 * κ)).2 rfl]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * κ))]
      · rw [(iterated_centralDiff_one_pow κ j).1 (by have := Finset.mem_range.mp hj; omega)]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set C : ℝ := (4 : ℝ) ^ κ * ((κ : ℝ) + 1) ^ (2 * κ)
  set ε' : ℝ := ε / (2 * C)
  obtain ⟨δ₀, _, hbound⟩ := Metric.eventually_nhds_iff.mp (hf_o.bound (by positivity : 0 < ε'))
  set δ : ℝ := δ₀ / ((κ : ℝ) + 1)
  refine ⟨δ, by positivity, fun {h} hh0 hh_dist ↦ ?_⟩
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh_dist
  have hR_bound : |(centralDiff h)^[κ] R 0| ≤
      (4 : ℝ) ^ κ * (ε' * (((κ : ℝ) + 1) * |h|) ^ (2 * κ)) := by
    refine iterated_centralDiff_bound κ h R 0 _ fun j hj ↦ ?_
    have hj_abs : |(j : ℝ)| ≤ κ := by exact_mod_cast hj
    have hjh_dist : dist (0 + (j : ℝ) * h) 0 < δ₀ := by
      rw [zero_add, Real.dist_eq, sub_zero, abs_mul]
      calc |(j : ℝ)| * |h| ≤ (κ : ℝ) * |h| := by gcongr
        _ < ((κ : ℝ) + 1) * δ := by nlinarith [abs_nonneg h]
        _ = δ₀ := by dsimp [δ]; field_simp [(by positivity : (κ : ℝ) + 1 ≠ 0)]
    have hR_pt := hbound hjh_dist
    simp only [Real.norm_eq_abs, abs_pow, zero_add] at hR_pt ⊢
    exact hR_pt.trans (by
      have hjh_le : |(j : ℝ) * h| ≤ ((κ : ℝ) + 1) * |h| := by
        rw [abs_mul]; nlinarith [abs_nonneg h]
      gcongr)
  have hrew : (h ^ (2 * κ))⁻¹ * (centralDiff h)^[κ] f 0 - iteratedDeriv (2 * κ) f 0 =
      (h ^ (2 * κ))⁻¹ * (centralDiff h)^[κ] R 0 := by
    nth_rw 1 [show f = fun x ↦ P x + R x from funext fun x ↦ by dsimp [R]; ring]
    rw [iterated_centralDiff_add]
    dsimp only
    rw [hP_eval h]
    field_simp [pow_ne_zero (2 * κ) hh0]; ring
  rw [Real.dist_eq, hrew, abs_mul, abs_inv, abs_pow]
  have hpow_pos : 0 < |h| ^ (2 * κ) := pow_pos (abs_pos.mpr hh0) _
  calc (|h| ^ (2 * κ))⁻¹ * |(centralDiff h)^[κ] R 0|
      ≤ (|h| ^ (2 * κ))⁻¹ * ((4 : ℝ) ^ κ * (ε' * (((κ : ℝ) + 1) * |h|) ^ (2 * κ))) := by gcongr
    _ = ε / 2 := by rw [mul_pow]; dsimp [ε', C]; field_simp [hpow_pos.ne']
    _ < ε := half_lt_self hε

private lemma memLp_id_two_mul_iff_integrable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (κ : ℕ) :
    MemLp (id : E → E) ((2 * κ : ℕ) : ℝ≥0∞) μ ↔ Integrable (fun ω : E ↦ ‖ω‖ ^ (2 * κ)) μ := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    rw [mul_zero, Nat.cast_zero, memLp_zero_iff]
    exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨aestronglyMeasurable_id, measure_lt_top μ _⟩⟩
  · have hp0 : ((2 * κ : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * κ ≠ 0)
    have hp_top : ((2 * κ : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine ⟨fun h ↦ h.integrable_norm_pow (by omega), fun hint ↦ ?_⟩
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top aestronglyMeasurable_id]
    simp only [ENNReal.toReal_natCast, id_eq]
    have heq : (fun ω : E ↦ ‖ω‖ₑ ^ ((2 * κ : ℕ) : ℝ)) = fun ω : E ↦ ‖‖ω‖ ^ (2 * κ)‖ₑ := by
      ext ω
      rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (norm_nonneg ω) _)]
    rw [heq]; exact hint.hasFiniteIntegral

private lemma re_charFun_eq_integral_cos {ν : Measure ℝ} [IsFiniteMeasure ν] (t : ℝ) :
    (charFun ν t).re = ∫ y : ℝ, Real.cos (t * y) ∂ν := by
  rw [charFun_apply_real]
  have hint : Integrable (fun y : ℝ ↦ Complex.exp ((t * y : ℝ) * Complex.I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I) ∂ν).re =
      ∫ y : ℝ, (Complex.exp ((t * y : ℝ) * Complex.I)).re ∂ν := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; rfl
  have heq : (∫ y : ℝ, Complex.exp (↑t * ↑y * Complex.I) ∂ν).re =
      (∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I) ∂ν).re := by
    congr 2; ext y; push_cast; rfl
  rw [heq, hre]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [Complex.exp_ofReal_mul_I_re])

/-- **1D characteristic-function moment criterion (integrable power form)**: for any finite Borel
measure `ν` on `ℝ` and `κ : ℕ`, `t ↦ (charFun ν t).re` is `2 * κ`-times pointwise differentiable
at `0` iff `y ↦ y ^ (2 * κ)` is `ν`-integrable. -/
theorem iteratedDifferentiableAt_re_charFun_zero_iff_integrable (ν : Measure ℝ)
    [IsFiniteMeasure ν] (κ : ℕ) :
    IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ (charFun ν t).re) 0 ↔
      Integrable (fun y : ℝ ↦ y ^ (2 * κ)) ν := by
  by_cases hκ0 : κ = 0
  · subst hκ0; simp
  · have hκ : 1 ≤ κ := Nat.pos_of_ne_zero hκ0
    constructor
    · intro hf
      let φ : ℝ → ℝ := fun t ↦ (charFun ν t).re
      set L : ℝ := (-1 : ℝ) ^ κ * iteratedDeriv (2 * κ) φ 0
      let h_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hh_pos : ∀ n : ℕ, 0 < h_seq n := fun n ↦ by positivity
      have hh_tend : Tendsto h_seq atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [h_seq])
          (Eventually.of_forall fun n ↦ (hh_pos n).ne')
      have hsin_eq : ∀ (n : ℕ) (y : ℝ),
          2 * Real.sin (h_seq n * y / 2) / h_seq n = y * Real.sinc (h_seq n * y / 2) := fun n y ↦ by
        by_cases hy : y = 0
        · subst hy; simp
        · rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero (hh_pos n).ne' hy) two_ne_zero)]
          field_simp [(hh_pos n).ne', hy]
      have hseq_lim : Tendsto
          (fun n : ℕ ↦ ∫ y : ℝ, (y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ) ∂ν) atTop (𝓝 L) := by
        refine (((tendsto_iterated_centralDiff_zero hκ hf).const_mul ((-1 : ℝ) ^ κ)).comp
          hh_tend).congr fun n ↦ ?_
        have hcos_int : ∀ t : ℝ, Integrable (fun y : ℝ ↦ Real.cos (t * y)) ν := fun t ↦
          (integrable_const (1 : ℝ)).mono' (by fun_prop)
            (Eventually.of_forall fun y ↦ by simpa using Real.abs_cos_le_one (t * y))
        rw [Function.comp_apply, show (fun t : ℝ ↦ (charFun ν t).re) =
            fun t ↦ ∫ y : ℝ, Real.cos (t * y) ∂ν from funext re_charFun_eq_integral_cos,
          iterated_centralDiff_integral κ (h_seq n) (fun t y ↦ Real.cos (t * y)) hcos_int 0,
          ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        have hpow_eq : (h_seq n ^ (2 * κ))⁻¹ * (4 * Real.sin (h_seq n * y / 2) ^ 2) ^ κ =
            (2 * Real.sin (h_seq n * y / 2) / h_seq n) ^ (2 * κ) := by
          rw [div_pow, div_eq_inv_mul ((2 * Real.sin (h_seq n * y / 2)) ^ (2 * κ))]
          congr 1; rw [pow_mul]; congr 1; ring
        dsimp only
        rw [← hsin_eq n y, ← hpow_eq, ← iterated_centralDiff_cos_zero κ (h_seq n) y]; ring
      have hint_gn : ∀ n : ℕ,
          Integrable (fun y : ℝ ↦ (y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ)) ν := fun n ↦ by
        refine (integrable_const ((h_seq n ^ (2 * κ))⁻¹ * (4 : ℝ) ^ κ)).mono' (by fun_prop)
          (Eventually.of_forall fun y ↦ ?_)
        rw [← hsin_eq n y, Real.norm_of_nonneg (by rw [pow_mul]; positivity), div_pow,
          div_eq_inv_mul, pow_mul (2 * Real.sin _), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        gcongr; nlinarith [Real.sin_sq_le_one (h_seq n * y / 2)]
      have hL_nn : 0 ≤ L := ge_of_tendsto hseq_lim
        (Eventually.of_forall fun n ↦ integral_nonneg fun y ↦ by rw [pow_mul]; positivity)
      have hlint_lim : Tendsto
          (fun n : ℕ ↦ ∫⁻ y : ℝ, ENNReal.ofReal ((y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ)) ∂ν)
          atTop (𝓝 (ENNReal.ofReal L)) :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hseq_lim).congr fun n ↦ by
          dsimp only [Function.comp_apply]
          exact ofReal_integral_eq_lintegral_ofReal (hint_gn n)
            (Eventually.of_forall fun y ↦ show 0 ≤ (y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ)
              from by rw [pow_mul]; positivity)
      have hpt_lim : ∀ y : ℝ,
          Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ)))
            atTop (𝓝 (ENNReal.ofReal (y ^ (2 * κ)))) := fun y ↦ by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have harg : Tendsto (fun n : ℕ ↦ h_seq n * y / 2) atTop (𝓝 0) := by
          simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by
            simp [h_seq]).mul_const y).div_const 2
        have hsinc : Tendsto (fun n : ℕ ↦ Real.sinc (h_seq n * y / 2)) atTop (𝓝 1) := by
          simpa [Function.comp_def, Real.sinc_zero] using
            Real.continuous_sinc.continuousAt.tendsto.comp harg
        simpa using (hsinc.const_mul y).pow (2 * κ)
      have hfatou : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ (2 * κ)) ∂ν ≤ ENNReal.ofReal L := by
        rw [show (fun y : ℝ ↦ ENNReal.ofReal (y ^ (2 * κ))) =
            fun y ↦ atTop.liminf
              (fun n ↦ ENNReal.ofReal ((y * Real.sinc (h_seq n * y / 2)) ^ (2 * κ))) from
            funext fun y ↦ (hpt_lim y).liminf_eq.symm]
        exact (lintegral_liminf_le' fun n ↦
          (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable).trans_eq
            hlint_lim.liminf_eq
      refine ⟨(by fun_prop : Continuous (fun y : ℝ ↦ y ^ (2 * κ))).aestronglyMeasurable, ?_⟩
      dsimp only [HasFiniteIntegral]
      rw [show (fun y : ℝ ↦ ‖y ^ (2 * κ)‖ₑ) = fun y : ℝ ↦ ENNReal.ofReal (y ^ (2 * κ)) from
        funext fun y ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top
    · intro hint
      have hmem : MemLp (id : ℝ → ℝ) ((2 * κ : ℕ) : ℝ≥0∞) ν :=
        (memLp_id_two_mul_iff_integrable ν κ).mpr
          (hint.congr (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]))
      exact (Complex.reCLM.contDiff.comp
        (contDiff_charFun hmem)).contDiffAt.iteratedDifferentiableAt

/-- **1D characteristic-function moment criterion (`MemLp` form)**: for any finite Borel measure
`ν` on `ℝ` and `κ : ℕ`, `t ↦ (charFun ν t).re` is `2 * κ`-times pointwise differentiable at `0`
iff `MemLp id (2 * κ) ν`. -/
theorem iteratedDifferentiableAt_re_charFun_zero_iff_memLp (ν : Measure ℝ)
    [IsFiniteMeasure ν] (κ : ℕ) :
    IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ (charFun ν t).re) 0 ↔
      MemLp (id : ℝ → ℝ) ((2 * κ : ℕ) : ℝ≥0∞) ν := by
  rw [iteratedDifferentiableAt_re_charFun_zero_iff_integrable ν κ,
    memLp_id_two_mul_iff_integrable ν κ]
  exact ⟨fun h ↦ h.congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]),
    fun h ↦ h.congr (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs])⟩

/-- If `t ↦ (charFun ν t).re` is `2 * κ`-times pointwise differentiable at `0`, then it is globally
`C^{2κ}` on `ℝ`. -/
theorem contDiff_re_charFun_of_iteratedDifferentiableAt_zero (ν : Measure ℝ)
    [IsFiniteMeasure ν] {κ : ℕ}
    (hf : IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ (charFun ν t).re) 0) :
    ContDiff ℝ (2 * κ) (fun t : ℝ ↦ (charFun ν t).re) :=
  Complex.reCLM.contDiff.comp
    (contDiff_charFun ((iteratedDifferentiableAt_re_charFun_zero_iff_memLp ν κ).mp hf))

section BochnerMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Directional Bochner spectral moment criterion**: if `C : E → ℝ` is continuous and
`(fun x ↦ (C x : ℂ))` is positive definite (`TauCeti.IsPositiveDefiniteSub`), then for any
direction `u : E`, `t ↦ C (t • u)` is `2 * κ`-times differentiable at `0` iff
`ω ↦ ⟪u, ω⟫_ℝ ^ (2 * κ)` is integrable under the representing Bochner measure. -/
theorem iteratedDifferentiableAt_dir_bochner_iff {C : E → ℝ} (hC_cont : Continuous C)
    (hC_pd : TauCeti.IsPositiveDefiniteSub (fun x ↦ (C x : ℂ))) (κ : ℕ) (u : E) :
    IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ C (t • u)) 0 ↔
      Integrable (fun ω : E ↦ ⟪u, ω⟫_ℝ ^ (2 * κ))
        (TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))) := by
  let μ : Measure E := TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))
  let L : E → ℝ := fun ω ↦ (-2 * Real.pi) * ⟪u, ω⟫_ℝ
  let ν : Measure ℝ := μ.map L
  have hL_meas : Measurable L := by fun_prop
  have hchar_eq : (fun t : ℝ ↦ (charFun ν t).re) = fun t : ℝ ↦ C (t • u) := by
    ext t
    rw [charFun_apply_real, integral_map hL_meas.aemeasurable (by fun_prop)]
    have hrep := TauCeti.integral_fourierAtom_bochnerMeasure
      (Complex.continuous_ofReal.comp hC_cont) hC_pd (t • u)
    dsimp only [Function.comp_apply] at hrep
    rw [TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, charFun_apply] at hrep
    have harg : (fun ω : E ↦ Complex.exp ((t * L ω : ℝ) * Complex.I)) =
        fun ω : E ↦ Complex.exp ((⟪ω, (-2 * Real.pi) • (t • u)⟫_ℝ : ℝ) * Complex.I) := by
      ext ω; congr 2; dsimp [L]; rw [inner_smul_right, inner_smul_right, real_inner_comm]
      push_cast; ring
    have heq_int : ∫ ω : E, Complex.exp (↑t * ↑(L ω) * Complex.I) ∂μ =
        ∫ ω : E, Complex.exp ((t * L ω : ℝ) * Complex.I) ∂μ := by
      congr 1; ext ω; push_cast; rfl
    have hrep' : ∫ ω : E, Complex.exp ((⟪ω, (-2 * Real.pi) • (t • u)⟫_ℝ : ℝ) * Complex.I) ∂μ =
        (C (t • u) : ℂ) := hrep
    rw [heq_int, harg, hrep', Complex.ofReal_re]
  rw [← hchar_eq, iteratedDifferentiableAt_re_charFun_zero_iff_integrable ν κ,
    integrable_map_measure (by fun_prop) hL_meas.aemeasurable]
  have hconst_ne : (-2 * Real.pi) ^ (2 * κ) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hLpow : (fun y : ℝ ↦ y ^ (2 * κ)) ∘ L =
      fun ω : E ↦ (-2 * Real.pi) ^ (2 * κ) * ⟪u, ω⟫_ℝ ^ (2 * κ) :=
    funext fun ω ↦ by dsimp only [Function.comp_apply, L]; rw [mul_pow]
  rw [hLpow]
  exact ⟨fun h ↦ by simpa [hconst_ne] using h.const_mul ((-2 * Real.pi) ^ (2 * κ))⁻¹,
    fun h ↦ h.const_mul ((-2 * Real.pi) ^ (2 * κ))⟩

/-- **Global Bochner spectral moment criterion**: for continuous positive definite `C : E → ℝ` on
finite-dimensional `E`, `t ↦ C (t • u)` is `2 * κ`-times differentiable at `0` for all `u : E` iff
`ω ↦ ‖ω‖ ^ (2 * κ)` is integrable under the representing Bochner measure. -/
theorem forall_iteratedDifferentiableAt_bochner_iff {C : E → ℝ} (hC_cont : Continuous C)
    (hC_pd : TauCeti.IsPositiveDefiniteSub (fun x ↦ (C x : ℂ))) (κ : ℕ) :
    (∀ u : E, IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ C (t • u)) 0) ↔
      Integrable (fun ω : E ↦ ‖ω‖ ^ (2 * κ))
        (TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))) := by
  let μ : Measure E := TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))
  simp_rw [iteratedDifferentiableAt_dir_bochner_iff hC_cont hC_pd κ]
  constructor
  · intro hall
    by_cases hd : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hd
      rw [show (fun ω : E ↦ ‖ω‖ ^ (2 * κ)) = fun _ ↦ (0 : ℝ) ^ (2 * κ) from funext fun ω ↦ by
        rw [Subsingleton.elim ω 0, norm_zero]]
      exact integrable_const _
    · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
      let d := Module.finrank ℝ E; let b := stdOrthonormalBasis ℝ E
      refine ((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hall (b i)).const_mul
        ((d : ℝ) ^ κ)).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_mul,
        show ‖ω‖ ^ 2 = ∑ i : Fin d, ⟪b i, ω⟫_ℝ ^ 2 from by
          simpa [sq] using (b.sum_sq_norm_inner_right ω).symm]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin d ↦ ⟪b i, ω⟫_ℝ ^ 2) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
      have hsum_le : ∑ i : Fin d, ⟪b i, ω⟫_ℝ ^ 2 ≤ (d : ℝ) * ⟪b i₀, ω⟫_ℝ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ _)).trans_eq (by simp [d])
      calc (∑ i : Fin d, ⟪b i, ω⟫_ℝ ^ 2) ^ κ
          ≤ ((d : ℝ) * ⟪b i₀, ω⟫_ℝ ^ 2) ^ κ :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le κ
        _ = (d : ℝ) ^ κ * ⟪b i₀, ω⟫_ℝ ^ (2 * κ) := by rw [mul_pow, ← pow_mul]
        _ ≤ (d : ℝ) ^ κ * ∑ i : Fin d, ⟪b i, ω⟫_ℝ ^ (2 * κ) := by
            gcongr
            exact Finset.single_le_sum (f := fun i : Fin d ↦ ⟪b i, ω⟫_ℝ ^ (2 * κ))
              (fun i _ ↦ show (0 : ℝ) ≤ ⟪b i, ω⟫_ℝ ^ (2 * κ) from by rw [pow_mul]; positivity)
              (Finset.mem_univ i₀)
  · intro hnorm u
    refine (hnorm.const_mul (‖u‖ ^ (2 * κ))).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity), ← mul_pow]
    calc ⟪u, ω⟫_ℝ ^ (2 * κ) = (⟪u, ω⟫_ℝ ^ 2) ^ κ := pow_mul _ 2 κ
      _ = (|⟪u, ω⟫_ℝ| ^ 2) ^ κ := by rw [sq_abs]
      _ = |⟪u, ω⟫_ℝ| ^ (2 * κ) := (pow_mul _ 2 κ).symm
      _ ≤ (‖u‖ * ‖ω‖) ^ (2 * κ) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u ω) _

/-- If `C : E → ℝ` is continuous and positive definite on finite-dimensional `E` and
`t ↦ C (t • u)` is `2 * κ`-times differentiable at `0` for all `u`, then `C` is globally `C^{2κ}`
on `E`. -/
theorem contDiff_of_forall_iteratedDifferentiableAt_bochner {C : E → ℝ} (hC_cont : Continuous C)
    (hC_pd : TauCeti.IsPositiveDefiniteSub (fun x ↦ (C x : ℂ))) {κ : ℕ}
    (h : ∀ u : E, IteratedDifferentiableAt ℝ (2 * κ) (fun t : ℝ ↦ C (t • u)) 0) :
    ContDiff ℝ (2 * κ) C := by
  let μ : Measure E := TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))
  have hmem : MemLp (id : E → E) ((2 * κ : ℕ) : ℝ≥0∞) μ :=
    (memLp_id_two_mul_iff_integrable μ κ).mpr
      ((forall_iteratedDifferentiableAt_bochner_iff hC_cont hC_pd κ).mp h)
  have hC_eq : C = fun x : E ↦ (charFun μ ((-2 * Real.pi) • x)).re := by
    ext x
    have hrep := TauCeti.integral_fourierAtom_bochnerMeasure
      (Complex.continuous_ofReal.comp hC_cont) hC_pd x
    dsimp only [Function.comp_apply] at hrep
    rw [TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul] at hrep
    have hrep' : charFun μ ((-2 * Real.pi) • x) = (C x : ℂ) := hrep
    rw [hrep', Complex.ofReal_re]
  rw [hC_eq]
  exact Complex.reCLM.contDiff.comp
    ((contDiff_charFun hmem).comp (contDiff_const.smul contDiff_id))

/-- **Bochner directional mean-square differentiability criterion**: for a square-integrable
random field `Z : E → Ω → ℝ` with constant mean `m` and continuous positive-definite stationary
covariance `C`, `Z` is `κ`-times mean-square differentiable at `x₀` along `u` iff
`ω ↦ ⟪u, ω⟫_ℝ ^ (2 * κ)` is integrable against the Bochner spectral measure of `C`. -/
theorem isMeanSquareDifferentiableAlongAt_iff_bochner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ} (hm : ∀ x, ∫ ω, Z x ω ∂P = m)
    {C : E → ℝ} (hcov : ∀ x y, cov[Z x, Z y; P] = C (x - y))
    (hC_cont : Continuous C) (hC_pd : TauCeti.IsPositiveDefiniteSub (fun x ↦ (C x : ℂ)))
    (x₀ u : E) :
    IsMeanSquareDifferentiableAlongAt P Z κ x₀ u ↔
      Integrable (fun ω : E ↦ ⟪u, ω⟫_ℝ ^ (2 * κ))
        (TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))) := by
  rw [isMeanSquareDifferentiableAlongAt_iff_covariance hZ hm hcov,
    iteratedDifferentiableAt_dir_bochner_iff hC_cont hC_pd κ u]

/-- **Bochner global mean-square differentiability criterion**: `Z` is globally `κ`-times
mean-square differentiable iff `ω ↦ ‖ω‖ ^ (2 * κ)` is integrable against the Bochner spectral
measure of `C`. -/
theorem isMeanSquareDifferentiable_iff_bochner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : E → Ω → ℝ} {κ : ℕ}
    (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ} (hm : ∀ x, ∫ ω, Z x ω ∂P = m)
    {C : E → ℝ} (hcov : ∀ x y, cov[Z x, Z y; P] = C (x - y))
    (hC_cont : Continuous C) (hC_pd : TauCeti.IsPositiveDefiniteSub (fun x ↦ (C x : ℂ))) :
    IsMeanSquareDifferentiable P Z κ ↔
      Integrable (fun ω : E ↦ ‖ω‖ ^ (2 * κ))
        (TauCeti.bochnerMeasure (fun x ↦ (C x : ℂ))) := by
  rw [isMeanSquareDifferentiable_iff_covariance hZ hm hcov,
    forall_iteratedDifferentiableAt_bochner_iff hC_cont hC_pd κ]

end BochnerMoments

end BochnerMomentsSection

/-! ### 2. Gaussian Scale-Mixture Covariance Kernels and Spectral Moment Criterion -/

section GaussianMixtures

private lemma isCovarianceKernel_of_isPositiveDefiniteSub {E : Type*} [AddCommGroup E]
    {C : E → ℝ} (hpd : TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (C h : ℂ))) :
    IsCovarianceKernel (fun x y : E ↦ C (x - y)) := by
  rw [isCovarianceKernel_iff]
  intro I
  have hpsd_sub : (Matrix.of fun i j : I ↦ (C (i.val - j.val) : ℂ)).PosSemidef :=
    hpd.posSemidef.submatrix (fun i : I ↦ i.val)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij := hpsd_sub.isHermitian.apply j i
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]
      at hij ⊢
    exact Complex.ofReal_injective hij.symm
  · have hnonneg := (Complex.nonneg_iff.mp
      (hpsd_sub.dotProduct_mulVec_nonneg (fun i : I ↦ (x i : ℂ)))).1
    have hre_eq : (star (fun i : I ↦ (x i : ℂ)) ⬝ᵥ
        ((Matrix.of fun i j : I ↦ (C (i.val - j.val) : ℂ)).mulVec (fun i : I ↦ (x i : ℂ)))).re =
        star x ⬝ᵥ ((Matrix.of fun i j : I ↦ C (i.val - j.val)).mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    linarith

/-- Radial Gaussian scale-mixture profile `φ_g(r) = ∫ u in Ioi 0, exp (-u * r ^ 2) * g u`. -/
def gaussianMixtureProfile (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u * r ^ 2) * g u

/-- Definitional expansion of `gaussianMixtureProfile`. -/
theorem gaussianMixtureProfile_def (g : ℝ → ℝ) (r : ℝ) :
    gaussianMixtureProfile g r = ∫ u in Ioi (0 : ℝ), Real.exp (-u * r ^ 2) * g u := by rfl

/-- `gaussianMixtureProfile` is even in `r`. -/
@[simp, grind =]
theorem gaussianMixtureProfile_neg (g : ℝ → ℝ) (r : ℝ) :
    gaussianMixtureProfile g (-r) = gaussianMixtureProfile g r := by
  simp [gaussianMixtureProfile_def]

/-- Continuity of `gaussianMixtureProfile g` when `g` is integrable on `Ioi 0`. -/
theorem continuous_gaussianMixtureProfile {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Continuous (gaussianMixtureProfile g) := by
  refine continuous_of_dominated (bound := fun u ↦ ‖g u‖) ?_ ?_ hg.norm ?_
  · exact fun r ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  · intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hexp_le : Real.exp (-u * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg r]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
  · exact Eventually.of_forall fun u ↦ by fun_prop

/-- Isotropic Gaussian scale-mixture covariance kernel on any normed additive group `E`:
`K_g(h) = ∫ u in Ioi 0, exp (-u * ‖h‖ ^ 2) * g u`. -/
def gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E] (g : ℝ → ℝ) (h : E) : ℝ :=
  gaussianMixtureProfile g ‖h‖

/-- Definitional expansion of `gaussianMixtureKernel`. -/
theorem gaussianMixtureKernel_def {E : Type*} [NormedAddCommGroup E] (g : ℝ → ℝ) (h : E) :
    gaussianMixtureKernel g h = ∫ u in Ioi (0 : ℝ), Real.exp (-u * ‖h‖ ^ 2) * g u := by rfl

/-- Identification of `gaussianMixtureKernel g h` with `gaussianMixtureProfile g ‖h‖`. -/
@[simp, grind =]
theorem gaussianMixtureKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (g : ℝ → ℝ) (h : E) :
    gaussianMixtureKernel g h = gaussianMixtureProfile g ‖h‖ := by rfl

/-- Continuity of `gaussianMixtureKernel g` on any normed additive group `E`. -/
theorem continuous_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E] {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) :
    Continuous (gaussianMixtureKernel g : E → ℝ) :=
  (continuous_gaussianMixtureProfile hg).comp continuous_norm

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `gaussianMixtureKernel g` on any
real inner-product space `E` when `g ≥ 0` is integrable on `Ioi 0`. -/
theorem isPositiveDefiniteSub_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → ℝ} (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int : IntegrableOn g (Ioi 0)) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (gaussianMixtureKernel g h : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hint_pair : ∀ i j : Fin n, IntegrableOn
      (fun u : ℝ ↦ c i * conj (c j) *
        (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ))) (Ioi 0) := fun i j ↦ by
    have hg_c : IntegrableOn (fun u : ℝ ↦ (g u : ℂ)) (Ioi 0) := hg_int.ofReal
    have hm : AEStronglyMeasurable (fun u : ℝ ↦ c i * conj (c j) *
          (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)))
        (volume.restrict (Ioi 0)) := by
      have hc1 : Continuous fun u : ℝ ↦ (Real.exp (-(u * ‖v i - v j‖ ^ 2)) : ℂ) :=
        Complex.continuous_ofReal.comp (by fun_prop)
      exact ((hc1.aestronglyMeasurable.const_mul (c i * conj (c j))).mul
        hg_c.aestronglyMeasurable).congr (Eventually.of_forall fun u ↦ by
          dsimp only [Pi.mul_apply]
          rw [Complex.ofReal_exp]; simp [mul_assoc])
    refine (hg_c.norm.const_mul ‖c i * conj (c j)‖).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hexp_le : Real.exp (-(u * ‖v i - v j‖ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖v i - v j‖]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    calc ‖c i‖ * (‖conj (c j)‖ * (Real.exp (-(u * ‖v i - v j‖ ^ 2)) * ‖g u‖))
        ≤ ‖c i‖ * (‖conj (c j)‖ * (1 * ‖g u‖)) := by gcongr
      _ = ‖c i‖ * (‖conj (c j)‖ * ‖g u‖) := by ring
  have hker : ∀ h : E, (gaussianMixtureKernel g h : ℂ) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(u * ‖h‖ ^ 2 : ℝ)) * (g u : ℂ) := fun h ↦ by
    rw [gaussianMixtureKernel_def, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [Complex.ofReal_exp, neg_mul]
  have hterm : ∀ i j : Fin n,
      c i * conj (c j) * (gaussianMixtureKernel g (v i - v j) : ℂ) =
        ∫ u in Ioi (0 : ℝ), c i * conj (c j) *
          (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)) := fun i j ↦ by
    rw [hker (v i - v j), integral_const_mul]
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * (gaussianMixtureKernel g (v i - v j) : ℂ) =
      ∫ u in Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)) := by
    simp_rw [hterm]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, ∫ u in Ioi (0 : ℝ),
          c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ))) =
        ∫ u in Ioi (0 : ℝ), ∑ j : Fin n,
          c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)) :=
      fun i ↦ (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
    simp_rw [hinner]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
  have hpt : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)) := fun u hu ↦ by
    have hpsd := (TauCeti.posSemidef_iff_finite_sum.mp
      (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := E) hu.le)).2 v (fun i ↦ conj (c i))
    have hrew : (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ))) =
        (∑ i : Fin n, ∑ j : Fin n,
          star (conj (c i)) * Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * conj (c j)) *
          (g u : ℂ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.star_def, mul_assoc, mul_left_comm, mul_comm]
    rw [hrew]
    exact mul_nonneg hpsd (Complex.nonneg_iff.mpr ⟨hg_nn u hu, rfl⟩)
  have hre : ∫ u in Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) * (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), (∑ i : Fin n, ∑ j : Fin n,
        c i * conj (c j) *
          (Complex.exp (-(u * ‖v i - v j‖ ^ 2 : ℝ)) * (g u : ℂ))).re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      Complex.ext rfl (Complex.nonneg_iff.mp (hpt u hu)).2.symm
  rw [hsum_eq, hre]
  exact Complex.nonneg_iff.mpr ⟨setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    (Complex.nonneg_iff.mp (hpt u hu)).1, rfl⟩

/-- `gaussianMixtureKernel g (x - y)` is a valid `IsCovarianceKernel` on any real inner-product
space `E` when `g ≥ 0` is integrable on `Ioi 0`. -/
theorem isCovarianceKernel_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → ℝ} (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int : IntegrableOn g (Ioi 0)) :
    IsCovarianceKernel (fun x y : E ↦ gaussianMixtureKernel g (x - y)) :=
  isCovarianceKernel_of_isPositiveDefiniteSub
    (isPositiveDefiniteSub_gaussianMixtureKernel hg_nn hg_int)

private lemma gaussianMixture_subordination_measure {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hg_int : IntegrableOn g (Ioi 0)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ r : ℝ, (charFun μ r).re = gaussianMixtureProfile g r) ∧
      ∀ κ : ℕ, Integrable (fun y : ℝ ↦ y ^ (2 * κ)) μ ↔
        IntegrableOn (fun u : ℝ ↦ u ^ κ * g u) (Ioi 0) := by
  let g₀ : ℝ → ℝ := fun u ↦ max 0 (hg_int.aestronglyMeasurable.mk g u)
  have hg₀_meas : Measurable g₀ :=
    measurable_const.max hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_nn : ∀ u : ℝ, 0 ≤ g₀ u := fun u ↦ le_max_left 0 _
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Ioi]
      with u hmk hu
    dsimp only [g₀]; rw [← hmk, max_eq_right (hg_nn u hu)]
  let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (g₀ u))
  have hν_univ : ν Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_congr_ae (hg₀_ae.mono fun u hu ↦ by rw [hu]),
      ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ν := ⟨hν_univ⟩
  let T : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (2 * p.1) * p.2
  have hT_meas : Measurable T := by fun_prop
  let μ : Measure ℝ := (ν.prod (stdGaussian ℝ)).map T
  have hν_pos : ∀ᵐ u ∂ν, 0 < u :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  refine ⟨μ, inferInstance, fun r ↦ ?_, fun κ ↦ ?_⟩
  · rw [re_charFun_eq_integral_cos, integral_map hT_meas.aemeasurable (by fun_prop)]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Real.cos (r * T p)) (ν.prod (stdGaussian ℝ)) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Eventually.of_forall fun p ↦ by simpa using Real.abs_cos_le_one _)
    rw [integral_prod _ hprod_int]
    have hinner : (fun u : ℝ ↦ ∫ ω : ℝ, Real.cos (r * (Real.sqrt (2 * u) * ω)) ∂stdGaussian ℝ) =ᵐ[ν]
        fun u : ℝ ↦ Real.exp (-u * r ^ 2) := by
      filter_upwards [hν_pos] with u hu
      have hc := TauCeti.charFun_stdGaussian_sqrt_smul (V := ℝ) hu.le r
      rw [charFun_apply] at hc
      have hint : Integrable (fun ω : ℝ ↦
          Complex.exp ((⟪ω, Real.sqrt (2 * u) • r⟫_ℝ : ℝ) * Complex.I)) (stdGaussian ℝ) :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop)
          (Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      have hre_lhs : (∫ ω : ℝ, Complex.exp ((⟪ω, Real.sqrt (2 * u) • r⟫_ℝ : ℝ) * Complex.I)
          ∂stdGaussian ℝ).re = ∫ ω : ℝ, Real.cos (r * (Real.sqrt (2 * u) * ω)) ∂stdGaussian ℝ := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        change (Complex.exp ((⟪ω, Real.sqrt (2 * u) • r⟫_ℝ : ℝ) * Complex.I)).re = _
        rw [Complex.exp_ofReal_mul_I_re]
        congr 1
        simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
      have hre_rhs : (Complex.exp (-(u * ‖r‖ ^ 2 : ℝ))).re = Real.exp (-u * r ^ 2) := by
        rw [Real.norm_eq_abs, sq_abs, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
          Complex.ofReal_re, neg_mul]
      rw [← hre_lhs, ← hre_rhs]
      exact congrArg Complex.re hc
    rw [integral_congr_ae hinner]
    have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-u * r ^ 2)) ν :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (hν_pos.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [sq_nonneg r])
    have hexp_int_Ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * g u) (Ioi 0) :=
      hg_int.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        hg_int.aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])))
    have hnn_int : 0 ≤ gaussianMixtureProfile g r :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (Real.exp_pos _).le (hg_nn u hu)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
      (by fun_prop), lintegral_withDensity_eq_lintegral_mul₀ hg₀_meas.ennreal_ofReal.aemeasurable
        (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
    have hlint_eq :
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g₀ u) * ENNReal.ofReal (Real.exp (-u * r ^ 2)) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * r ^ 2) * g u) := by
      refine lintegral_congr_ae (hg₀_ae.mono fun u hu ↦ ?_)
      dsimp only [Pi.mul_apply] at hu ⊢
      rw [← ENNReal.ofReal_mul (hg₀_nn u), mul_comm, hu]
    simp_rw [Pi.mul_apply]
    rw [hlint_eq,
      ← ofReal_integral_eq_lintegral_ofReal hexp_int_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (hg_nn u hu)),
      ← gaussianMixtureProfile_def, ENNReal.toReal_ofReal hnn_int]
  · have hG_mem : MemLp (id : ℝ → ℝ) ((2 * κ : ℕ) : ℝ≥0∞) (stdGaussian ℝ) :=
      IsGaussian.memLp_id (stdGaussian ℝ) ((2 * κ : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top (2 * κ))
    have hG_int : Integrable (fun ω : ℝ ↦ ω ^ (2 * κ)) (stdGaussian ℝ) :=
      ((memLp_id_two_mul_iff_integrable (stdGaussian ℝ) κ).mp hG_mem).congr
        (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul])
    have hG_pos : 0 < ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * κ)) ∂stdGaussian ℝ := by
      by_contra h0
      have h0' : ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * κ)) ∂stdGaussian ℝ = 0 :=
        le_antisymm (not_lt.mp h0) bot_le
      have hint0 : ∫ ω : ℝ, ω ^ (2 * κ) ∂stdGaussian ℝ = 0 := by
        rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦
          show (0 : ℝ) ≤ ω ^ (2 * κ) from by rw [pow_mul]; positivity) hG_int]
        have hae := (lintegral_eq_zero_iff (Measurable.ennreal_ofReal (by fun_prop))).mp h0'
        exact hae.mono fun ω hω ↦ le_antisymm
          (ENNReal.ofReal_eq_zero.mp (by simpa using hω)) (by dsimp only; rw [pow_mul]; positivity)
      have hae0 : (fun ω : ℝ ↦ ω ^ (2 * κ)) =ᵐ[stdGaussian ℝ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦
          show (0 : ℝ) ≤ ω ^ (2 * κ) from by rw [pow_mul]; positivity) hG_int).mp hint0
      rcases eq_or_ne κ 0 with rfl | hκ0
      · have : (1 : ℝ) = 0 := by
          obtain ⟨ω, hω⟩ := hae0.exists
          simp at hω
        norm_num at this
      · have hid0 : (fun ω : ℝ ↦ ω) =ᵐ[stdGaussian ℝ] 0 := hae0.mono fun ω hω ↦
          (pow_eq_zero_iff (by omega : 2 * κ ≠ 0)).mp hω
        have hcf : charFun (stdGaussian ℝ) 1 = 1 := by
          rw [charFun_apply]
          have heq : (fun ω : ℝ ↦ Complex.exp ((⟪ω, (1 : ℝ)⟫_ℝ : ℝ) * Complex.I)) =ᵐ[stdGaussian ℝ]
              fun _ ↦ (1 : ℂ) := hid0.mono fun ω hω ↦ by simp [hω]
          rw [integral_congr_ae heq]
          simp
        rw [charFun_stdGaussian] at hcf
        have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hcf
        norm_num at hnorm
        rw [show -(1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
        linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]
    have hG_lt : ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * κ)) ∂stdGaussian ℝ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hG_int
        (Eventually.of_forall fun ω ↦ show (0 : ℝ) ≤ ω ^ (2 * κ) from by rw [pow_mul]; positivity)]
      exact ENNReal.ofReal_lt_top
    have hI_eq : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ (2 * κ)) ∂μ =
        (ENNReal.ofReal ((2 : ℝ) ^ κ) *
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ κ * g u)) *
          ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ (2 * κ)) ∂stdGaussian ℝ := by
      rw [lintegral_map (Measurable.ennreal_ofReal (by fun_prop)) hT_meas]
      have hsplit : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((T p) ^ (2 * κ))) =
          fun p : ℝ × ℝ ↦ ENNReal.ofReal ((Real.sqrt (2 * p.1)) ^ (2 * κ)) *
            ENNReal.ofReal (p.2 ^ (2 * κ)) := funext fun p ↦ by
        dsimp [T]; rw [mul_pow, ENNReal.ofReal_mul (by rw [pow_mul]; positivity)]
      rw [hsplit, lintegral_prod_mul
        (f := fun u : ℝ ↦ ENNReal.ofReal ((Real.sqrt (2 * u)) ^ (2 * κ)))
        (g := fun ω : ℝ ↦ ENNReal.ofReal (ω ^ (2 * κ)))
        (by fun_prop) (by fun_prop)]
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul₀ hg₀_meas.ennreal_ofReal.aemeasurable
        (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
      have hI1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g₀ u) *
            ENNReal.ofReal ((Real.sqrt (2 * u)) ^ (2 * κ)) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((2 : ℝ) ^ κ) * ENNReal.ofReal (u ^ κ * g u) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg₀_ae, ae_restrict_mem measurableSet_Ioi] with u hu hupos
        have hsq : (Real.sqrt (2 * u)) ^ (2 * κ) = (2 : ℝ) ^ κ * u ^ κ := by
          rw [pow_mul, Real.sq_sqrt (by linarith [show (0 : ℝ) < u from hupos]), mul_pow]
        rw [hsq, hu, ← ENNReal.ofReal_mul (hg_nn u hupos),
          ← ENNReal.ofReal_mul (pow_nonneg zero_le_two κ)]
        congr 1; ring
      rw [show (∫⁻ a in Ioi (0 : ℝ),
            ((fun u ↦ ENNReal.ofReal (g₀ u)) *
              fun u ↦ ENNReal.ofReal ((Real.sqrt (2 * u)) ^ (2 * κ))) a) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((2 : ℝ) ^ κ) * ENNReal.ofReal (u ^ κ * g u)
        from by simpa [Pi.mul_apply] using hI1,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hμ_int : Integrable (fun y : ℝ ↦ y ^ (2 * κ)) μ ↔
        ∫⁻ y : ℝ, ENNReal.ofReal (y ^ (2 * κ)) ∂μ < ⊤ := by
      refine ⟨fun h ↦ ?_, fun h ↦
        ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩⟩
      · rw [← ofReal_integral_eq_lintegral_ofReal h
          (Eventually.of_forall fun y ↦
            show (0 : ℝ) ≤ y ^ (2 * κ) from by rw [pow_mul]; positivity)]
        exact ENNReal.ofReal_lt_top
      · dsimp only [HasFiniteIntegral]
        have heq : (fun y : ℝ ↦ ‖y ^ (2 * κ)‖ₑ) = fun y ↦ ENNReal.ofReal (y ^ (2 * κ)) :=
          funext fun y ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
        rwa [heq]
    have hg_int_eq : IntegrableOn (fun u : ℝ ↦ u ^ κ * g u) (Ioi 0) ↔
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ κ * g u) < ⊤ := by
      refine ⟨fun h ↦ ?_, fun h ↦
        ⟨(Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int.aestronglyMeasurable, ?_⟩⟩
      · rw [← ofReal_integral_eq_lintegral_ofReal h
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            mul_nonneg (pow_nonneg hu.le κ) (hg_nn u hu))]
        exact ENNReal.ofReal_lt_top
      · dsimp only [HasFiniteIntegral]
        have heq : (fun u : ℝ ↦ ‖u ^ κ * g u‖ₑ) =ᵐ[volume.restrict (Ioi 0)]
            fun u ↦ ENNReal.ofReal (u ^ κ * g u) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (pow_nonneg hu.le κ) (hg_nn u hu))]
        rwa [lintegral_congr_ae heq]
    rw [hμ_int, hI_eq, hg_int_eq, ENNReal.mul_lt_top_iff, ENNReal.mul_lt_top_iff]
    have h2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ κ) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have h2_lt : ENNReal.ofReal ((2 : ℝ) ^ κ) < ⊤ := ENNReal.ofReal_lt_top
    constructor
    · rintro (⟨⟨_, hlt⟩ | h0 | h0, _⟩ | h0 | h0)
      · exact hlt
      · exact (h2_pos.ne' h0).elim
      · rw [h0]; exact ENNReal.zero_lt_top
      · rcases mul_eq_zero.mp h0 with h20 | hI0
        · exact (h2_pos.ne' h20).elim
        · rw [hI0]; exact ENNReal.zero_lt_top
      · exact (hG_pos.ne' h0).elim
    · intro hlt; exact Or.inl ⟨Or.inl ⟨h2_lt, hlt⟩, hG_lt⟩

/-- **Gaussian scale-mixture profile regularity**: for `g ≥ 0` integrable on `Ioi 0`,
`gaussianMixtureProfile g` is `2 * κ`-times pointwise differentiable at `0` iff `u ^ κ * g u` is
integrable on `Ioi 0`. -/
theorem iteratedDifferentiableAt_gaussianMixtureProfile_iff {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hg_int : IntegrableOn g (Ioi 0)) (κ : ℕ) :
    IteratedDifferentiableAt ℝ (2 * κ) (gaussianMixtureProfile g) 0 ↔
      IntegrableOn (fun u : ℝ ↦ u ^ κ * g u) (Ioi 0) := by
  obtain ⟨μ, hμ_fin, hchar, hmom⟩ := gaussianMixture_subordination_measure hg_nn hg_int
  have hprof : (fun r : ℝ ↦ (charFun μ r).re) = gaussianMixtureProfile g := funext hchar
  rw [← hprof, iteratedDifferentiableAt_re_charFun_zero_iff_integrable μ κ, hmom κ]

/-- **Gaussian scale-mixture global smoothness**: for `g ≥ 0` integrable on `Ioi 0`,
`gaussianMixtureProfile g` is globally `C^{2κ}` on `ℝ` iff `u ^ κ * g u` is integrable on `Ioi 0`.
-/
theorem contDiff_gaussianMixtureProfile_iff {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (hg_int : IntegrableOn g (Ioi 0)) (κ : ℕ) :
    ContDiff ℝ (2 * κ) (gaussianMixtureProfile g) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ κ * g u) (Ioi 0) := by
  constructor
  · intro h
    exact (iteratedDifferentiableAt_gaussianMixtureProfile_iff hg_nn hg_int κ).mp
      h.contDiffAt.iteratedDifferentiableAt
  · intro h
    obtain ⟨μ, hμ_fin, hchar, hmom⟩ := gaussianMixture_subordination_measure hg_nn hg_int
    have hprof : (fun r : ℝ ↦ (charFun μ r).re) = gaussianMixtureProfile g := funext hchar
    rw [← hprof]
    exact contDiff_re_charFun_of_iteratedDifferentiableAt_zero μ
      ((iteratedDifferentiableAt_re_charFun_zero_iff_integrable μ κ).mpr ((hmom κ).mpr h))

/-- **Gaussian scale-mixture mean-square differentiability theorem**: a square-integrable random
field `Z : E → Ω → ℝ` over a nontrivial real inner-product space `E` with constant mean `m` and
Gaussian scale-mixture covariance `cov[Z x, Z y; P] = gaussianMixtureKernel g (x - y)` (`g ≥ 0`
integrable on `Ioi 0`) is `κ`-times mean-square differentiable iff `u ^ κ * g u` is integrable on
`Ioi 0`. -/
theorem isMeanSquareDifferentiable_iff_gaussianMixture {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} {κ : ℕ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {g : ℝ → ℝ} (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hg_int : IntegrableOn g (Ioi 0))
    (hcov : ∀ x y, cov[Z x, Z y; P] = gaussianMixtureKernel g (x - y)) :
    IsMeanSquareDifferentiable P Z κ ↔ IntegrableOn (fun u : ℝ ↦ u ^ κ * g u) (Ioi 0) := by
  rw [isMeanSquareDifferentiable_iff_radial_covariance hZ hm hcov
    (fun h ↦ rfl) (gaussianMixtureProfile_neg g),
    iteratedDifferentiableAt_gaussianMixtureProfile_iff hg_nn hg_int κ]

end GaussianMixtures

/-! ### 3. Canonical `gaussianProcessLaw` Witnesses (Matérn & Scale Mixtures) -/

section MaternAndMixtureWitnesses

/-- Every Matérn correlation kernel `K_{ν, a}(x, y) = M_{ν, a}(x - y)` (`0 < ν`, `0 < a`) on a
finite-dimensional real inner-product space `E` is a valid `IsCovarianceKernel`. -/
theorem isCovarianceKernel_maternCorrelation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    IsCovarianceKernel (fun x y : E ↦ Real.maternCorrelation ν a (x - y)) :=
  isCovarianceKernel_of_isPositiveDefiniteSub (Real.isPositiveDefiniteSub_maternCorrelation hν ha)

private lemma isMeanSquareDifferentiable_gaussianProcess_radial_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {C : E → ℝ} (hK : IsCovarianceKernel (fun x y : E ↦ C (x - y)))
    {φ : ℝ → ℝ} (hC : ∀ h : E, C h = φ ‖h‖) (hφ_even : ∀ r : ℝ, φ (-r) = φ r) (κ : ℕ) :
    IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : E → ℝ) (fun x y : E ↦ C (x - y)) hK)
      (fun x ω ↦ ω x) κ ↔ IteratedDifferentiableAt ℝ (2 * κ) φ 0 :=
  isMeanSquareDifferentiable_iff_radial_covariance
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ hK).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ hK x)
    (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ hK x y) hC hφ_even

/-- On `EuclideanSpace ℝ (Fin 1)`, the canonical centered Matérn Gaussian process of smoothness
`ν = 1 / 2` and scale `a = 1` fails `1`-mean-square differentiability. -/
theorem not_isMeanSquareDifferentiable_matern_one_half :
    ¬ IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ Real.maternCorrelation (1 / 2) 1 (x - y))
        (isCovarianceKernel_maternCorrelation (by norm_num) one_pos))
      (fun x ω ↦ ω x) 1 := by
  rw [isMeanSquareDifferentiable_gaussianProcess_radial_iff
    (φ := fun r : ℝ ↦ Real.exp (-|r|)) _
    (fun h ↦ by simpa [abs_norm] using
      Real.maternCorrelation_one_half (E := EuclideanSpace ℝ (Fin 1)) one_pos h)
    (fun r ↦ by simp [abs_neg]) 1]
  intro hdiff
  have h1 : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (-|r|)) 0 := hdiff.differentiableAt (by omega)
  have hdr := h1.hasDerivAt.tendsto_slope_zero_right
  have hdl := h1.hasDerivAt.tendsto_slope_zero_left
  have hr_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (-|(0 : ℝ) + t|) - Real.exp (-|(0 : ℝ)|)))
      (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
    have hrexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_id 0).neg.exp
    refine hrexp.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht]
  have hl_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (Real.exp (-|(0 : ℝ) + t|) - Real.exp (-|(0 : ℝ)|)))
      (𝓝[<] 0) (𝓝 (1 : ℝ)) := by
    have hlexp : HasDerivAt (fun t : ℝ ↦ Real.exp t) 1 0 := by simpa using (hasDerivAt_id 0).exp
    refine hlexp.tendsto_slope_zero_left.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [abs_of_neg ht]
  have huniq1 := tendsto_nhds_unique hdr hr_lim
  have huniq2 := tendsto_nhds_unique hdl hl_lim
  linarith

private lemma hasDerivAt_matern_three_halves_profile (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) (-t * Real.exp (-|t|)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : HasDerivAt (fun r : ℝ ↦ (1 - r) * Real.exp r) (-t * Real.exp t) t :=
      (((hasDerivAt_id t).const_sub (1 : ℝ)).mul (hasDerivAt_id t).exp).congr_deriv
        (by simp; ring)
    have h_eq : -t * Real.exp t = -t * Real.exp (-|t|) := by rw [abs_of_neg ht, neg_neg]
    rw [← h_eq]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    simp [abs_of_neg (hs : s < 0), sub_eq_add_neg]
  · rw [neg_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hd_l : HasDerivAt (fun r : ℝ ↦ (1 - r) * Real.exp r) 0 0 :=
        (((hasDerivAt_id 0).const_sub (1 : ℝ)).mul (hasDerivAt_id 0).exp).congr_deriv (by simp)
      refine hd_l.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0) |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      simp [slope, abs_of_neg hs, sub_eq_add_neg]
    · have hd_r : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.exp (-r)) 0 0 :=
        (((hasDerivAt_id 0).const_add (1 : ℝ)).mul (hasDerivAt_id 0).neg.exp).congr_deriv
          (by simp)
      refine hd_r.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0) |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [slope, abs_of_pos hs]
  · have hd : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.exp (-r)) (-t * Real.exp (-t)) t :=
      (((hasDerivAt_id t).const_add (1 : ℝ)).mul (hasDerivAt_id t).neg.exp).congr_deriv
        (by simp; ring)
    have h_eq : -t * Real.exp (-t) = -t * Real.exp (-|t|) := by rw [abs_of_pos ht]
    rw [← h_eq]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simp [abs_of_pos (hs : 0 < s)]

private lemma hasDerivAt_deriv_matern_three_halves_zero :
    HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-|t|)) (-1) 0 := by
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  have hcont : Tendsto (fun t : ℝ ↦ -Real.exp (-|t|)) (𝓝[≠] 0) (𝓝 (-1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ -Real.exp (-|t|)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp only [zero_add, abs_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul]
  field_simp [ht]

/-- On `EuclideanSpace ℝ (Fin 1)`, the canonical centered Matérn Gaussian process of smoothness
`ν = 3 / 2` and scale `a = 1` IS `1`-mean-square differentiable. -/
theorem isMeanSquareDifferentiable_matern_three_halves :
    IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ Real.maternCorrelation (3 / 2) 1 (x - y))
        (isCovarianceKernel_maternCorrelation (by norm_num) one_pos))
      (fun x ω ↦ ω x) 1 := by
  rw [isMeanSquareDifferentiable_gaussianProcess_radial_iff
    (φ := fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) _
    (fun h ↦ by simpa [abs_norm] using
      Real.maternCorrelation_three_halves (E := EuclideanSpace ℝ (Fin 1)) one_pos h)
    (fun r ↦ by simp [abs_neg]) 1, iteratedDifferentiableAt_succ_succ]
  refine ⟨Eventually.of_forall fun t ↦ (hasDerivAt_matern_three_halves_profile t).differentiableAt,
    ?_⟩
  rw [show deriv (fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) = fun t ↦ -t * Real.exp (-|t|) from
    funext fun t ↦ (hasDerivAt_matern_three_halves_profile t).deriv, iteratedDifferentiableAt_one]
  exact hasDerivAt_deriv_matern_three_halves_zero.differentiableAt

/-- On `EuclideanSpace ℝ (Fin 1)`, the canonical centered Matérn Gaussian process of smoothness
`ν = 3 / 2` and scale `a = 1` fails `2`-mean-square differentiability. -/
theorem not_isMeanSquareDifferentiable_matern_three_halves_two :
    ¬ IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ Real.maternCorrelation (3 / 2) 1 (x - y))
        (isCovarianceKernel_maternCorrelation (by norm_num) one_pos))
      (fun x ω ↦ ω x) 2 := by
  rw [isMeanSquareDifferentiable_gaussianProcess_radial_iff
    (φ := fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) _
    (fun h ↦ by simpa [abs_norm] using
      Real.maternCorrelation_three_halves (E := EuclideanSpace ℝ (Fin 1)) one_pos h)
    (fun r ↦ by simp [abs_neg]) 2]
  intro h4
  have h3 : IteratedDifferentiableAt ℝ 3 (fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) 0 :=
    h4.of_le (by norm_num)
  rw [iteratedDifferentiableAt_succ_succ, iteratedDifferentiableAt_succ_succ,
    iteratedDifferentiableAt_one] at h3
  have hd_eq : deriv (fun r : ℝ ↦ (1 + |r|) * Real.exp (-|r|)) = fun t ↦ -t * Real.exp (-|t|) :=
    funext fun t ↦ (hasDerivAt_matern_three_halves_profile t).deriv
  rw [hd_eq] at h3
  have hd2 : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ -t * Real.exp (-|t|))) 0 := h3.2.2
  have hd2_0 : deriv (fun t : ℝ ↦ -t * Real.exp (-|t|)) 0 = -1 :=
    hasDerivAt_deriv_matern_three_halves_zero.deriv
  have hd2_pos : ∀ {t : ℝ}, 0 < t →
      deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) t = (t - 1) * Real.exp (-t) := fun {t} ht ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ -s * Real.exp (-s)) ((t - 1) * Real.exp (-t)) t :=
      (((hasDerivAt_id t).neg).mul (hasDerivAt_id t).neg.exp).congr_deriv (by simp; ring)
    exact (h.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs ↦ by
      simp [abs_of_pos hs])).deriv
  have hd2_neg : ∀ {t : ℝ}, t < 0 →
      deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) t = -(t + 1) * Real.exp t := fun {t} ht ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ -s * Real.exp s) (-(t + 1) * Real.exp t) t :=
      (((hasDerivAt_id t).neg).mul (hasDerivAt_id t).exp).congr_deriv (by simp; ring)
    exact (h.congr_of_eventuallyEq ((eventually_lt_nhds ht).mono fun s hs ↦ by
      simp [abs_of_neg hs])).deriv
  have hr_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ • (deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) (0 + t) -
        deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) 0)) (𝓝[>] 0) (𝓝 (2 : ℝ)) := by
    have haux :
        Tendsto (fun t : ℝ ↦ Real.exp (-t) - (Real.exp (-t) - 1) / t) (𝓝[>] 0) (𝓝 (2 : ℝ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ (Real.exp (-t) - 1) / t) (𝓝[>] 0) (𝓝 (-1 : ℝ)) := by
        have h := ((hasDerivAt_id (0 : ℝ)).neg.exp).tendsto_slope_zero_right
        simpa [div_eq_inv_mul, mul_comm] using h
      have hsub := h1.sub h2
      norm_num at hsub; exact hsub
    refine haux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht0 : t ≠ 0 := ht.ne'
    rw [zero_add, hd2_pos ht, hd2_0, smul_eq_mul, ← div_eq_inv_mul]; field_simp; ring
  have hl_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ • (deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) (0 + t) -
        deriv (fun s : ℝ ↦ -s * Real.exp (-|s|)) 0)) (𝓝[<] 0) (𝓝 (-2 : ℝ)) := by
    have haux :
        Tendsto (fun t : ℝ ↦ -Real.exp t - (Real.exp t - 1) / t) (𝓝[<] 0) (𝓝 (-2 : ℝ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -Real.exp t) (𝓝[<] 0) (𝓝 (-1 : ℝ)) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ -Real.exp t).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[<] 0) (𝓝 1) := by
        have h := ((hasDerivAt_id (0 : ℝ)).exp).tendsto_slope_zero_left
        simpa [div_eq_inv_mul, mul_comm] using h
      have hsub := h1.sub h2
      norm_num at hsub; exact hsub
    refine haux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have ht0 : t ≠ 0 := ht.ne
    rw [zero_add, hd2_neg ht, hd2_0, smul_eq_mul, ← div_eq_inv_mul]; field_simp; ring
  have huniq1 := tendsto_nhds_unique hd2.hasDerivAt.tendsto_slope_zero_right hr_lim
  have huniq2 := tendsto_nhds_unique hd2.hasDerivAt.tendsto_slope_zero_left hl_lim
  linarith

/-- Integrability of `(1 + u)⁻²` on `(0, ∞)`. -/
theorem integrableOn_inv_one_add_sq :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -(1 + x)⁻¹) (((1 + u) ^ 2)⁻¹) u :=
    fun u hu ↦ by
    have hu_ne : 1 + u ≠ 0 := by linarith [show (0 : ℝ) ≤ u from hu]
    exact (((hasDerivAt_id u).const_add (1 : ℝ)).inv hu_ne).neg.congr_deriv
      (by simp; field_simp [hu_ne])
  have htend : Tendsto (fun x : ℝ ↦ -(1 + x)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun x hx ↦ by linarith⟩
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun u hu ↦ by positivity) htend

/-- Integrability of `(1 + u)⁻³` on `(0, ∞)`. -/
theorem integrableOn_inv_one_add_cube :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ 3)⁻¹) (Ioi 0) := by
  refine integrableOn_inv_one_add_sq.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith

private lemma not_integrableOn_mul_inv_one_add_sq :
    ¬ IntegrableOn (fun u : ℝ ↦ u ^ 1 * ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
  intro hint
  set M : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 1 * ((1 + u) ^ 2)⁻¹
  set N : ℝ := Real.exp (2 * M + Real.log 2 + 1) - 1
  have h1N : 1 ≤ N := by
    have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
      mul_nonneg (pow_nonneg hu.le _) (by positivity)
    have he := Real.add_one_le_exp (2 * M + Real.log 2 + 1)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [N]; linarith
  have hIoc_le : ∫ u in (1 : ℝ)..N, u ^ 1 * ((1 + u) ^ 2)⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le h1N]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_nonneg (pow_nonneg hu.le _) (by positivity))
      (Eventually.of_forall fun u hu ↦ lt_trans zero_lt_one hu.1)
  have hlow : ∫ u in (1 : ℝ)..N, (2 : ℝ)⁻¹ * (1 + u)⁻¹ ≤
      ∫ u in (1 : ℝ)..N, u ^ 1 * ((1 + u) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on h1N ?_ ?_ fun u hu ↦ ?_
    · exact ((by fun_prop : ContinuousOn (fun x : ℝ ↦ (2 : ℝ)⁻¹) _).mul
        ((by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 + x) _).inv₀ fun x hx ↦ by
          have hx1 : 1 ≤ x := by
            rcases mem_uIcc.mp hx with h | h <;> linarith [h.1, h1N]
          linarith)).intervalIntegrable
    · exact ((continuousOn_id.pow 1).mul
        ((by fun_prop : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ 2) _).inv₀ fun x hx ↦ by
          have hx1 : 1 ≤ x := by rcases mem_uIcc.mp hx with h | h <;> linarith [h.1, h1N]
          positivity)).intervalIntegrable
    · have hu1 : 1 ≤ u := hu.1
      have hpos : 0 < 1 + u := by linarith
      calc (2 : ℝ)⁻¹ * (1 + u)⁻¹ = (1 + u) * (2 * (1 + u) ^ 2)⁻¹ := by field_simp
        _ ≤ (2 * u) * (2 * (1 + u) ^ 2)⁻¹ := by gcongr; linarith
        _ = u ^ 1 * ((1 + u) ^ 2)⁻¹ := by field_simp
  have hint_log : ∫ u in (1 : ℝ)..N, (2 : ℝ)⁻¹ * (1 + u)⁻¹ =
      (2 : ℝ)⁻¹ * (Real.log (1 + N) - Real.log 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Real.log (1 + u)) (f' := fun u : ℝ ↦ (1 + u)⁻¹)
      (fun u hu ↦ by
        rw [Set.uIcc_of_le h1N] at hu
        have hpos : 0 < 1 + u := by linarith [hu.1]
        exact (((hasDerivAt_id u).const_add (1 : ℝ)).log hpos.ne').congr_deriv (by simp))
      ((continuousOn_const.add continuousOn_id).inv₀ (fun u hu ↦ by
        rw [Set.mem_uIcc] at hu
        have hpos : 0 < 1 + u := by rcases hu with h | h <;> linarith [h.1, h1N]
        exact hpos.ne')).intervalIntegrable
    rw [hftc]; norm_num
  have h1N_pos : 1 + N = Real.exp (2 * M + Real.log 2 + 1) := by dsimp [N]; ring
  rw [hint_log, h1N_pos, Real.log_exp] at hlow
  linarith

private lemma not_integrableOn_sq_inv_one_add_cube :
    ¬ IntegrableOn (fun u : ℝ ↦ u ^ 2 * ((1 + u) ^ 3)⁻¹) (Ioi 0) := by
  intro hint
  have hbound : IntegrableOn (fun u : ℝ ↦ (2 : ℝ)⁻¹ * (u ^ 1 * ((1 + u) ^ 2)⁻¹)) (Ioi 1) := by
    refine (hint.mono_set (Ioi_subset_Ioi zero_le_one)).mono' ?_ ?_
    · exact ((ContinuousOn.mul (by fun_prop) ((continuousOn_id.pow 1).mul
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ 2) _).inv₀
          fun u (hu : u ∈ Ioi 1) ↦ by
            have hu0 : 0 ≤ u := by linarith [show (1 : ℝ) < u from hu]
            positivity))).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hpos : 0 < 1 + u := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by positivity) _)
        (by positivity)))]
      calc (2 : ℝ)⁻¹ * (u ^ 1 * ((1 + u) ^ 2)⁻¹)
          = (u * (1 + u)) * (2 * (1 + u) ^ 3)⁻¹ := by field_simp
        _ ≤ (u * (2 * u)) * (2 * (1 + u) ^ 3)⁻¹ := by gcongr; linarith
        _ = u ^ 2 * ((1 + u) ^ 3)⁻¹ := by field_simp
  have hIoi1 : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ((1 + u) ^ 2)⁻¹) (Ioi 1) := by
    have hmul : Integrable (fun u : ℝ ↦ 2 * ((2 : ℝ)⁻¹ * (u ^ 1 * ((1 + u) ^ 2)⁻¹)))
        (volume.restrict (Ioi 1)) := hbound.const_mul 2
    exact hmul.congr (Eventually.of_forall fun u ↦ by ring)
  have hIoc01 : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ((1 + u) ^ 2)⁻¹) (Ioc 0 1) :=
    ((continuousOn_id.pow 1).mul
      ((by fun_prop : ContinuousOn (fun u : ℝ ↦ (1 + u) ^ 2) _).inv₀ fun u hu ↦ by
        have hu0 : 0 ≤ u := hu.1
        positivity)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfull : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ((1 + u) ^ 2)⁻¹) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc01.union hIoi1
  exact not_integrableOn_mul_inv_one_add_sq hfull

/-- Polynomial-tail Gaussian scale-mixture witness with `g(u) = ((1 + u) ^ 2)⁻¹`: the canonical
`gaussianProcessLaw` on `EuclideanSpace ℝ (Fin 1)` fails `1`-mean-square differentiability. -/
theorem not_isMeanSquareDifferentiable_gaussianMixture_invSq :
    ¬ IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ gaussianMixtureKernel (fun u ↦ ((1 + u) ^ 2)⁻¹) (x - y))
        (isCovarianceKernel_gaussianMixtureKernel (fun _ _ ↦ by positivity)
          integrableOn_inv_one_add_sq))
      (fun x ω ↦ ω x) 1 := by
  rw [isMeanSquareDifferentiable_iff_gaussianMixture
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ _).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ _ x) (fun _ _ ↦ by positivity)
    integrableOn_inv_one_add_sq (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ _ x y)]
  exact not_integrableOn_mul_inv_one_add_sq

/-- Polynomial-tail Gaussian scale-mixture witness with `g(u) = ((1 + u) ^ 3)⁻¹`: the canonical
`gaussianProcessLaw` on `EuclideanSpace ℝ (Fin 1)` IS `1`-mean-square differentiable. -/
theorem isMeanSquareDifferentiable_gaussianMixture_invCube :
    IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ gaussianMixtureKernel (fun u ↦ ((1 + u) ^ 3)⁻¹) (x - y))
        (isCovarianceKernel_gaussianMixtureKernel (fun u (hu : 0 < u) ↦ by positivity)
          integrableOn_inv_one_add_cube))
      (fun x ω ↦ ω x) 1 := by
  rw [isMeanSquareDifferentiable_iff_gaussianMixture
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ _).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ _ x) (fun u (hu : 0 < u) ↦ by positivity)
    integrableOn_inv_one_add_cube (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ _ x y)]
  refine integrableOn_inv_one_add_sq.mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.le _) (by positivity)),
    show u ^ 1 * ((1 + u) ^ 3)⁻¹ = u / (1 + u) ^ 3 by ring,
    show ((1 + u) ^ 2)⁻¹ = 1 / (1 + u) ^ 2 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Polynomial-tail Gaussian scale-mixture witness with `g(u) = ((1 + u) ^ 3)⁻¹`: the canonical
`gaussianProcessLaw` on `EuclideanSpace ℝ (Fin 1)` fails `2`-mean-square differentiability. -/
theorem not_isMeanSquareDifferentiable_gaussianMixture_invCube_two :
    ¬ IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (fun x y ↦ gaussianMixtureKernel (fun u ↦ ((1 + u) ^ 3)⁻¹) (x - y))
        (isCovarianceKernel_gaussianMixtureKernel (fun u (hu : 0 < u) ↦ by positivity)
          integrableOn_inv_one_add_cube))
      (fun x ω ↦ ω x) 2 := by
  rw [isMeanSquareDifferentiable_iff_gaussianMixture
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ _).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ _ x) (fun u (hu : 0 < u) ↦ by positivity)
    integrableOn_inv_one_add_cube (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ _ x y)]
  exact not_integrableOn_sq_inv_one_add_cube

end MaternAndMixtureWitnesses

end ProbabilityTheory
